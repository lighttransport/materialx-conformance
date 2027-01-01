#!/usr/bin/env python3
"""Check the GCC 15.2 x86-64 release build of the LightRT BVH4 any-hit kernel."""
import argparse
import itertools
import math
import operator
import struct
from pathlib import Path
import re
import subprocess

SYMBOL = "tri_occluded_bvh4_sse"
FIXTURE = Path(__file__).resolve().parents[1] / "tests/spectral_bvh4.asm.txt"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def output(*args):
    return subprocess.check_output(args, text=True)


def disassemble(path, linked):
    asm = output("objdump", "-M", "intel", "--no-show-raw-insn", "-d",
                 "--disassemble="+SYMBOL, path)
    symbol = re.search(rf"^([0-9a-f]+) <{SYMBOL}>:$", asm, re.M)
    require(symbol, f"{path} missing {SYMBOL}")
    base = int(symbol[1], 16)
    sections = {name: (int(start, 16), int(offset, 16), int(size, 16))
                for name, start, offset, size in re.findall(
                    r"(\.rodata\S*)\s+PROGBITS\s+(\w+)\s+(\w+)\s+(\w+)", output("readelf", "-WS", path))}
    data = path.read_bytes()
    if not linked:
        symbols = {name: (section, int(at, 16)) for at, section, name in re.findall(
            r"^(\w+)\s+l\s+(\.rodata\S*)\s+\w+ (\.LC\d+)$", output("objdump", "-t", path), re.M)}
        relocation_table = output("objdump", "-r", "-j", ".text", path)
        relocs = {int(at, 16): (name, int(addend, 16)) for at, name, addend in re.findall(
            r"^(\w+) R_X86_64_PC32\s+(\.LC\d+)-0x(\w+)$",
            relocation_table, re.M)}
    rows = {}
    for addr, line in re.findall(r"^\s*([0-9a-f]+):\s+([^\n]+)", asm, re.M):
        insn, _, comment = line.partition("#")
        insn = " ".join(insn.split())
        if "[rip+" in insn or "[rip-" in insn:
            ref = int(comment.split()[0], 16)
            width = {"XMMWORD": 16, "QWORD": 8, "DWORD": 4}[insn.split(" PTR")[0].split(",")[-1]]
            section = ".rodata"
            if not linked:
                # For a zero displacement objdump prints the next PC. PC32
                # addends include the distance from relocation to next PC.
                require("[rip+0x0]" in insn, "unexpected object displacement")
                name, back = next(relocs[k] for k in range(int(addr, 16), ref) if k in relocs)
                require(relocs.get(ref-back) == (name, back), "bad PC-relative addend")
                section, ref = symbols[name]
            start, offset, size = sections[section]
            require(start <= ref <= start+size-width, "constant outside .rodata")
            pos = ref-start+offset
            value = data[pos:pos+width].hex()
            insn = re.sub(r"\[rip[^]]+\]", "["+value+"]", insn)
        if insn.startswith("j"):
            op, target, *_ = insn.split()
            insn = f"{op} +{int(target, 16)-base:x}"
        if insn.startswith("call "):
            if linked:
                require("<__stack_chk_fail@plt>" in insn, "unexpected call")
            else:
                reloc = f"{int(addr, 16)+1:016x}"
                require(re.search(rf"^{reloc} R_X86_64_PLT32\s+__stack_chk_fail-0x0+4$",
                                  relocation_table, re.M), "unexpected object call")
            insn = "call stack_check"
        rows[int(addr, 16)-base] = insn
    return rows


def text(rows):
    return "".join(f"{k:03x} {v}\n" for k, v in rows.items())


def bits(value):
    return struct.unpack("<I", struct.pack("<f", value))[0]


def number(word):
    return struct.unpack("<f", struct.pack("<I", word))[0]


def quotient(a, b):
    if b == 0:
        return math.copysign(math.inf, b)
    return number(bits(a/b))


def reg(name):
    if re.fullmatch(r"e(ax|bx|cx|dx|si|di|bp)", name):
        return "r"+name[1:]
    if re.fullmatch("r[0-9]+d", name):
        return name[:-1]
    return name


def decode_setup(rows):
    code = {}
    for pc, line in rows.items():
        if " " not in line:
            continue
        op, args = line.split(" ", 1)
        args = re.sub(r"(?:XMMWORD|QWORD|DWORD) PTR ", "", args)
        code[pc] = op, [reg(x) for x in args.split(",")]
    return code, dict(zip(rows, list(rows)[1:]))


def execute_path(program, state, start, stop):
    """Replay setup and stack paths for finite rays on the tested inputs.
    Vector registers hold uint32 words. Block indices fit in 32 bits. LEA and the block offsets use 64 bits.
    """
    code, fallthrough = program
    pc = start
    zero = (0,)*4
    cmp = None

    def address(x):
        terms = [t.split("*") for t in x[1:-1].replace("-", "+-").split("+")]
        return sum(read(t[0]) * (int(t[1]) if len(t) == 2 else 1) for t in terms)

    def read(x):
        if x == "cl":
            return state["rcx"] & 255
        if x.startswith(("0x", "-0x")):
            return int(x, 16)
        if re.fullmatch(r"\[[0-9a-f]{8,}\]", x):
            return struct.unpack("<4I", bytes.fromhex(x[1:-1]).ljust(16, b"\0"))
        if x.startswith("[rsi"):
            require(state["rsi"] == 1, "invalid ray base")
        if x.startswith("[r15"):
            require(state["r15"] == 2, "invalid scene base")
        if x.startswith("[") and x not in state:
            return state[address(x)]
        return state[x]

    for _ in range(250):
        if pc == stop or (isinstance(stop, tuple) and pc in stop):
            return pc
        op, (dst, *src) = code[pc]
        pc = fallthrough[pc]
        if op.startswith("j"):
            # The VCOMISS operands are ordered for this finite corpus.
            if op == "jmp" or {"jb": cmp < 0, "jbe": cmp <= 0, "ja": cmp > 0,
                               "jae": cmp >= 0, "jne": cmp != 0, "je": cmp == 0,
                               "jns": cmp >= 0, "jp": False}[op]:
                pc = int(dst, 16)
            continue
        if op == "lea":
            state[dst] = address(src[0])
            continue
        if op == "prefetcht0":
            continue
        if dst.startswith("[r8"):
            dst = address(dst)
        if op == "vxorps" and src[0] == src[1]:
            state[dst] = zero
            continue
        if op == "xor" and dst == src[0]:
            state[dst] = cmp = 0
            continue
        vals = [read(s) for s in src]
        if op == "tzcnt":
            require(vals[0] != 0, "unexpected empty child mask")
            state[dst] = (vals[0] & -vals[0]).bit_length()-1
        elif op == "popcnt":
            state[dst] = vals[0].bit_count()
        elif op in ("vcomiss", "vucomiss"):
            cmp = number(read(dst)[0])-number(vals[0][0])
        elif op in ("cmp", "test"):
            a, b = read(dst), vals[0]
            cmp = a-b if op == "cmp" else (a & b)
            if cmp >= 2**31:
                cmp -= 2**32
        elif op in ("mov", "movsxd", "vmovaps"):
            state[dst] = vals[0]
        elif op in ("vmovss", "vmovq", "vmovd", "cmove"):
            if op == "cmove" and cmp != 0:
                continue
            v = vals[0]
            if op in ("cmove", "vmovd") and not dst.startswith("xmm"):
                state[dst] = v[0] if isinstance(v, tuple) else v
            else:
                length = 2 if op == "vmovq" else 1
                state[dst] = (v[:length] if isinstance(v, tuple) else (v,)) + zero[length:]
        elif op == "vbroadcastss":
            state[dst] = vals[0][:1]*4
        elif op == "vmovshdup":
            state[dst] = tuple(vals[0][j] for j in (1, 1, 3, 3))
        elif op == "vmovlhps":
            state[dst] = vals[0][:2]+vals[1][:2]
        elif op in ("vdivps", "vdivss"):
            n = 4 if op == "vdivps" else 1
            state[dst] = tuple(bits(quotient(number(a), number(b)))
                               for a, b in zip(vals[0][:n], vals[1][:n]))+vals[0][n:]
        elif op == "vblendvps":
            state[dst] = tuple(b if m >> 31 else a for a, b, m in zip(*vals))
        elif op in ("vcmpneqps", "vcmpgeps", "vcmpleps"):
            compare = {"vcmpneqps": operator.ne, "vcmpgeps": operator.ge,
                       "vcmpleps": operator.le}[op]
            state[dst] = tuple(0xffffffff if compare(number(a), number(b)) else 0
                               for a, b in zip(*vals))
        elif op.startswith("v"):
            fn = {"vandps": operator.and_, "vpand": operator.and_, "vorps": operator.or_,
                  "vandnps": lambda a, b: ~a & b, "vpxor": operator.xor, "vxorps": operator.xor}[op]
            state[dst] = tuple(fn(a, b) for a, b in zip(*vals))
        else:
            fn = {"and": operator.and_, "xor": operator.xor, "shl": operator.lshift,
                  "sub": operator.sub, "imul": operator.mul,
                  "shr": operator.rshift, "add": operator.add}[op]
            state[dst] = fn(state[dst], vals[0])
            cmp = state[dst]
    raise ValueError("replay did not reach the expected block")


def check_setup(rows):
    program = decode_setup(rows)
    origin = (7., -11., 13.)
    near, far = .25, 17.
    limit = number(bits(1e18))
    base = 0x1000000000
    directions = (-3., -2., -1., -2.**-65, -0., 0., 2.**-65, 1., 2., 3.)
    count = 0
    for d in itertools.product(directions, repeat=3):
        if not any(d):
            continue
        first = (0, 1, 0x1234567, 0x7ffffff)[count % 4]
        count += 1
        ref = 0x80000000 | (first << 4) | 2
        state = {"rsi": 1, "rdi": 2, "fs:0x28": 0, "[r15+0x14]": ref,
                 "[r15+0x68]": base, "xmm10": (0,)*4}
        # Two adjacent slots are fetched with VMOVQ for d.x and d.y.
        ray = tuple(map(bits, (*origin, near, *d, far)))
        for i in range(8):
            key = f"[rsi+{4*i:#x}]" if i else "[rsi]"
            state[key] = ray[i:i+4]
        execute_path(program, state, 0x1d, 0x1df)

        def expect(regname, value):
            require(state[regname] == value, f"bad {regname} for {d}")

        def broadcast(regname, value):
            expect(regname, (bits(value),)*4)

        expect("r15", 2)
        expect("rax", ref)
        for key, x in zip(("[rsp+0x40]", "[rsp+0x50]", "xmm4"), origin):
            broadcast(key, x)
        for j, x in enumerate(d):
            inv = math.inf if x == 0 else max(-limit, min(limit, 1/x))
            broadcast(f"[rsp+{0x90+16*j:#x}]", inv)
        broadcast("[rsp+0x60]", near)
        broadcast("[rsp+0x80]", far)
        expect("[rsp+0xf8]", (bits(far), 0, 0, 0))
        # A node uses a 128-byte stride, distinct from a Woop block.
        node = dict(state)
        node.update({"rax": first, "[r15+0x20]": base})
        execute_path(program, node, 0x1df, 0x462)
        require(node["rdi"] == base+128*first, "node address")
        z = max(range(3), key=lambda j: abs(d[j]))
        x, y = (z+1) % 3, (z+2) % 3
        if d[z] < 0:
            x, y = y, x
        # First leaf, next block in the same leaf, then the first
        # block of a different leaf after the cached-setup flag is set.
        cached = first ^ 0x34567
        for step, block in enumerate((first, first+1, cached)):
            if step == 0:
                execute_path(program, state, 0x1df, 0x6bf)
            else:
                # Enter the no-hit continuation. Clear the clobbered
                # offset registers to exercise reconstruction from spills.
                for key in ("rcx", "rdx", "rdi", "rsi", "rbp", "r12", "r13"):
                    state.pop(key, None)
                if step == 1:
                    execute_path(program, state, 0x8d0, 0x6bf)
                else:
                    execute_path(program, state, 0x8d0, 0x635)
                    expect("rsi", 1)
                    # Supply a new leaf reference at the traversal-loop header.
                    state["rax"] = 0x80000000 | (cached << 4) | 1
                    execute_path(program, state, 0x1df, 0x6bf)
            expect("r10", block)
            expect("r11", 1 if step == 2 else 2)
            expect("r9", base)
            expect("r8", 160*block)
            broadcast("xmm14", 0.)
            broadcast("[rsp+0x120]", near)
            for slot, j in zip(("[rsp+0xd0]", "[rsp+0xe0]", "[rsp+0x110]"), (x, y, z)):
                broadcast(slot, origin[j])
            for slot, value in zip(("[rsp+0x100]", "xmm13", "[rsp+0x130]"), (d[x], d[y], 1.)):
                broadcast(slot, value/d[z])
            for v, slots in enumerate((("rsi", "rcx", "rdi"),
                                       ("rbp", "[rsp+0x70]", "[rsp+0xc0]"),
                                       ("r13", "r12", "[rsp+0xf0]"))):
                for slot, j in zip(slots, (x, y, z)):
                    expect(slot, 16*(3*v+j))
            execute_path(program, state, 0x6c8, 0x6cc)
            expect("rdx", base+160*block)
            execute_path(program, state, 0x811, 0x819)
            expect("rcx", base+160*block+144)
        execute_path(program, state, 0x8d0, 0x630)
    return count


def replay(rows, first, last, inputs):
    """Symbolic packed operations. Preserve operand order, including MIN/MAX."""
    env = dict(inputs)
    masks = []
    for pc, line in rows.items():
        if not first <= pc <= last:
            continue
        op, args = line.split(" ", 1)
        dst, *src = re.sub(r"(?:XMMWORD|DWORD) PTR ", "", args).split(",")
        if not op.startswith("v"):
            # Scalar addressing and control flow are pinned by the listing.
            if op == "mov" and dst in ("rsi", "rdi"):
                env[dst] = env[re.sub(r"QWORD PTR ", "", src[0])]
            continue
        def operand(name):
            if name.startswith("[rdx+"):
                return env[name[5:-3]]
            return env[name]
        vals = [operand(name) for name in src]
        if op in ("vmovaps", "vmovups", "vbroadcastss"):
            env[dst], = vals
        elif op == "vmovmskps":
            masks.append((dst, vals[0]))
        else:
            env[dst] = (op, *vals)
    return masks


def check_flow(rows):
    # Live-ins at +440 are org.z in xmm4, and origins, reciprocals,
    # tmin and tmax in the stack slots assigned by the reviewed setup.
    inputs = {"xmm4": "oz", "[rsp+0x40]": "ox", "[rsp+0x50]": "oy",
              "[rsp+0x60]": "near", "[rsp+0x80]": "far",
              "["+"0500803f"*4+"]": "K"}
    for i, axis in enumerate("xyz"):
        inputs[f"[rsp+{0x90+16*i:#x}]"] = "inv"+axis
    for i, plane in enumerate(("lx", "ly", "lz", "hx", "hy", "hz")):
        inputs[f"[rdi+{16*i:#x}]" if i else "[rdi]"] = plane
    near, far = [], []
    for axis in "xyz":
        def time(side):
            return ("vmulps", ("vsubps", side+axis, "o"+axis), "inv"+axis)
        lo, hi = time("l"), time("h")
        lt = ("vcmpltps", hi, lo)
        near.append(("vblendvps", lo, hi, lt))
        far.append(("vblendvps", hi, lo, lt))
    def clip(op, planes, limit):
        return (op, (op, planes[0], planes[1]), (op, planes[2], limit))
    test = ("vcmpleps", clip("vmaxps", near, "near"),
            ("vmulps", clip("vminps", far, "far"), "K"))
    require(replay(rows, 0x440, 0x529, inputs) == [("eax", test)], "slab data flow")

    # Axis-permuted vertex offsets selected before the unaligned loads.
    inputs = {"rdi": "az", "rsi": "ax", "rbp": "bx", "r13": "cx", "rcx": "ay", "r12": "cy",
              "[rsp+0xc0]": "bz", "[rsp+0x70]": "by", "[rsp+0xf0]": "cz",
              "[rsp+0x110]": "oz", "[rsp+0xd0]": "ox", "[rsp+0xe0]": "oy",
              "[rsp+0x100]": "sx", "xmm13": "sy", "[rsp+0x130]": "sz",
              "xmm14": "zero", "[rsp+0xf8]": "far", "[rsp+0x120]": "near"}
    def mul(x, y):
        return ("vmulps", x, y)
    def sub(x, y):
        return ("vsubps", x, y)
    def lt(x, y):
        return ("vcmpltps", x, y)
    def fold(op, a, b, c):
        return (op, (op, a, b), c)
    z = [sub(v+"z", "oz") for v in "abc"]
    ax, bx, cx = [sub(sub(v+"x", "ox"), mul(d, "sx")) for v, d in zip("abc", z)]
    ay, by, cy = [sub(sub(v+"y", "oy"), mul("sy", d)) for v, d in zip("abc", z)]
    u = sub(mul(by, cx), mul(bx, cy))
    v = sub(mul(ax, cy), mul(ay, cx))
    w = sub(mul(ay, bx), mul(ax, by))
    det = fold("vaddps", u, v, w)
    neg = fold("vorps", *(lt(e, "zero") for e in (u, v, w)))
    pos = fold("vorps", *(lt("zero", e) for e in (u, v, w)))
    edge = ("vandnps", ("vandps", neg, pos), ("vcmpneqps", det, "zero"))
    a, b, c = [mul(mul(d, "sz"), e) for d, e in zip(z, (u, v, w))]
    t = ("vdivps", fold("vaddps", b, a, c), det)
    final = ("vandps", edge, ("vandps", ("vcmpleps", "near", t), lt(t, "far")))
    require(replay(rows, 0x6bf, 0x864, inputs) == [("edx", edge), ("edx", final)],
            "Woop data flow")
    control = [line for pc, line in rows.items() if 0x800 <= pc <= 0x802 or 0x868 <= pc <= 0x89b]
    expected = ["test edx,edx", "je +8d0"]
    for i in range(4):
        slot = f"[rcx+{4*i:#x}]" if i else "[rcx]"
        expected.extend(["mov esi,edx", f"and esi,{0xffffffff ^ (1 << i):#x}",
                         f"cmp DWORD PTR {slot},0xffffffff", "cmove edx,esi"])
    expected.extend(["test edx,edx", "je +8d0", "mov r14d,0x1"])
    require(control == expected, "padding or any-hit branch")


def check_stack(rows):
    program = decode_setup(rows)
    cases = 0
    for n, mask, kinds, sp in itertools.product(range(5), range(16), range(16), (0, 285)):
        # Disjoint synthetic node and stack addresses. Prefetch has no data result.
        refs = [(i+1)*16 + 1 + ((kinds >> i & 1) << 31) for i in range(4)]
        pending = list(range(100, 100+sp))
        state = {"rsp": 0, "rbx": sp, "rdi": 0x10000, "r10": 0x10000, "r15": 2,
                 "[r15+0x48]": 0, "[r15+0x4]": 0, "[r15+0x68]": 0x20000, "[r15]": 4,
                 0x10070: n}
        state.update({0x10060+4*i: r for i, r in enumerate(refs)})
        state.update({0x150+4*i: r for i, r in enumerate(pending)})
        # Select the scalar count instructions interleaved with the packed slab test.
        for pc in (0x446, 0x482, 0x489, 0x490):
            execute_path(program, state, pc, program[1][pc])
        state["rax"] = mask
        end = execute_path(program, state, 0x52d, (0x1df, 0x8a1))
        expected = pending + [refs[i] for i in range(n) if mask >> i & 1]
        require([state[0x150+4*i] for i in range(len(expected))] == expected and
                0x150+4*len(expected) not in state, "wrong stack writes")
        if expected:
            require(end == 0x1df and state["rax"] == expected[-1] and
                    state["rbx"] == len(expected)-1, "wrong popped reference or size")
        else:
            require(end == 0x8a1, "missing empty-stack exit")
        cases += 1
    return cases


def negatives(rows):
    setup_changes = {
        0x029: ("0x10", "0x8"),       # ray direction load
        0x108: ("xmm1,xmm0", "xmm0,xmm1"),  # parallel reciprocal
        0x1fe: ("0x7ffffff", "0x3ffffff"),
        0x212: ("0x5", "0x4"),        # initial stride
        0x251: ("ja ", "jae "),       # dominant axis tie
        0x2fb: ("ja ", "jb "),        # winding
        0x36a: ("xmm2,xmm0", "xmm1,xmm0"),
        0x43c: ("0x7", "0x6"),        # BVH4 node stride
        0x658: ("eax", "ebx"),        # new leaf with cached setup
        0x669: ("*4", "*2"),          # cached axis
        0x6a3: ("0x60", "0x30"),
        0x811: ("0x90", "0x80"),      # primitive ID base
        0x8e8: ("0x5", "0x4"),        # subsequent stride
    }
    changes = {
        0x4cd: ("xmm5,xmm0", "xmm0,xmm5"),
        0x517: ("0500803f", "0400803f"),
        0x7a3: ("xmm11,xmm10", "xmm10,xmm11"),
        0x802: ("je", "jne"),
        0x83c: ("xmm7", "xmm6"),
        0x852: ("vcmpltps", "vcmpleps"),
        0x857: ("xmm6,xmm0", "xmm0,xmm6"),
        0x875: ("fffffffd", "fffffffe"),
        0x884: ("0x8", "0x4"),
    }
    stack_changes = {
        0x490: ("0x1", "0x0"),
        0x584: ("-0x1", "-0x2"),
        0x587: ("edx", "ecx"),
        0x576: ("0x4", "0x8"),
        0x5c5: ("-0x4", "-0x8"),
        0x5cd: ("r9d,r9d", "r9d,edx"),
        0x647: ("0x150", "0x154"),
    }
    for pc, (old, new) in (setup_changes | changes | stack_changes).items():
        require(old in rows[pc], f"stale mutation {pc:x}")
        try:
            check = check_setup if pc in setup_changes else check_stack if pc in stack_changes else check_flow
            check({**rows, pc: rows[pc].replace(old, new)})
        except (KeyError, ValueError):
            continue
        raise ValueError(f"undetected change at {pc:x}")
    print(f"{len(setup_changes)} setup, {len(changes)} mask and {len(stack_changes)} stack mutations rejected without the fixture")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="mtlxrender release build directory")
    args = parser.parse_args()
    expected = FIXTURE.read_text()
    for target in ("mtlxrender", "spectral_gpu_equiv_test"):
        obj, = (args.build / "CMakeFiles" / (target+".dir")).rglob("lightrt_c_tri.c.o")
        before = disassemble(obj, False)
        after = disassemble(args.build / target, True)
        require(before == after, f"{target} object and executable differ")
        if text(after) != expected:
            raise ValueError(f"{target} unreviewed BVH4 code or constants. "
                             "Check the compiler, flags and LightRT revision.")
        count = check_setup(after)
        print(f"{target} checked {count} direction triples on initial and subsequent blocks")
        print(f"{target} checked {check_stack(after)} stack transitions")
        check_flow(after)
        print(f"{target} matched {len(after)} instructions and both packed mask calculations")
    negatives(after)


if __name__ == "__main__":
    main()
