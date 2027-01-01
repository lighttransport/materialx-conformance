#!/usr/bin/env python3
"""Check the GCC 15.2 x86-64 release build of the LightRT BVH4 any-hit kernel."""
import argparse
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


def negatives(rows):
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
    for pc, (old, new) in changes.items():
        require(old in rows[pc], f"stale mutation {pc:x}")
        try:
            check_flow({**rows, pc: rows[pc].replace(old, new)})
        except (KeyError, ValueError):
            continue
        raise ValueError(f"undetected change at {pc:x}")
    print(f"{len(changes)} negative data-flow tests passed independently of the fixture")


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
        check_flow(after)
        print(f"{target} matched {len(after)} instructions and both packed mask calculations")
    negatives(after)


if __name__ == "__main__":
    main()
