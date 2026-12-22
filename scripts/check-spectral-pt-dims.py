#!/usr/bin/env python3
"""Compare the random dimensions of LightRT's spectral_pt with Lean's SpectralTransport.stepDims.

Runs the C kernel (also the CUDA kernel) branch by branch with its reads logged, then checks that
the Vulkan shader reads the same dimensions in the same source order. The self-test restores the
reuse fixed in LightRT 65e62c2, which must be reported.
Needs ../lightrt (or LIGHTRT_ROOT) and a built MtlxSpec.Extension.SpectralTransport."""
import os, re, subprocess, sys, tempfile
from pathlib import Path

root = Path(__file__).resolve().parents[1]
pt = Path(os.environ.get('LIGHTRT_ROOT', root.parent/'lightrt'))/'examples/spectral_pt'
steps = [('scatter', '.scatter')] + [(f'{n} {r}', f'.{n} {r}') for n in ('insideReflect', 'exit', 'reflect', 'enter')
                                     for r in ('false', 'true')] + [('backscatter', '.backscatter'), ('diffuse', '.diffuse'),
                                                     ('lightBsdf', '.lightBsdf'), ('glass', '.glass')]

def lean():
    src = 'import MtlxSpec.Extension.SpectralTransport\nopen MtlxSpec.SpectralTransport\n'
    src += ''.join(f'#eval stepDims [11, 12] ({s})\n' for _, s in steps)
    out = subprocess.run(['lake', 'env', 'lean', '--stdin'], cwd=root/'verif/lean', input=src, text=True,
                         capture_output=True)
    rows = re.findall(r'\[([\d, ]*)\]', out.stdout)
    assert out.returncode == 0 and len(rows) == len(steps), out.stdout+out.stderr
    return {n: sorted(map(int, r.split(','))) for (n, _), r in zip(steps, rows)}

def run(kernel):
    old = '''return (float)(spt_hash4(pix, pass ^ (seed << 16), depth, dim) >> 8) *
           (1.0f / 16777216.0f);'''
    assert kernel.count(old) == 1, 'spt_rnd changed: update the hook'
    with tempfile.TemporaryDirectory() as d:
        d = Path(d)
        (d/'spt_kernel.h').write_text(kernel.replace(old, 'return spt_hook(dim, '+old[7:-1]+');'))
        subprocess.run(['cc', '-O2', '-w', '-I', d, '-I', pt, root/'tests/spectral_pt_dims.c', '-o', d/'t', '-lm'], check=True)
        p = subprocess.run([d/'t'], capture_output=True, text=True)
    rows = {}
    for line in p.stdout.splitlines():
        if not line.startswith('FAIL'):
            name, n, dims = line.split(':')
            rows[name] = (int(n), sorted(map(int, dims.split())))
    return p.returncode, p.stdout, rows

kernel, shader = (pt/'spt_kernel.h').read_text(), (pt/'vk/spt_shade.comp').read_text()
code, text, rows = run(kernel)
assert code == 0, text
model = lean()
ok = True
for name, want in model.items():
    n, got = rows[name]
    good = n > 0 and got == want
    ok &= good
    print(f'{name:20} {n:6} steps  {got}' + ('' if good else f'  FAIL: Lean has {want}'))

reads = lambda s, f: [int(x) for x in re.findall(r'\b'+f+r'\(i, \w+, \w+, (\d+)u', s)]
c, vk = reads(kernel, 'spt_rnd'), reads(shader, 'rnd')
calls = lambda s, f: len(re.findall(r'\b'+f+r'\(', s)) - 1      # less the definition
assert len(c) == calls(kernel, 'spt_rnd') and len(vk) == calls(shader, 'rnd'), 'a read with a computed dimension'
ok &= c == vk
graph = [(pt/p).read_text() for p in ('spt_graph.h', 'vk/spt_graph.comp')]      # draws a layer stack
fresh = reads(graph[0].replace('p->sample', 's').replace('p->depth + 1u', 'd'), 'spt_rnd') == [16] == reads(graph[1].replace('P[i].sample_', 's').replace('P[i].depth + 1u', 'd'), 'rnd')
fresh &= 'spt_rnd(i, p->sample, p->depth + 1u, 16u, s->seed)' in graph[0] and 16 not in c
ok &= fresh
print('graph pass:', 'draws its stack with number 16, which no step reads' if fresh else 'FAIL')
print('Vulkan shader:', 'same reads in the same order' if c == vk else f'FAIL {vk} against {c}')

broken = kernel.replace('d1, 11u,', 'd1, 3u,').replace('d1, 12u,', 'd1, 4u,')
assert broken != kernel
code, text, _ = run(broken)
ok &= code != 0 and 'twice' in text
print('self-test:', 'the old reuse is reported' if 'twice' in text else 'FAIL: the old reuse went unnoticed')
sys.exit(not ok)
