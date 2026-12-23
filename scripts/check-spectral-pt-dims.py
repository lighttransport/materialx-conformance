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
tiny = Path(os.environ.get('TINYVDB_SRC', pt.parent/'mtlxrender/deps/tinyvdb'))      # vendor_deps.sh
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
        subprocess.run(['cc', '-O2', '-w', '-I', d, '-I', pt, '-I', tiny, root/'tests/spectral_pt_dims.c', '-o', d/'t', '-lm'], check=True)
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

# particles from the lamps: every number read is one of Lean's, once per branch, in the same order on Vulkan
light, glsl = (pt/'spt_light.h').read_text(), (pt/'vk/spt_light.glsl').read_text()
src = 'import MtlxSpec.Extension.SpectralTransport\nopen MtlxSpec.SpectralTransport\n#eval lightStartDims\n#eval lightStepDims\n'
out = subprocess.run(['lake', 'env', 'lean', '--stdin'], cwd=root/'verif/lean', input=src, text=True, capture_output=True).stdout
want = [list(map(int, r.split(','))) for r in re.findall(r'\[([\d, ]+)\]', out)]
assert len(want) == 2, out
for part, (a, b), (va, vb), dims in zip(('start', 'step'), (('spt_light_start(', 'spt_k_light_start('), ('spt_k_light_shade(', 'spt_k_light_resolve(')),
                                        (('void light_start(', 'void light_resolve('), ('void light_shade(', None)), want):
    c = reads(light.split('SPT_FN void '+a)[1].split(b)[0], 'spt_rnd')
    vk = reads(glsl.split(va)[1].split(vb)[0] if vb else glsl.split(va)[1], 'rnd')
    twice = {d for d in c if c.count(d) > 1}      # 15: thick and thin glass are separate branches; 11: see below
    good = sorted(set(c)) == dims == sorted(set(vk)) and twice <= {11, 15}
    ok &= good
    print(f'particle {part}:', c, 'as in Lean, the same set on Vulkan' if good else f'FAIL: Lean has {dims}, Vulkan {vk}')

# volumes: two generators seeded with two numbers each, which nothing else reads
vol = (pt/'spt_volume.h').read_text()
src = 'import MtlxSpec.Extension.LightVolume\n#eval MtlxSpec.LightVolume.volumeDims\n'
out = subprocess.run(['lake', 'env', 'lean', '--stdin'], cwd=root/'verif/lean', input=src, text=True, capture_output=True).stdout
want = [int(x) for x in re.findall(r'\d+', out.split('[')[1].split(']')[0])]
seeds = [int(x) for x in re.findall(r'spt_vol_rng\(s, i, [^;]*?, (\d+)u, &g\);', vol)]
two = 'spt_hash4(i, pass ^ (s->seed << 16), d1, dim), spt_hash4(i, pass ^ (s->seed << 16), d1, dim + 1u)' in vol
apart = two and vol.count('spt_vol_rng(') == len(seeds) + 1 and 'spt_rnd(' not in vol and sorted(d + k for d in seeds for k in (0, 1)) == want
apart &= not set(want) & set(reads(kernel, 'spt_rnd') + reads(light, 'spt_rnd') + [16])
ok &= apart
print('volumes:', f'seeded with {want}, which no other step reads' if apart else f'FAIL: {seeds}, Lean has {want}')
def block(text, head):
    """The braces after the only `head`."""
    assert text.count(head) == 1, head
    i = j = text.index(head) + len(head)
    n = 1
    while n:
        n += {'{': 1, '}': -1}.get(text[j], 0)
        j += 1
    return text[i:j]


# number 11 is read where a view path meets an ordinary surface and in thick glass: no surface is both
for text, rnd, spec in ((light, 'spt_rnd(i, pass, d1, 11u', 'const int spec = thick ||'), (glsl, 'rnd(i, pass_, d1, 11u', 'const bool spec = thick ||')):
    step = text.split('light_shade(')[1]
    a, b = block(step, 'if (view && !spec) {'), block(step, 'if (thick) {')
    apart = spec in step and a.count(rnd) == b.count(rnd) == 1 and step.count(rnd) == 2
    ok &= apart
    print('particle step: the two reads of 11', 'exclude each other' if apart else 'FAIL: may both happen')
shared = 'spt_rnd(0u, SPT_VIEW_PASS, 0u, 0u, k->seed)'      # the wavelengths of all iterations; a view path does not use its own
assert light.count(shared) == 1 and light.count('spt_rnd(') - 1 == len(re.findall(r'spt_rnd\(i, pass, (0u|d1), \d+u', light)), 'a read with a computed dimension'

broken = kernel.replace('d1, 11u,', 'd1, 3u,').replace('d1, 12u,', 'd1, 4u,')
assert broken != kernel
code, text, _ = run(broken)
ok &= code != 0 and 'twice' in text
print('self-test:', 'the old reuse is reported' if 'twice' in text else 'FAIL: the old reuse went unnoticed')
sys.exit(not ok)
