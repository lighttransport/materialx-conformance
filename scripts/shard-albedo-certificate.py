#!/usr/bin/env python3
"""Split a cached certificate into reproducible, kernel-checked proof chunks.

This is untrusted source generation. Every leaf theorem and the final assembly
still require Lean kernel checking. By default every chunk imports only the base, so all chunks
of a certificate build in parallel; `--two-lanes` chains them into two dependency lanes, the
layout of the older manifests (`lanes: 2`). Predecessor certificates build before the base.
"""
import argparse
import hashlib
import json
from pathlib import Path
import importlib.util
import re

PREDECESSORS = [
    'MtlxSpec.AlbedoCertifiedStripScale',
    'MtlxSpec.AlbedoCertifiedHighRoughScale',
    'MtlxSpec.AlbedoCertificates.Cell1_62_63',
]


def _converter(script):
    """`convert` of a sibling script (a script name, not an importable module)."""
    path = Path(__file__).resolve().parent/script
    spec = importlib.util.spec_from_file_location(script.replace('-', '_')[:-3], path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.convert


def dyadic_converter():
    return _converter('dyadic-albedo-certificate.py')


def shards(source, chunk_size=32, predecessors=None, dyadic=False, indexed=False, float_generator=False, two_lanes=False):
    name = re.search(r'^namespace ((?:Cell|Region)\d+(?:_\d+)+)$', source, re.M)[1]
    predecessors = PREDECESSORS if predecessors is None else predecessors
    assert 'CachedAlbedoCertificate params true' in source, 'expected cached isotropic cell certificate'
    if indexed:
        source = _converter('indexed-albedo-certificate.py')(source)
    starts = list(re.finditer(r'^private noncomputable def leaf(\d+)Half\b', source, re.M))
    assert [int(m[1]) for m in starts] == list(range(len(starts))) and starts
    tail = re.search(r'^noncomputable def certificate :', source, re.M).start()
    closing = f'end {name}\nend MtlxSpec.Certified.AlbedoCertificates\n'
    assert source.endswith(closing)
    prefix = 'MtlxSpec.AlbedoCertificateData.'+name
    directory = Path(*prefix.split('.'))
    base = source[:starts[0].start()]
    base = re.sub(r'^private noncomputable def (node\d+)\b', r'noncomputable def \1', base, flags=re.M)
    base = ''.join('import '+module+'\n' for module in predecessors)+base+closing
    files = {directory/'Base.lean': base}
    options = source[source.index('open MtlxSpec.AlbedoTableLookup'):source.index('noncomputable def params')]
    namespace = 'namespace MtlxSpec.Certified.AlbedoCertificates\nnamespace '+name+'\n'
    count = (len(starts)+chunk_size-1)//chunk_size
    for chunk in range(count):
        wave = chunk//2 if two_lanes else 0
        imports = [prefix+'.Base']
        if wave:
            imports += [prefix+f'.Chunk{previous:03d}' for previous in range(2*(wave-1),2*wave)]
        first = chunk*chunk_size
        last = min(len(starts), first+chunk_size)
        end = starts[last].start() if last<len(starts) else tail
        body = source[starts[first].start():end]
        body = re.sub(r'^private noncomputable def (checkedLeaf\d+)\b', r'noncomputable def \1', body, flags=re.M)
        chunk_text = ''.join('import '+m+'\n' for m in imports)+namespace+options+body+closing
        if dyadic:
            try:
                chunk_text = dyadic_converter()(chunk_text)
            except ValueError:
                pass  # a bound finer than the dyadic scale: this chunk keeps the rational checker
        files[directory/f'Chunk{chunk:03d}.lean'] = chunk_text
    final_first = 2*((count-1)//2) if two_lanes else 0
    imports = [prefix+f'.Chunk{chunk:03d}' for chunk in range(final_first,count)]
    files[Path('MtlxSpec/AlbedoCertificates')/(name+'.lean')] = ''.join('import '+m+'\n' for m in imports)+namespace+options+source[tail:]
    metadata = {'schema':'cached-albedo-proof-chunks-v1', ('region' if name.startswith('Region') else 'cell'):name,
                'source_sha256':hashlib.sha256(source.encode()).hexdigest(),
                'leaves':len(starts), 'chunk_leaves':chunk_size, 'lanes':2 if two_lanes else count,
                'predecessors':predecessors, 'chunks':count,
                **({'leaf_checker':'indexed'} if indexed else {'leaf_checker':'dyadic'} if dyadic else {}),
                **({'candidates':'float'} if float_generator else {}),
                'files':{str(path):hashlib.sha256(text.encode()).hexdigest() for path,text in files.items()}}
    files[Path('certificates/albedo/shards')/(name+'.json')] = json.dumps(metadata,indent=2,sort_keys=True)+'\n'
    return files, metadata


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('--lean-dir', type=Path, default=Path(__file__).resolve().parents[1]/'verif/lean')
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--regenerate', action='store_true',
                        help='Rewrite the (gitignored) proof sources; the tracked manifest must match')
    parser.add_argument('--dyadic', action='store_true',
                        help='Check each leaf with the dyadic checker (MtlxSpec.AlbedoDyadicWitness)')
    parser.add_argument('--indexed', action='store_true',
                        help='Indexed leaf witnesses (MtlxSpec.AlbedoIndexedWitness); implies no --dyadic')
    parser.add_argument('--two-lanes', action='store_true',
                        help='chain the chunks into two dependency lanes (manifests with `lanes: 2`)')
    parser.add_argument('--float-candidates', action='store_true',
                        help='record that the source was generated with `--float` (regeneration repeats it)')
    parser.add_argument('--after', action='append', help='Predecessor proof module; repeat to bound the build wave')
    args = parser.parse_args()
    files, metadata = shards(args.certificate.read_text(), predecessors=args.after, dyadic=args.dyadic and not args.indexed,
                             indexed=args.indexed, float_generator=args.float_candidates,
                             two_lanes=args.two_lanes)
    if not args.check and not args.regenerate:
        for relative in files:
            assert not (args.lean_dir/relative).exists(), f"refusing to overwrite existing proof source: {relative}"
    for relative, content in files.items():
        path = args.lean_dir/relative
        if args.check or (args.regenerate and relative.suffix == '.json'):
            assert path.read_text() == content, f'proof chunk drift: {relative}'
        else:
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_text(content)
    print(f"{metadata['leaves']} leaves in {metadata['chunks']} proof chunks; kernel acceptance required")


if __name__ == '__main__':
    main()
