#!/usr/bin/env python3
"""Compare controlled CPU path renders with an independently built MaterialXView.

Run under LightUSD's scripts/xctest.sh. The reference is an 8-bit sRGB capture;
metrics are computed after sRGB decoding, against linear RGB PFM output. A
central crop excludes different sphere tessellations and silhouette coverage.
"""
import argparse
import math
import os
from pathlib import Path
import struct
import subprocess
import tempfile
import zlib


def read_png(path):
    data = Path(path).read_bytes()
    if data[:8] != b'\x89PNG\r\n\x1a\n':
        raise ValueError('invalid PNG signature')
    offset, compressed, width, height, channels = 8, bytearray(), None, None, None
    while offset + 12 <= len(data):
        size = struct.unpack_from('>I', data, offset)[0]
        kind = data[offset + 4:offset + 8]
        body = data[offset + 8:offset + 8 + size]
        if len(body) != size or offset + size + 12 > len(data):
            raise ValueError('truncated PNG')
        if zlib.crc32(kind + body) != struct.unpack_from('>I', data, offset + 8 + size)[0]:
            raise ValueError('PNG checksum mismatch')
        offset += size + 12
        if kind == b'IHDR':
            width, height, depth, color, comp, filt, interlace = struct.unpack('>IIBBBBB', body)
            if (depth, color, comp, filt, interlace) not in ((8, 2, 0, 0, 0), (8, 6, 0, 0, 0)):
                raise ValueError('expected non-interlaced 8-bit RGB/RGBA PNG')
            channels = 3 if color == 2 else 4
        elif kind == b'IDAT':
            compressed.extend(body)
        elif kind == b'IEND':
            break
    if not width or not height or not channels:
        raise ValueError('missing PNG header')
    raw = zlib.decompress(compressed)
    stride = width * channels
    if len(raw) != height * (stride + 1):
        raise ValueError('invalid PNG data length')
    rows, prior = [], bytearray(stride)
    for y in range(height):
        start = y * (stride + 1)
        kind = raw[start]
        row = bytearray(raw[start + 1:start + 1 + stride])
        for x in range(stride):
            a = row[x - channels] if x >= channels else 0
            b = prior[x]
            c = prior[x - channels] if x >= channels else 0
            if kind == 0:
                predictor = 0
            elif kind == 1:
                predictor = a
            elif kind == 2:
                predictor = b
            elif kind == 3:
                predictor = (a + b) // 2
            elif kind == 4:
                p = a + b - c
                pa, pb, pc = abs(p - a), abs(p - b), abs(p - c)
                predictor = a if pa <= pb and pa <= pc else b if pb <= pc else c
            else:
                raise ValueError('unknown PNG filter')
            row[x] = (row[x] + predictor) & 255
        rows.append(row)
        prior = row
    return width, height, channels, rows


def read_pfm(path):
    with Path(path).open('rb') as stream:
        if stream.readline().strip() != b'PF':
            raise ValueError('expected RGB PFM')
        width, height = map(int, stream.readline().split())
        scale = float(stream.readline())
        if not math.isfinite(scale) or scale == 0:
            raise ValueError('invalid PFM scale')
        raw = stream.read()
    count = width * height * 3
    if len(raw) != count * 4:
        raise ValueError('invalid PFM size')
    values = struct.unpack(('<' if scale < 0 else '>') + str(count) + 'f', raw)
    return width, height, [v * abs(scale) for v in values]


def linear_srgb(byte):
    x = byte / 255.0
    return x / 12.92 if x <= 0.04045 else ((x + 0.055) / 1.055) ** 2.4


def write_white_hdr(path):
    # Standard scanline RLE, RGBE=(128,128,128,129) means linear RGB 1.
    width, height = 64, 32
    row = bytes((2, 2, 0, width)) + b''.join(bytes((128 + width, c)) for c in (128, 128, 128, 129))
    Path(path).write_bytes(b'#?RADIANCE\nFORMAT=32-bit_rle_rgbe\n\n-Y 32 +X 64\n' + row * height)


def write_gradient_png(path):
    def chunk(kind, data):
        return (struct.pack('>I', len(data)) + kind + data +
                struct.pack('>I', zlib.crc32(kind + data)))
    rows = b''.join(b'\x00' + b''.join(bytes((int(255*x/15), int(255*y/15), 128))
                                         for x in range(16)) for y in range(16))
    header = struct.pack('>IIBBBBB', 16, 16, 8, 2, 0, 0, 0)
    Path(path).write_bytes(b'\x89PNG\r\n\x1a\n' + chunk(b'IHDR', header) +
                           chunk(b'IDAT', zlib.compress(rows)) + chunk(b'IEND', b''))


def document(shader):
    return ('<materialx version="1.39">' + shader +
            '<surfacematerial name="m" type="material">'
            '<input name="surfaceshader" type="surfaceshader" nodename="s"/>'
            '</surfacematerial></materialx>')


COLOR = '0.2,0.4,0.6'
DIFFUSE = document('<oren_nayar_diffuse_bsdf name="d" type="BSDF">'
                   f'<input name="color" type="color3" value="{COLOR}"/>'
                   '</oren_nayar_diffuse_bsdf><surface name="s" type="surfaceshader">'
                   '<input name="bsdf" type="BSDF" nodename="d"/></surface>')
STANDARD = ('<standard_surface name="s" type="surfaceshader">'
            '<input name="base" type="float" value="1"/>'
            f'<input name="base_color" type="color3" value="{COLOR}"/>'
            '<input name="specular" type="float" value="{weight}"/></standard_surface>')
OPENPBR = ('<open_pbr_surface name="s" type="surfaceshader">'
           '<input name="base_weight" type="float" value="1"/>'
           f'<input name="base_color" type="color3" value="{COLOR}"/>'
           '<input name="specular_weight" type="float" value="{weight}"/></open_pbr_surface>')
EMISSION = document('<standard_surface name="s" type="surfaceshader">'
                    '<input name="base" type="float" value="0"/>'
                    '<input name="specular" type="float" value="0"/>'
                    '<input name="emission" type="float" value="1"/>'
                    f'<input name="emission_color" type="color3" value="{COLOR}"/>'
                    '</standard_surface>')

def place2d_emission(order):
    return document('<place2d name="p" type="vector2">'
                    '<input name="texcoord" type="vector2" value="0.75,0.75"/>'
                    '<input name="pivot" type="vector2" value="0.5,0.5"/>'
                    '<input name="scale" type="vector2" value="2,4"/>'
                    '<input name="offset" type="vector2" value="0.125,0.125"/>'
                    '<input name="rotate" type="float" value="90"/>'
                    f'<input name="operationorder" type="integer" value="{order}"/>'
                    '</place2d><convert name="rgb" type="color3">'
                    '<input name="in" type="vector2" nodename="p"/></convert>'
                    '<standard_surface name="s" type="surfaceshader">'
                    '<input name="base" type="float" value="0"/>'
                    '<input name="specular" type="float" value="0"/>'
                    '<input name="emission" type="float" value="1"/>'
                    '<input name="emission_color" type="color3" nodename="rgb"/>'
                    '</standard_surface>')


def range_emission(values, gamma, do_clamp):
    return document('<range name="r" type="color3">'
                    f'<input name="in" type="color3" value="{values}"/>'
                    f'<input name="gamma" type="color3" value="{gamma}"/>'
                    f'<input name="doclamp" type="boolean" value="{do_clamp}"/>'
                    '</range><standard_surface name="s" type="surfaceshader">'
                    '<input name="base" type="float" value="0"/>'
                    '<input name="specular" type="float" value="0"/>'
                    '<input name="emission" type="float" value="1"/>'
                    '<input name="emission_color" type="color3" nodename="r"/>'
                    '</standard_surface>')


POSITION = document('<position name="p" type="vector3"/>'
                    '<multiply name="half" type="vector3"><input name="in1" type="vector3" nodename="p"/>'
                    '<input name="in2" type="vector3" value="0.5,0.5,0.5"/></multiply>'
                    '<add name="pos" type="vector3"><input name="in1" type="vector3" nodename="half"/>'
                    '<input name="in2" type="vector3" value="0.5,0.5,0.5"/></add>'
                    '<convert name="rgb" type="color3"><input name="in" type="vector3" nodename="pos"/></convert>'
                    '<standard_surface name="s" type="surfaceshader">'
                    '<input name="base" type="float" value="0"/>'
                    '<input name="specular" type="float" value="0"/>'
                    '<input name="emission" type="float" value="1"/>'
                    '<input name="emission_color" type="color3" nodename="rgb"/></standard_surface>')
NOISE = document('<position name="p" type="vector3"/>'
                 '<noise3d name="n" type="float"><input name="position" type="vector3" nodename="p"/>'
                 '<input name="amplitude" type="float" value="0.25"/>'
                 '<input name="pivot" type="float" value="0.5"/></noise3d>'
                 '<convert name="rgb" type="color3"><input name="in" type="float" nodename="n"/></convert>'
                 '<standard_surface name="s" type="surfaceshader">'
                 '<input name="base" type="float" value="0"/>'
                 '<input name="specular" type="float" value="0"/>'
                 '<input name="emission" type="float" value="1"/>'
                 '<input name="emission_color" type="color3" nodename="rgb"/></standard_surface>')

IMAGE = document('<position name="p" type="vector3"/>'
                 '<multiply name="half" type="vector3"><input name="in1" type="vector3" nodename="p"/>'
                 '<input name="in2" type="vector3" value="0.5,0.5,0.5"/></multiply>'
                 '<add name="pos" type="vector3"><input name="in1" type="vector3" nodename="half"/>'
                 '<input name="in2" type="vector3" value="0.5,0.5,0.5"/></add>'
                 '<convert name="uv" type="vector2"><input name="in" type="vector3" nodename="pos"/></convert>'
                 '<image name="tex" type="color3"><input name="file" type="filename" value="gradient.png"/>'
                 '<input name="texcoord" type="vector2" nodename="uv"/></image>'
                 '<standard_surface name="s" type="surfaceshader">'
                 '<input name="base" type="float" value="0"/>'
                 '<input name="specular" type="float" value="0"/>'
                 '<input name="emission" type="float" value="1"/>'
                 '<input name="emission_color" type="color3" nodename="tex"/></standard_surface>')

USD_PREVIEW = document('<UsdPreviewSurface name="s" type="surfaceshader">'
                       '<input name="diffuseColor" type="color3" value="0.2,0.4,0.6"/>'
                       '<input name="emissiveColor" type="color3" value="0,0,0"/>'
                       '<input name="ior" type="float" value="1"/></UsdPreviewSurface>')


def run(command, cwd):
    proc = subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=120)
    if proc.returncode:
        raise RuntimeError(f'command failed ({proc.returncode}): {command!r}\n{proc.stdout}')
    return proc.stdout


def compare(ref, actual):
    width, height, channels, rows = read_png(ref)
    pw, ph, samples = read_pfm(actual)
    if (width, height) != (128, 128) or (pw, ph) != (width, height):
        raise ValueError('render dimensions do not match 128x128')
    means, squares, count = [0.0] * 3, 0.0, 0
    for y in range(44, 84):
        for x in range(44, 84):
            if (x - 63.5) ** 2 + (y - 63.5) ** 2 > 400:
                continue
            for channel in range(3):
                expected = linear_srgb(rows[y][x * channels + channel])
                value = samples[((height - 1 - y) * width + x) * 3 + channel]
                if not math.isfinite(value):
                    raise ValueError('nonfinite radiance')
                error = value - expected
                means[channel] += error
                squares += error * error
            count += 1
    return math.sqrt(squares / (count * 3)), [v / count for v in means]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--viewer', type=Path, required=True)
    parser.add_argument('--materialx-root', type=Path, required=True)
    parser.add_argument('--lusdrender', type=Path, required=True)
    parser.add_argument('--case', action='append', help='run only the named case (repeatable)')
    parser.add_argument('--include-known-differences', action='store_true',
                        help='also report measured material mismatches outside the pass gate')
    # Retain the old diagnostic flag for scripts; all its cases are now gated.
    parser.add_argument('--strict-coat', action='store_true', help=argparse.SUPPRESS)
    args = parser.parse_args()
    viewer, root, render = (p.resolve() for p in (args.viewer, args.materialx_root, args.lusdrender))
    mesh = root / 'resources/Geometry/sphere.obj'
    if not os.environ.get('DISPLAY') or not all(p.is_file() for p in (viewer, mesh, render)):
        raise RuntimeError('a private X display, MaterialXView, sphere.obj, and lusdrender are required')
    cases = [('oren-nayar', DIFFUSE), ('standard-diffuse', document(STANDARD.format(weight='0'))),
             ('openpbr-diffuse', document(OPENPBR.format(weight='0'))), ('emission', EMISSION),
             ('position', POSITION), ('noise3d', NOISE), ('image-gradient', IMAGE),
             ('range-gamma', range_emission('0.25,0.0625,0.5', '2,2,2', 'false')),
             ('range-clamped', range_emission('1.5,-0.25,0.5', '1,1,1', 'true')),
             ('place2d-srt', place2d_emission(0)), ('place2d-trs', place2d_emission(1))]
    colorcorrect = document('<colorcorrect name="c" type="color3">'
                            '<input name="in" type="color3" value="0.25,0.5,0.75"/>'
                            '<input name="saturation" type="float" value="0"/>'
                            '</colorcorrect><standard_surface name="s" type="surfaceshader">'
                            '<input name="base" type="float" value="0"/>'
                            '<input name="specular" type="float" value="0"/>'
                            '<input name="emission" type="float" value="1"/>'
                            '<input name="emission_color" type="color3" nodename="c"/>'
                            '</standard_surface>')
    cases.append(('colorcorrect-saturation', colorcorrect))
    colorcorrect_mixed = document('<colorcorrect name="c" type="color3">'
                                  '<input name="in" type="color3" value="0.2,0.4,0.6"/>'
                                  '<input name="hue" type="float" value="0.1"/>'
                                  '<input name="saturation" type="float" value="0.75"/>'
                                  '<input name="gamma" type="float" value="2"/>'
                                  '<input name="lift" type="float" value="0.1"/>'
                                  '<input name="gain" type="float" value="0.8"/>'
                                  '<input name="contrast" type="float" value="0.8"/>'
                                  '<input name="exposure" type="float" value="0.5"/>'
                                  '</colorcorrect><standard_surface name="s" type="surfaceshader">'
                                  '<input name="base" type="float" value="0"/>'
                                  '<input name="specular" type="float" value="0"/>'
                                  '<input name="emission" type="float" value="1"/>'
                                  '<input name="emission_color" type="color3" nodename="c"/>'
                                  '</standard_surface>')
    cases.append(('colorcorrect-mixed', colorcorrect_mixed))
    fuzz = ('<open_pbr_surface name="s" type="surfaceshader">'
            '<input name="base_color" type="color3" value="0.2,0.4,0.6"/>'
            '<input name="specular_roughness" type="float" value="0.4"/>'
            '<input name="coat_weight" type="float" value="{coat}"/>'
            '<input name="coat_roughness" type="float" value="0.25"/>'
            '<input name="fuzz_weight" type="float" value="{weight}"/>'
            '<input name="fuzz_color" type="color3" value="0.8,0.4,0.2"/>'
            '<input name="fuzz_roughness" type="float" value="{roughness}"/>'
            '</open_pbr_surface>')
    cases += [(f'fuzz-{weight}-coat-{coat}-roughness-{roughness}',
               document(fuzz.format(weight=weight, coat=coat, roughness=roughness)))
              for weight, coat, roughness in (('0.5', '0', '0.5'),
                                               ('1', '0', '0.3'),
                                               ('0.8', '0.7', '0.5'))]
    low_ior = document('<open_pbr_surface name="s" type="surfaceshader">'
                       '<input name="base_weight" type="float" value="0"/>'
                       '<input name="specular_ior" type="float" value="0.8"/>'
                       '<input name="specular_weight" type="float" value="0.25"/>'
                       '<input name="specular_roughness" type="float" value="0.45"/>'
                       '<input name="coat_weight" type="float" value="0"/></open_pbr_surface>')
    cases += [('standard-specular', document(STANDARD.format(weight='1'))),
              ('openpbr-specular', document(OPENPBR.format(weight='1'))),
              ('usd-preview-ior1', USD_PREVIEW), ('dielectric-low-ior', low_ior)]
    coat = ('<open_pbr_surface name="s" type="surfaceshader">'
            '<input name="base_color" type="color3" value="0.2,0.4,0.6"/>'
            '<input name="specular_weight" type="float" value="1"/>'
            '<input name="specular_roughness" type="float" value="0.3"/>'
            '<input name="coat_weight" type="float" value="0.8"/>'
            '<input name="coat_roughness" type="float" value="0.2"/>'
            '<input name="coat_darkening" type="float" value="{dark}"/></open_pbr_surface>')
    cases += [(f'coat-dark-{dark}', document(coat.format(dark=dark)))
              for dark in ('0', '0.5', '1')]
    coat_variant = ('<open_pbr_surface name="s" type="surfaceshader">'
                    '<input name="base_color" type="color3" value="0.2,0.4,0.6"/>'
                    '<input name="specular_ior" type="float" value="{si}"/>'
                    '<input name="specular_roughness" type="float" value="{sr}"/>'
                    '<input name="coat_weight" type="float" value="{cw}"/>'
                    '<input name="coat_ior" type="float" value="{ci}"/>'
                    '<input name="coat_roughness" type="float" value="{cr}"/>'
                    '<input name="coat_darkening" type="float" value="1"/></open_pbr_surface>')
    variants = [('coat-low-rough', '1.3', '0.15', '0.6', '1.7', '0.1'),
                ('coat-inverted', '1.8', '0.7', '0.4', '1.2', '0.4'),
                ('coat-high-rough', '1.5', '0.2', '1', '1.5', '0.9')]
    cases += [(name, document(coat_variant.format(si=si, sr=sr, cw=cw, ci=ci, cr=cr)))
              for name, si, sr, cw, ci, cr in variants]
    extended = ('<open_pbr_surface name="s" type="surfaceshader">'
                '<input name="base_color" type="color3" value="0.2,0.4,0.6"/>'
                '<input name="specular_weight" type="float" value="{weight}"/>'
                '<input name="specular_color" type="color3" value="{tint}"/>'
                '<input name="specular_roughness" type="float" value="0.45"/>'
                '<input name="base_metalness" type="float" value="{metal}"/>'
                '<input name="coat_weight" type="float" value="0.65"/>'
                '<input name="coat_roughness" type="float" value="0.35"/>'
                '<input name="coat_darkening" type="float" value="0.7"/></open_pbr_surface>')
    extended_cases = [('specular-quarter', '0.25', '1,1,1', '0'),
                      ('specular-tinted', '1', '0.4,0.7,1', '0'),
                      ('metal-half', '1', '1,1,1', '0.5'),
                      ('metal-full', '1', '1,1,1', '1')]
    cases += [(name, document(extended.format(weight=weight, tint=tint, metal=metal)))
              for name, weight, tint, metal in extended_cases]
    metal_variant = ('<open_pbr_surface name="s" type="surfaceshader">'
                     '<input name="base_weight" type="float" value="{bw}"/>'
                     '<input name="base_color" type="color3" value="0.2,0.4,0.6"/>'
                     '<input name="specular_weight" type="float" value="{sw}"/>'
                     '<input name="specular_color" type="color3" value="{tint}"/>'
                     '<input name="specular_roughness" type="float" value="0.45"/>'
                     '<input name="base_metalness" type="float" value="{metal}"/>'
                     '<input name="coat_weight" type="float" value="{cw}"/>'
                     '<input name="coat_roughness" type="float" value="0.35"/>'
                     '<input name="coat_darkening" type="float" value="0.7"/></open_pbr_surface>')
    metal_cases = [('metal-quarter-weighted', '0.75', '0.3', '0.4,0.7,0.9', '0.25', '0.65'),
                   ('metal-three-quarter', '1', '1', '1,1,1', '0.75', '0.65'),
                   ('metal-full-tinted', '1', '0.7', '0.4,0.7,1', '1', '0.65'),
                   ('metal-no-coat', '1', '1', '1,1,1', '0.5', '0'),
                   ('metal-soft-weight', '1', '1.5', '1,1,1', '1', '0')]
    cases += [(name, document(metal_variant.format(bw=bw, sw=sw, tint=tint, metal=metal, cw=cw)))
              for name, bw, sw, tint, metal, cw in metal_cases]
    zero_film = document('<open_pbr_surface name="s" type="surfaceshader">'
                         '<input name="base_color" type="color3" value="0.2,0.4,0.6"/>'
                         '<input name="base_metalness" type="float" value="0.5"/>'
                         '<input name="specular_roughness" type="float" value="0.45"/>'
                         '<input name="coat_weight" type="float" value="0"/>'
                         '<input name="thin_film_weight" type="float" value="1"/>'
                         '<input name="thin_film_thickness" type="float" value="0"/>'
                         '</open_pbr_surface>')
    cases.append(('metal-zero-film', zero_film))
    for metal in ('0', '0.5', '1'):
        for weight in ('0.5', '1'):
            shader = ('<open_pbr_surface name="s" type="surfaceshader">'
                      '<input name="base_color" type="color3" value="0.2,0.4,0.6"/>'
                      f'<input name="base_metalness" type="float" value="{metal}"/>'
                      '<input name="specular_roughness" type="float" value="0.45"/>'
                      f'<input name="thin_film_weight" type="float" value="{weight}"/>'
                      '<input name="thin_film_thickness" type="float" value="0.45"/>'
                      '<input name="thin_film_ior" type="float" value="1.3"/>'
                      '</open_pbr_surface>')
            cases.append((f'film-metal-{metal}-weight-{weight}', document(shader)))
    for metal in ('0', '0.5', '1'):
        for weight in ('0.5', '1'):
            shader = ('<open_pbr_surface name="s" type="surfaceshader">'
                      '<input name="base_color" type="color3" value="0.2,0.4,0.6"/>'
                      f'<input name="base_metalness" type="float" value="{metal}"/>'
                      '<input name="specular_roughness" type="float" value="0.45"/>'
                      '<input name="coat_weight" type="float" value="0.65"/>'
                      '<input name="coat_roughness" type="float" value="0.35"/>'
                      f'<input name="thin_film_weight" type="float" value="{weight}"/>'
                      '<input name="thin_film_thickness" type="float" value="0.45"/>'
                      '<input name="thin_film_ior" type="float" value="1.3"/>'
                      '</open_pbr_surface>')
            cases.append((f'coat-film-metal-{metal}-weight-{weight}', document(shader)))
    examples = root / 'resources/Materials/Examples'
    cases += [
        ('official-openpbr-default', (examples / 'OpenPbr/open_pbr_default.mtlx', 'Default')),
        ('official-standard-surface-default',
         (examples / 'StandardSurface/standard_surface_default.mtlx', 'Default')),
        ('official-usd-preview-default',
         (examples / 'UsdPreviewSurface/usd_preview_surface_default.mtlx', 'USD_Default')),
        ('official-openpbr-carpaint', (examples / 'OpenPbr/open_pbr_carpaint.mtlx', 'Car_Paint')),
        ('official-openpbr-glass', (examples / 'OpenPbr/open_pbr_glass.mtlx', 'Glass')),
        ('official-openpbr-velvet', (examples / 'OpenPbr/open_pbr_velvet.mtlx', 'Velvet')),
        ('official-standard-gold', (examples / 'StandardSurface/standard_surface_gold.mtlx', 'Gold')),
        ('official-standard-glass', (examples / 'StandardSurface/standard_surface_glass.mtlx', 'Glass')),
        ('official-standard-plastic', (examples / 'StandardSurface/standard_surface_plastic.mtlx', 'Plastic')),
        ('official-standard-carpaint',
         (examples / 'StandardSurface/standard_surface_carpaint.mtlx', 'Car_Paint')),
        ('official-standard-velvet', (examples / 'StandardSurface/standard_surface_velvet.mtlx', 'Velvet')),
        ('official-standard-copper', (examples / 'StandardSurface/standard_surface_copper.mtlx', 'Copper')),
        ('official-standard-thinfilm',
         (examples / 'StandardSurface/standard_surface_thin_film.mtlx', 'ThinFilm')),
        ('official-usd-preview-gold',
         (examples / 'UsdPreviewSurface/usd_preview_surface_gold.mtlx', 'USD_Gold')),
        ('official-usd-preview-plastic',
         (examples / 'UsdPreviewSurface/usd_preview_surface_plastic.mtlx', 'USD_Plastic')),
    ]
    # Pearl and jade moved into the gate once subsurface matched the reference's
    # plain tinted-diffuse treatment (issue lightrt/05); no known differences remain.
    cases += [
        ('official-openpbr-pearl', (examples / 'OpenPbr/open_pbr_pearl.mtlx', 'Pearl')),
        ('official-standard-jade', (examples / 'StandardSurface/standard_surface_jade.mtlx', 'Jade')),
    ]
    known_differences = []
    if args.include_known_differences:
        cases += known_differences
    if args.case:
        available = {name for name, _ in cases}
        missing = set(args.case) - available
        if missing:
            parser.error(f"unknown cases: {', '.join(sorted(missing))}")
        cases = [(name, source) for name, source in cases if name in args.case]
    failed = False
    with tempfile.TemporaryDirectory(prefix='mtlxview-compare-') as tmp:
        tmp = Path(tmp)
        write_gradient_png(tmp / 'gradient.png')
        env = tmp / 'white.hdr'
        write_white_hdr(env)
        (tmp / 'irradiance').mkdir()
        write_white_hdr(tmp / 'irradiance/white.hdr')
        for name, source in cases:
            # The transmissive OpenPBR sphere needs entry and exit bounces.
            pt_max_depth = '2' if name in ('official-openpbr-glass', 'official-standard-glass') else '1'
            png, pfm = tmp / (name + '.png'), tmp / (name + '.pfm')
            if isinstance(source, tuple):
                material, material_name = source
                material = material.resolve()
                if not material.is_file():
                    raise RuntimeError(f'official MaterialX example is missing: {material}')
            else:
                material, material_name = tmp / (name + '.mtlx'), 'm'
                material.write_text(source, encoding='utf-8')
            run([str(viewer), '--material', str(material), '--mesh', str(mesh), '--meshScale', '1.000001',
                 '--cameraPosition', '0,0,4.18154', '--cameraViewAngle', '45', '--screenWidth', '128',
                 '--screenHeight', '128', '--envRad', str(env), '--envSampleCount', '256',
                 '--enableDirectLight', 'false', '--captureFilename', str(png)], root)
            run([str(render), '--mtlx', str(material), str(pfm), '--mtlx-material', material_name,
                 '-w', '128', '-height', '128', '--path-trace', '--pt-samples', '1024',
                 '--pt-max-depth', pt_max_depth, '--pt-seed', '1', '-viewDir', '0,0,1', '-fitScale', '1'], root)
            rmse, means = compare(png, pfm)
            ok = rmse <= 0.02 and max(map(abs, means)) <= 0.01
            if name.startswith('known-'):
                label = 'KNOWN-DIFFERENCE' if not ok else 'WITHIN-GATE'
            else:
                label = 'PASS' if ok else 'FAIL'
                failed |= not ok
            print(f'{label}: {name}: linear RMSE={rmse:.6f}; '
                  f'channel means=({means[0]:+.6f}, {means[1]:+.6f}, {means[2]:+.6f})', flush=True)
    return int(failed)


if __name__ == '__main__':
    raise SystemExit(main())
