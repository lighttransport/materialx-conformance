#!/usr/bin/env python3
"""Validate untrusted witness structure and exact leaf-total accounting.
Does NOT verify physical leaf ranges or certify an albedo table entry.
"""
import argparse
from fractions import Fraction
import json
import math
from pathlib import Path


def rational(text):
    if not isinstance(text,str):
        raise ValueError('endpoint must be a hexadecimal float string')
    value=float.fromhex(text)
    if not math.isfinite(value):
        raise ValueError('nonfinite endpoint')
    return Fraction(value)


def check_tree(node,a=Fraction(0),b=Fraction(1),c=Fraction(0),d=Fraction(1),depth=0):
    if depth>128 or not isinstance(node,dict):
        raise ValueError('invalid tree/depth')
    if set(node)=={'range','domain'}:
        bounds=node['range']
        if not isinstance(bounds,list) or len(bounds)!=2:
            raise ValueError('invalid leaf range')
        lo,hi=map(rational,bounds)
        if not 0<=lo<=hi<=1:
            raise ValueError('invalid leaf bounds')
        domain=node['domain']
        if not isinstance(domain,list) or len(domain)!=4 or tuple(map(rational,domain))!=(a,b,c,d):
            raise ValueError('leaf domain does not match partition position')
        area=(b-a)*(d-c)
        return 1,area,area*lo,area*hi
    if set(node)!={'axis','split','left','right'}:
        raise ValueError('invalid split fields')
    q=rational(node['split'])
    if node['axis']=='u' and a<q<b:
        left=check_tree(node['left'],a,q,c,d,depth+1)
        right=check_tree(node['right'],q,b,c,d,depth+1)
    elif node['axis']=='v' and c<q<d:
        left=check_tree(node['left'],a,b,c,q,depth+1)
        right=check_tree(node['right'],a,b,q,d,depth+1)
    else:
        raise ValueError('invalid split axis/position')
    return tuple(x+y for x,y in zip(left,right))


def check_witness(doc):
    if doc.get('version')!=2 or doc.get('kind')!='untrusted-albedo-partition-witness':
        raise ValueError('unsupported witness format')
    if doc.get('parameterization') not in ('vndf','half','cap'):
        raise ValueError('unknown parameterization')
    params=doc['parameters']
    if not isinstance(params,dict):
        raise ValueError('parameters must be an object')
    if set(params)!={'mu','alpha','eta'}:
        raise ValueError('invalid parameters')
    for bounds in params.values():
        if not isinstance(bounds,list) or len(bounds)!=2 or rational(bounds[0])>rational(bounds[1]):
            raise ValueError('invalid parameter interval')
    result=check_tree(doc['tree'])
    if result[1]!=1:
        raise ValueError('unit square not covered')
    summary=doc['summary']
    if not isinstance(summary,list) or len(summary)!=2:
        raise ValueError('summary must be an endpoint pair')
    lo,hi=map(rational,summary)
    if not 0<=lo<=result[2]<=result[3]<=hi<=1:
        raise ValueError('summary fails exact leaf accounting')
    return result[0]


def partition_tokens(node):
    """Export split topology only; untrusted numerical leaf ranges are discarded."""
    if 'range' in node:
        return ['L']
    q=rational(node['split'])
    return [('U' if node['axis']=='u' else 'V'),str(q.numerator),str(q.denominator),
            *partition_tokens(node['left']),*partition_tokens(node['right'])]


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('witness',type=Path,nargs='+')
    ap.add_argument('--partition-out',type=Path,help='write UVP1 split topology only; numerical bounds are discarded')
    args=ap.parse_args()
    if args.partition_out and len(args.witness)!=1:
        ap.error("--partition-out requires exactly one witness")
    for path in args.witness:
        doc=json.loads(path.read_text())
        count=check_witness(doc)
        if args.partition_out:
            args.partition_out.write_text("UVP1\n"+" ".join(partition_tokens(doc['tree']))+"\n")
        print(f'{path}: {count} leaves structurally valid; physical bounds UNVERIFIED')

if __name__=='__main__': main()
