"""Adds to ibp/TAG.in.want the masters of ibp/TAG.find with one more power of the massive photon.

usage: want.py TAG
"""
import sys
import paths
tag = sys.argv[1]
ph, wanted = int(tag[1]), set()
want = paths.IBP / (tag + '.in.want')
if want.exists():
    wanted = {tuple(map(int, l.split())) for l in want.read_text().splitlines()}
for line in open(paths.IBP / (tag + '.find')):
    for a in line.split()[1:]:
        lab = list(map(int, a.split(':')[0].split(',')))
        if lab[ph] > 0:
            lab[ph] += 1
            wanted.add(tuple(lab))
want.write_text(''.join(' '.join(map(str, l)) + '\n' for l in sorted(wanted)))
