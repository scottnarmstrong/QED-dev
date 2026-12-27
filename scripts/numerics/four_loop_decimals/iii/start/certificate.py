"""The certificates of two reductions on the mass shell (family c without a massive photon), from the repository alone.

usage: certificate.py     writes start/b6.wire and start/b58.wire

The steps are those of ../solve_pair.py. The order of the index vectors is different: here the sum of the additional powers and
of the numerators comes before the set of the lines (option SUMFIRST of lap3.cpp and cert.py).
"""
import collections, itertools, os, pathlib, subprocess, sys
sys.path.append(str(pathlib.Path(__file__).resolve().parents[1]))
import paths

TARGETS = {'b6': ((0, 0, 0, 2, 3, 2, 1, 0, 0), '0', '1'), 'b58': ((1, 1, 0, 1, 1, 3, 0, 1, 0), '1', '1')}   # powers; depth of the search
POINT = '2305843009213693951 1234567890123 987654321987\n'     # prime, d, T
W = paths.WORK / 'start'
W.mkdir(parents=True, exist_ok=True)
run = lambda *a, **k: subprocess.run([sys.executable, *map(str, a)], check=True, **k)
run(paths.HERE / 'relations.py', 'c', '-1')
lap = W / 'lap3'
subprocess.run([os.environ.get('CXX', 'g++'), '-O2', '-std=c++17', '-DSUMFIRST', '-o', str(lap), str(paths.HERE / 'lap3.cpp')], check=True)
lines = [l.split() for l in open(paths.IBP / 'c-1.in')]
p = 1
for _ in range(int(lines[0][0])):
    p += 1 + int(lines[p][0])
head = [' '.join(l) for l in lines[:p + 1]]                    # the relations and the vanishing sectors
sys.argv = ['x', 'c-1']
import symmetries
for name, (n, r, s) in TARGETS.items():
    f = str(W / name)
    open(f + '.in', 'w').write('\n'.join(head + ['1', ' '.join(map(str, n)) + ' 0 0 1']) + '\n')
    top, by = sum(1 << i for i in range(9) if n[i] > 0), collections.defaultdict(list)
    for idm in symmetries.C.cache['c-1']:
        if idm & ~top:
            continue
        sub = [i for i in range(9) if idm >> i & 1]
        for k in range(3):
            for add in itertools.combinations_with_replacement(sub, k):
                lab = [int(i in sub) for i in range(9)]
                for a in add:
                    lab[a] += 1
                by[symmetries.fast(tuple(lab))].append(tuple(lab))
    with open(f + '.sym', 'w') as o:
        for v in by.values():
            for w in v[1:]:
                o.write(' '.join(map(str, v[0] + w)) + '\n')
    with open(f + '.find', 'w') as o:
        subprocess.run([str(lap), f + '.in', 'find', r, s, f + '.eq'], input=POINT, text=True, stdout=o, check=True)
    run(paths.HERE / 'cert.py', f, f + '.wire', env={**os.environ, 'SUMFIRST': '1'})
