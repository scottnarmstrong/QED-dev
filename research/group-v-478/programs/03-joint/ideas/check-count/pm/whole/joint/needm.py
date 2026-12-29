"""needm.py PART.. : for each group of the hosts 0-2 whose runs exist: the smallest m with integral notes, and the common divisors of the long registers"""
import sys, math, collections
sys.dont_write_bytecode = True; sys.path[:0] = [((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/ideas/check-count/pm/whole/joint/')]
import blocks, hostfile as hf, runs as rs, os
from fractions import Fraction as Fr
X, N, _ = blocks.hosts(); R = rs.Runs(0); have = {p for p in map(lambda i: '%02d' % i, range(1, 24)) if os.path.exists(rs.W + 'FactorRuns/Lines%s.lean' % p)}
for h in (0, 1, 2):
    num = hf.numtable(h); H = X[h]; sm = {}; C = collections.Counter(); D = collections.Counter(); E = []
    for i, (y, x) in enumerate(H['sm']):
        if R.part[y] not in have: continue
        fn, rn, ws, _ = R.factor(h, y, x); T = []
        for w, n in zip(ws, rn):
            j, b, d, L = R.reader.last(fn, n); T += hf.as_list(L, hf.exponents(w, num, R.reader.ls(fn, n)))
        sm[i] = hf.norm(T)
    print('host', h, 'small known', len(sm), 'of', len(H['sm']), 'common divisor of the small lists', collections.Counter((hf.val(H['sm'][i][1]), math.gcd(*[z for _, p in T for z in p])) for i, T in sm.items()))
    for g in H['groups']:
        if any(j not in sm for t in g['ts'] for j in t[3]): C['small unknown'] += 1; continue
        T = hf.norm([(a, [t[2] * z for z in p]) for t in g['ts'] for a, p in hf.prod([sm[j] for j in t[3]])])
        c = math.gcd(*[z for _, p in T for z in p]); need = Fr(16 * c, 1) / (Fr(g['q']) * hf.val(g['x'])); need = need.denominator    # 16 m * c / (q q') integral
        gl = None
        if R.part[g['row']] in have:
            fn, rn, ws, _ = R.factor(h, g['row'], g['x']); gl = math.gcd(*[z for n in rn for _, v in R.reader.last(fn, n)[3] for z in hf.hg.digits(v)])
        C[need, gl] += 1; E.append((need, gl, g['row'], len(T)))
    print('  (m needed, common divisor of the long registers): groups', dict(C)); print('  ', sorted(E, key=lambda e: -e[0])[:12])
