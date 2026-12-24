"""Step 4 of Proposition C on the definitions: is each soft term a FINITE sum of (function of the soft parameters) x (function of the hard parameters)?
Matrix M[i,j] = term(soft point i, hard point j), 26 x 26 random rational points, d = 4 (exponentials included, except f3j: rational part, whose exponentials split as well).
Numerical rank at 60 digits (elimination with full pivoting; pivots relative). A bare term has full rank (control). Soft set tried: photon(s) of the letter + every subset of electrons.
usage: split_rank.py family"""
import sys, itertools, random, os
sys.dont_write_bytecode = True
fam = sys.argv[1]; HERE = os.path.dirname(os.path.abspath(__file__))
src = open(HERE + ('/rays_uv_j.py' if fam == 'j' else '/rays_uv.py')).read().split("if __name__")[0]; exec(src); mp.mp.dps = 60
if fam == 'j':
    L = 6; NMS = list(T_); name = str; soft = lambda k: True; _v = value
    def value(k, a): q = _v(k, a); return mp.mpf(q.numerator) / q.denominator
n = 26; random.seed(3); pt = lambda: Fr(random.randrange(20, 400), random.randrange(20, 400)); PS = [[pt() for _ in range(L)] for _ in range(n)]; PH = [[pt() for _ in range(L)] for _ in range(n)]
def rank(M):
    M = [r[:] for r in M]; top = None; r = 0; piv = []
    for s in range(n):
        v, i, j = max(((abs(M[i][j]), i, j) for i in range(s, n) for j in range(s, n)), key=lambda t: t[0])
        if top is None: top = v
        piv.append(v / top if top else 0)
        if v == 0 or v / top < mp.mpf(10) ** -40: break
        r += 1; M[s], M[i] = M[i], M[s]
        for row in M: row[s], row[j] = row[j], row[s]
        for i in range(s + 1, n):
            f_ = M[i][s] / M[s][s]
            if f_: M[i] = [x - f_ * y for x, y in zip(M[i], M[s])]
    return r, mp.nstr(piv[-1], 2)
def ph(k):
    s = name(k)
    if fam == 'g': return (0, 1)
    if fam == 'b': return (0, 1) if ('D' in s and 'E' not in s) else (1,)
    if fam == 'h': return (0,) if 'C' in s else (0, 1) if 'D' in s else (0, 2)
    if fam == 'i': return (0,)
    return (0,) if 'C' in s else (0, 1)
def job(t):
    k, S = t; return name(k), S, rank([[value(k, [PS[i][l] if l in S else PH[j][l] for l in range(L)]) for j in range(n)] for i in range(n)])
if __name__ == '__main__':
    import multiprocessing as MP
    jobs = [(k, ph(k) + e) for k in NMS if soft(k) for m in range(1, L - 3 + 1) for e in itertools.combinations(range(3, L), m)]
    if fam == 'i': jobs = [(k, S) for k, S in jobs if len(S) <= 3]
    res = {}
    with MP.get_context('fork').Pool(8) as p:
        for nm_, S, r in p.imap_unordered(job, jobs): res.setdefault(nm_, []).append((r[0], S, r[1]))
    for k, l in sorted(res.items()):
        l.sort(); print('f3' + fam, f'{k:9}', 'soft set', l[0][1], 'rank', l[0][0], 'next pivot', l[0][2], '| next best sets', [(a, b) for a, b, _ in l[1:4]])
    if fam in 'bh':
        k = NMS[0]; print('   control, bare term', name(k), [(S, job((k, S))[2][0]) for S in sorted({s for v in res.values() for s in [min(v)[1]]})])
