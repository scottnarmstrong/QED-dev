# reconstruct the reduced rows over Q(T) from values modulo p: python recF.py ORDER npoints out.pkl
import sys, pickle, time
from basis1 import *
from flint import fmpq, fmpq_poly, nmod_poly, nmod
from ratfun import RF
KEYS = {'top': lambda x: (-num(x[0]), -x[1]), 'high': lambda x: (-x[1], -num(x[0])), 'low': lambda x: (x[1], -num(x[0]))}
def rat(a, Q):
    r0, r1, t0, t1 = Q, a % Q, 0, 1
    while 2 * r1 * r1 > Q: w = r0 // r1; r0, r1, t0, t1 = r1, r0 - w * r1, t1, t0 - w * t1
    if t1 < 0: r1, t1 = -r1, -t1
    return fmpq(r1, t1), r1.bit_length() if r1 >= 0 else (-r1).bit_length(), t1.bit_length()
class Rec:
    def __init__(s, xs, p):
        s.xs, s.p = xs, p; X = nmod_poly([0, 1], p); s.M = nmod_poly([1], p)
        for x in xs: s.M = s.M * (X - x)
        s.other = set(); s.maxdeg = 0; s.bits = 0; dM = s.M.derivative(); s.w = [nmod(1, p) / dM(nmod(x, p)) for x in xs]
        s.L = [divmod(s.M, X - x)[0] * w for x, w in zip(xs, s.w)]
    def __call__(s, ys):
        """RF with the given values"""
        p = s.p
        if not any(ys): return [], [0] * 5
        f = nmod_poly([0], p)
        for y, l in zip(ys, s.L): f = f + l * int(y)
        r0, r1, t0, t1 = s.M, f, nmod_poly([0], p), nmod_poly([1], p); best = None
        while True:
            c = max(r1.degree(), 0) + t1.degree()
            if best is None or c < best[0]: best = (c, r1, t1)
            if r1.degree() <= 0: break
            w, r = divmod(r0, r1); r0, r1 = r1, r; t0, t1 = t1, t0 - w * t1
        assert best[0] <= len(s.xs) - 3, ('degree', best[0]); s.maxdeg = max(s.maxdeg, best[0])
        n, d = best[1], best[2]; e = [0] * 5
        for i, z in enumerate(PT):
            l = nmod_poly([-z % p, 1], p)
            while d.degree() > 0 and int(d(nmod(z, p))) == 0: d = divmod(d, l)[0]; e[i] += 1
        if d.degree(): s.other.add(tuple(int(c) for c in (d * (1 / d[d.degree()])).coeffs())); return None
        n = n * (1 / d[0]); return [int(x) for x in n.coeffs()], e
P2 = 2305843009213693921
def crt(a, b, stat):
    if a is None or b is None: return None
    (x, e), (y, f) = a, b; n = max(len(x), len(y)); assert list(e) == list(f); x = x + [0] * (n - len(x)); y = y + [0] * (n - len(y)); iv = pow(P, -1, P2); c = []
    for u, v in zip(x, y): r, k, l = rat(u + P * ((v - u) * iv % P2), P * P2); c.append(r); stat[0] = max(stat[0], k + l)
    return RF(fmpq_poly(c), e)
def reduced(order, npts, UU):
    O, F1, R1 = reduced1(order, npts, UU[0]); _, F2, R2 = reduced1(order, npts, UU[1]); st = [0]; f = lambda A, B: {i: {j: crt(A[i][j], B[i][j], st) for j in A[i]} for i in A}
    F, R = f(F1, F2), f(R1, R2); print('  bits', st[0], 'of 122'); return O, F, R
def reduced1(order, npts, U):
    O = sorted(U.keys, key=KEYS[order] if isinstance(order, str) else order); xs = [1000003 + 7919 * i for i in range(npts)]; V = []; piv = None
    for x in xs:
        mp, pp, ma, pa = U.rr(O, x); assert piv in (None, (pp, pa)); piv = (pp, pa); V.append((mp, ma))
    R = Rec(xs, U.p); N = len(O); new = [j for j in piv[1] if j not in piv[0]]
    F = {}; Pr = {}
    for i, j in enumerate(piv[1]):
        if j in new: F[O[j]] = {O[c]: R([v[1][i][c] for v in V]) for c in range(N) if any(int(v[1][i][c]) for v in V[:3])}
    for i, j in enumerate(piv[0]): Pr[O[j]] = {O[c]: R([v[0][i][c] for v in V]) for c in range(N) if any(int(v[0][i][c]) for v in V[:3])}
    print(order, 'n', len(F), 'other factors', R.other, 'largest degree', R.maxdeg, 'p', U.p); return O, F, Pr
def nablaR(row, D):
    from ratfun import radd, ZERO
    o = {}
    def ad(k, y):
        o[k] = o[k] + y if k in o else y
    for (m, k), x in row.items():
        ad((m, k), x.diff())
        for j in range(k + 1):
            for b, y in D[j].get(m, {}).items(): ad((b, k - j), x * y)
    return {k: y for k, y in o.items() if y}
def loadD(): return [{m: {b: RF(fmpq_poly([fmpq(*map(int, (c.split('/') + ['1'])[:2])) for c in x[0]]), x[1]) for b, x in r.items()} for m, r in d.items()} for d in Dl]
def matrix(F, Pr):
    """the matrix of the derivatives of the rows F modulo the rows Pr; also checks that nothing is left"""
    from ratfun import radd
    D = loadD(); A = {}
    for i, row in F.items():
        o = nablaR(row, D)
        for k in [k for k in o if k in Pr]: o = radd(o, Pr[k], -o[k])
        a = {j: o[j] for j in o if j in F}
        for j, x in a.items(): o = radd(o, F[j], -x); A[i, j] = x
        assert not o, ('not closed', i, len(o))
    return A
def matrix_old(F):
    from ratfun import radd, ZERO
    D = [{m: {b: RF(fmpq_poly([fmpq(*map(int, (c.split('/') + ['1'])[:2])) for c in x[0]]), x[1]) for b, x in r.items()} for m, r in d.items()} for d in Dl]
    A = {}
    for i, row in F.items():
        o = {}
        for (m, k), x in row.items():
            if (m, k) in F: o[m, k] = o.get((m, k), ZERO) + x.diff()
            for j in range(k + 1):
                for b, y in D[j].get(m, {}).items():
                    if (b, k - j) in F: o[b, k - j] = o.get((b, k - j), ZERO) + x * y
        for j, x in o.items():
            if x: A[i, j] = x
    return A
def stat(A, nm=''):
    n = len({i for i, _ in A} | {j for _, j in A}); pol = [max(x.d[i] for x in A.values()) for i in range(5)]
    dg = max(x.n.degree() - sum(x.d) for x in A.values()); E = sum(pol)
    print(nm, 'functions', n, 'entries', len(A), 'largest pole orders at 0,1,2,4,16', pol, 'degree at infinity', dg, 'degree of M for a common E', E + dg, 'numerator terms', sum(len(x.n.coeffs()) for x in A.values()))
if __name__ == '__main__':
    U = (Quot(), Quot(p=P2))
    for o in sys.argv[2:]:
        t = time.time(); O, F, Pr = reduced(o, int(sys.argv[1]), U); 
        if any(x is None for R in (F, Pr) for r in R.values() for x in r.values()): print('other factors'); continue
        A = matrix(F, Pr); stat(A, o); sv = lambda R: {i: {j: (list(map(str, x.n.coeffs())), x.d) for j, x in r.items()} for i, r in R.items()}; pickle.dump((O, sv(F), sv(Pr)), open('F_%s.pkl' % o, 'wb')); print(time.time() - t, flush=True)
