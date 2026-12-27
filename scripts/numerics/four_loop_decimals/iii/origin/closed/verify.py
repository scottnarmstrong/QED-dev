# Checks of system.pkl against reduced.pkl (target and derivatives of the masters). Exact over Q, except where p or numbers are named.
# system.pkl: names, n; A {(i,j): x}; B {1: .., 2: ..} (B = A + e B1 + e^2 B2); C {(i, master, k): x} = coefficient of e^-k; g.
# x = (coefficients of the numerator as strings, exponents of T, T-1, T-2, T-4, T-16 in the denominator).
import os, pickle, sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ratfun import *
from flint import fmpq_mat, nmod_mat
HERE = os.path.dirname(os.path.abspath(__file__)) + '/'
TAG = os.environ.get('TAG', '')  # '' or '_c1': other choice of one master, see newc1.py
fr = lambda s: fmpq(*map(int, (s.split('/') + ['1'])[:2]))
rf = lambda x: RF(fmpq_poly([fr(c) for c in x[0]]), x[1])
S = pickle.load(open(HERE + 'system%s.pkl' % TAG, 'rb')); n = S['n']; NM = S['names']
G, ND, PREC, EL = pickle.load(open(HERE + 'reduced%s.pkl' % TAG, 'rb'))
A = {k: rf(x) for k, x in S['A'].items()}; B = {a: {k: rf(x) for k, x in S['B'][a].items()} for a in (1, 2)}
C = [{} for _ in range(n)]
for (i, m, k), x in S['C'].items(): C[i][m, k] = rf(x)
D = {m: {b: {j: rf(y) for j, y in x.items()} for b, x in r.items()} for m, r in ND.items()}
def pol(L):
    L = list(L); return [max((x.d[k] for x in L), default=0) for k in range(5)]
def main():
    assert C[0] == {k: rf(x) for k, x in G.items()}; print('row 0 of C = row of the vertex (times 3072): exact')
    dep = {}
    for r in C:
        for (m, k) in r: dep[m] = max(dep.get(m, 0), k)
    bad = [m for m in dep if m != '1' and PREC[m] < dep[m] + 1]; assert not bad, bad; print('every derivative is known to the order depth+1; largest depth', max(dep.values()), ', masters that occur', len(dep))
    nR = 0; ords = set()
    for i in range(n):
        o = {}
        for (m, k), x in C[i].items():
            o = radd(o, {(m, k): x.diff()})
            for b, y in D[m].items(): o = radd(o, {(b, k - j): z for j, z in y.items() if j < PREC[m]}, x)
        for j in range(n):
            for a, M in ((0, A), (1, B[1]), (2, B[2])):
                if (i, j) in M: o = radd(o, {(m, k - a): x for (m, k), x in C[j].items()}, -M[i, j])
        assert all(k < 0 for _, k in o), (i, NM[i]); nR += len({m for m, _ in o}); ords |= {-k for _, k in o}
    print("C' + C D = (A + e B1 + e^2 B2) C + R: exact; R has only the orders", sorted(ords), 'of e;', nR, 'entries: R -> 0, B -> A')
    print('poles at 0,1,2,4,16: A', pol(A.values()), 'without row 0', pol(x for (i, _), x in A.items() if i), 'B1', pol(B[1].values()), 'B2', pol(B[2].values()), 'C', pol(x for r in C for x in r.values()), 'D', pol(z for r in D.values() for y in r.values() for z in y.values()))
    print('entries: A', len(A), 'of them in row 0', sum(1 for i, _ in A if i == 0), 'B1', len(B[1]), 'B2', len(B[2]), 'C', sum(map(len, C)))
    # Fuchsian form without the vertex
    ZK = (0, 1, 3, 4); R = {}
    for k in ZK: R[k] = fmpq_mat(n - 1, n - 1, [0 if (i, j) not in A or A[i, j].d[k] == 0 else resid(A[i, j], k) for i in range(1, n) for j in range(1, n)])
    for i in range(1, n):
        assert (i, 0) not in A
        for j in range(1, n):
            x = ZERO
            for k in ZK: x = x + RF(fmpq_poly([R[k][i - 1, j - 1]]), [int(t == k) for t in range(5)])
            assert x == A.get((i, j), ZERO)
    assert (0, 0) not in A
    print('A without row and column 0 = R0/T + R1/(T-1) + R4/(T-4) + R16/(T-16): exact; column 0 of A is zero')
    R['oo'] = -sum((R[k] for k in ZK), fmpq_mat(n - 1, n - 1))
    for k in ZK + ('oo',):
        c, f = R[k].charpoly().factor(); print('  exponents at', 'infinity (powers of 1/T)' if k == 'oo' else PT[k], {str(-p[0] / p[1]) if p.degree() == 1 else str(p): m for p, m in f}, 'entries', sum(1 for r in R[k].tolist() for x in r if x != 0), 'rank', R[k].rank())
    den = [x.q for k in ZK for r in R[k].tolist() for x in r]; num = [abs(x.p) for k in ZK for r in R[k].tolist() for x in r]; print('  largest denominator', max(den), 'largest numerator', max(num))
def resid(x, k):
    v = x.n(fmpq(PT[k])); assert x.d[k] == 1
    for t in range(5):
        if t != k: v = v / fmpq(PT[k] - PT[t]) ** x.d[t]
    return v
def common(p, r):
    """E and M = E A modulo p as lists of coefficients in x = T - r, for rows.rows"""
    e = pol(A.values()); X = fmpq_poly([r, 1]); pr = lambda c: int(c.p) * pow(int(c.q), -1, p) % p
    def sh(f): return [pr(c) for c in f(X).coeffs()]
    E = fmpq_poly([1])
    for i in range(5): E = E * LIN[i] ** e[i]
    return sh(E), {k: sh(x.up(e)) for k, x in A.items()}
def indep(points=(6, 2), p=251):
    import rows
    for r in points:
        E, M = common(p, r); t = rows.rows(E, M, 0, n, p); print('derivatives of G independent at T =', r, 'modulo', p, ':', t is not None, '' if t is None else '(degree q = %d)' % t['q'])
if __name__ == '__main__': main(); indep()
