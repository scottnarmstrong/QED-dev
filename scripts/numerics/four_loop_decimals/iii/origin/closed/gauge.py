# gauge transformations of a linear system over Q(T): F = S F_old, with simple poles as the aim
import sys
from ratfun import *
T1 = fmpq_poly([0, 1])
class Sys:
    def __init__(s, A, L):
        s.L = list(L); s.A = {i: {} for i in s.L}; s.S = {i: {i: ONE} for i in s.L}
        for (i, j), x in A.items(): s.A[i][j] = x
    def scale(s, i, e):
        """F_i -> prod (T-z)^e_z F_i"""
        up = ONE; n = fmpq_poly([1]); d = [0] * 5; lg = ZERO
        for k in range(5):
            if e[k] > 0: n = n * LIN[k] ** e[k]
            elif e[k] < 0: d[k] = -e[k]
            if e[k]: lg = lg + RF(fmpq_poly([e[k]]), [int(k == t) for t in range(5)])
        f = RF(n, d); g = RF(prod_([LIN[k] ** -e[k] for k in range(5) if e[k] < 0]), [max(x, 0) for x in e])
        s.A[i] = {j: x * f for j, x in s.A[i].items()}
        for l in s.L:
            if i in s.A[l]: s.A[l][i] = s.A[l][i] * g
        s.put(i, i, s.A[i].get(i, ZERO) + lg); s.S[i] = {j: x * f for j, x in s.S[i].items()}
    def put(s, i, j, x):
        if x: s.A[i][j] = x
        else: s.A[i].pop(j, None)
    def add(s, i, j, g):
        """F_i -> F_i + g F_j"""
        if not g: return
        s.A[i] = radd(s.A[i], s.A[j], g); s.A[i] = radd(s.A[i], {j: g.diff()})
        for l in s.L:
            if i in s.A[l]: s.A[l] = radd(s.A[l], {j: -(s.A[l][i] * g)})
        s.S[i] = radd(s.S[i], s.S[j], g)
    def res(s, i, j, k): return res(s.A[i].get(j, ZERO), k)
    def flat(s): return {(i, j): x for i in s.L for j, x in s.A[i].items()}
def prod_(l):
    o = fmpq_poly([1])
    for x in l: o = o * x
    return o
def taylor(p, z, n): # first n coefficients at z
    o = []
    for _ in range(n): a, r = divmod(p, fmpq_poly([-z, 1])); o.append(r[0]); p = a
    return o
def laurent(x, k, n=1):
    """leading n coefficients at the point number k, from the pole order x.d[k]"""
    z = PT[k]; m = x.d[k]; num = taylor(x.n, z, n); den = fmpq_poly([1])
    for t in range(5):
        if t != k: den = den * LIN[t] ** x.d[t]
    den = taylor(den, z, n); o = []
    for a in range(n): o.append((num[a] - sum((den[b] * o[a - b] for b in range(1, a + 1)), fmpq(0))) / den[0])
    return m, o
def res(x, k): # residue for a pole of order <= 1
    if not x or x.d[k] == 0: return fmpq(0)
    assert x.d[k] == 1, x; return laurent(x, k)[1][0]
def deginf(x): return x.n.degree() - sum(x.d)
def lead(x): return x.n[x.n.degree()] # denominators are monic
def atinf(x): # coefficient of 1/T for deg <= -1
    if not x or deginf(x) < -1: return fmpq(0)
    assert deginf(x) == -1; return lead(x)
from flint import fmpq_mat
def solve_lin(N, v):
    """a solution of N x = v (lists), free unknowns 0; None if there is no solution"""
    n, m = len(N), len(N[0]); M = fmpq_mat(n, m + 1, [y for r, b in zip(N, v) for y in list(r) + [b]]).rref(); M = (M[0] if isinstance(M, tuple) else M).tolist(); x = [fmpq(0)] * m
    for r in M:
        p = next((c for c in range(m + 1) if r[c] != 0), None)
        if p is None: break
        if p == m: return None
        x[p] = r[m]
    return x
def offdiag(s, I, J, log):
    """simple poles (also at infinity) in the block (I, J), if possible"""
    bl = lambda f, A, B: [[f(s.A[i].get(j, ZERO)) for j in B] for i in A]
    def step(k, sg, B, aI, aJ, mk):
        # aI G + sg k G - G aJ = B   (sg = +1 finite; at infinity the sign is turned)
        n, m = len(I), len(J); N = []; v = []
        for r in range(n):
            for c in range(m):
                row = [fmpq(0)] * (n * m)
                for t in range(n): row[t * m + c] += aI[r][t]
                for t in range(m): row[r * m + t] -= aJ[t][c]
                row[r * m + c] += sg * k; N.append(row); v.append(B[r][c])
        x = solve_lin(N, v)
        if x is None: return False
        for r in range(n):
            for c in range(m):
                if x[r * m + c]: s.add(I[r], J[c], mk(x[r * m + c]))
        return True
    for k in range(5):
        while True:
            m = max((s.A[i][j].d[k] for i in I for j in J if j in s.A[i]), default=0)
            if m <= 1: break
            B = bl(lambda x: laurent(x, k)[1][0] if x and x.d[k] == m else fmpq(0), I, J)
            e = [(m - 1) * int(t == k) for t in range(5)]
            if not step(m - 1, 1, B, bl(lambda x: res(x, k), I, I), bl(lambda x: res(x, k), J, J), lambda c: RF(fmpq_poly([c]), e)): log.append((I[0], J[0], PT[k], m)); return False
    while True:
        m = max((deginf(s.A[i][j]) for i in I for j in J if j in s.A[i]), default=-1)
        if m <= -1: return True
        B = bl(lambda x: lead(x) if x and deginf(x) == m else fmpq(0), I, J)
        if not step(m + 1, -1, B, bl(atinf, I, I), bl(atinf, J, J), lambda c: RF(fmpq_poly([0] * (m + 1) + [c]))): log.append((I[0], J[0], 'oo', m)); return False
def apply(s, B, S, Si):
    """F_B -> S F_B for a matrix S over Q(T) with the inverse Si"""
    n = len(B); rows = {}; Srows = {}
    for r in range(n):
        o = {}; t = {}
        for c in range(n):
            if S[r][c]: o = radd(o, s.A[B[c]], S[r][c]); t = radd(t, s.S[B[c]], S[r][c])
        rows[B[r]] = o; Srows[B[r]] = t
    s.A.update(rows); s.S.update(Srows)
    for l in s.L:
        if any(b in s.A[l] for b in B):
            old = [s.A[l].get(b, ZERO) for b in B]
            for c in range(n):
                x = ZERO
                for r in range(n):
                    if old[r] and Si[r][c]: x = x + old[r] * Si[r][c]
                s.put(l, B[c], x)
    for r in range(n):
        for c in range(n):
            x = ZERO
            for t in range(n): x = x + S[r][t].diff() * Si[t][c]
            if x: s.put(B[r], B[c], s.A[B[r]].get(B[c], ZERO) + x)
def null(M): # right null space, list of vectors
    n = M.ncols(); R = M.rref(); R = (R[0] if isinstance(R, tuple) else R).tolist(); pv = []
    for r in R:
        p = next((c for c in range(n) if r[c] != 0), None)
        if p is not None: pv.append((p, r))
    o = []; ps = [p for p, _ in pv]
    for f in range(n):
        if f not in ps:
            v = [fmpq(0)] * n; v[f] = fmpq(1)
            for p, r in pv: v[p] = -r[f]
            o.append(v)
    return o
def resmat(s, B, k): # k = 0..4 or 'oo'
    f = atinf if k == 'oo' else (lambda x: res(x, k))
    return fmpq_mat(len(B), len(B), [f(s.A[i].get(j, ZERO)) for i in B for j in B])
def balance(s, B, k1, a, k2, b, pick=(0, 0)):
    """raises the exponent a at the point k1 by one, lowers b at k2 (at infinity: the coefficient of 1/T is lowered/raised)"""
    n = len(B); E = lambda x: fmpq_mat(n, n, [x if i == j else fmpq(0) for i in range(n) for j in range(n)])
    us = null(resmat(s, B, k1) - E(fmpq(a))); vs = null((resmat(s, B, k2) - E(fmpq(b))).transpose()); c = [(u, v) for u in us for v in vs if sum(x * y for x, y in zip(u, v)) != 0]
    if len(c) <= pick[0]: return False
    u, v = c[pick[0]]; w = sum(x * y for x, y in zip(u, v)); Pm = [[u[i] * v[j] / w for j in range(n)] for i in range(n)]
    e1 = [0] * 5; e2 = [0] * 5
    n1 = fmpq_poly([1]) if k1 == 'oo' else LIN[k1]; n2 = fmpq_poly([1]) if k2 == 'oo' else LIN[k2]
    if k1 != 'oo': e1[k1] = 1
    if k2 != 'oo': e2[k2] = 1
    f, g = RF(n1, e2), RF(n2, e1)
    S = [[(q(int(i == j)) - q(Pm[i][j])) + f * Pm[i][j] for j in range(n)] for i in range(n)]; Si = [[(q(int(i == j)) - q(Pm[i][j])) + g * Pm[i][j] for j in range(n)] for i in range(n)]
    apply(s, B, S, Si); return True
