# The target G (times 3072) and the system of the masters, exact over Q, as rows over the level functions.
# Masters: b0..b86 (finite integrals of masters/basis.pkl; b0 = -1/(2+e) is a rational function of e and is removed) and the
# products of the counterterms. All values are divided by Gamma(1-e/2) for each loop, e = d-4.
#   '1'  the constant 1;  Lg, Bt, V, S212, S312, S213, M8, S3 as in gt/ct2 (S3, without T, is expressed by w and s);
#   w.X = (omega(e)-1)/e^2 X  with S0 = R0(e) omega(e), S0 the two-loop integral with two massless photons and one electron;
#   s.X = (S3 + w/2)/e X, X = 1, Lg, Bt, with S3 the finite sunrise with three electrons (label (0,0,2,2,1)):
#         S3 = -pi^2/12 + O(e), w = pi^2/6 + O(e), so s is finite.
# A row is a dictionary (master, k) -> RF : sum_k e^-k coefficient * master ; terms of positive order in e are dropped.
import pickle, os
from math import comb
from flint import fmpq, fmpq_poly
from ratfun import *
GT = os.environ.get('GT', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'gt')) + '/'
A3, C3 = pickle.load(open(GT + 'sysQ.pkl', 'rb'))
F, AA, C2 = pickle.load(open(GT + 'ct2/ex.pkl', 'rb')); F = list(F)
ONEL = pickle.load(open(GT + 'one.pkl', 'rb'))
OT = {'S0': {(0,1): [-2,1], (1,1): [4], (1,0): [2,-1]}, 'S1': {(1,1): [4], (0,2): [-4,2], (1,2): [8]},
 'V0t': {(0,1): [-16,8], (1,1): [16], (-1,2): [8,-4], (0,2): [-32,8], (1,2): [32], (1,0): [8,-4]},
 'V1t': {(1,1): [32,-8], (0,2): [-64,24], (1,2): [96], (-1,3): [32,-16], (0,3): [-128,32], (1,3): [128]},
 'V0p': {(0,1): [0,-32,32,-8], (1,1): [32,-48,16], (-1,2): [0,16,-16,4], (0,2): [-96,112,-32], (1,0): [0,16,-16,4]},
 'V1p': {(1,1): [0,48,-40,8], (0,2): [0,-112,104,-24], (-1,3): [0,64,-64,16], (0,3): [-384,448,-128]},
 'V2p': {(1,1): [0,32,-32,8], (0,2): [0,-64,64,-16], (1,2): [64,32,-64,16], (-1,3): [0,32,-32,8], (0,3): [-192,-96,224,-64],
         (1,3): [-128,192,-64], (-1,4): [0,192,-192,48], (0,4): [-1152,1344,-384]}}
NO = 14
# ---- Laurent series in e; coefficients: rows {symbol pair: RF}, symbol pair (c, m), c in 1,w,s ; m in F-names
def S3s(f, k=0):
    """e^k f S3 as a list of (order, row)"""
    return [(k, {('w', '1'): f * fmpq(-1, 2)}), (k + 1, {('s', '1'): f})]
class E:
    __slots__ = ('v', 'c')
    def __init__(s, v, c): s.v, s.c = v, c
    def __mul__(s, o):
        n = min(len(s.c), len(o.c)); out = []
        for k in range(n):
            t = {}
            for i in range(k + 1):
                for x, a in s.c[i].items():
                    for y, b in o.c[k - i].items():
                        assert x[0] == '1' or y[0] == '1'; assert x[1] == '1' or y[1] == '1'
                        z = (x[0] if y[0] == '1' else y[0], x[1] if y[1] == '1' else y[1]); t = radd(t, {z: a * b})
            out.append(t)
        return E(s.v + o.v, out).trim()
    def __add__(s, o):
        v = min(s.v, o.v); e = min(s.v + len(s.c), o.v + len(o.c)); g = lambda a, k: a.c[k - a.v] if a.v <= k < a.v + len(a.c) else {}
        return E(v, [radd(g(s, k), g(o, k)) for k in range(v, e)]).trim()
    def trim(s):
        v, c = s.v, s.c
        while len(c) > 1 and not c[0]: v += 1; c = c[1:]
        return E(v, c)
    def scale(s, f): return E(s.v, [{k: x * f for k, x in r.items()} for r in s.c])
ID = ('1', '1')
def ratser(num, den, v=0, sym=ID, n=NO):
    """e^v num(e)/den(e), polynomials in e with rational coefficients, den(0) != 0"""
    num = list(num) + [fmpq(0)] * n; den = [fmpq(x) for x in den] + [fmpq(0)] * n; o = []
    for k in range(n): o.append((num[k] - sum((den[j] * o[k - j] for j in range(1, k + 1)), fmpq(0))) / den[0])
    return E(v, [{sym: q(x)} if x else {} for x in o])
P_ = lambda *c: fmpq_poly([fmpq(x) for x in c])
def ratE(num, den, sym=ID):
    v = 0; e = P_(0, 1)
    while num[0] == 0: num = divmod(num, e)[0]; v += 1
    while den[0] == 0: den = divmod(den, e)[0]; v -= 1
    return ratser(list(num.coeffs()), list(den.coeffs()), v, sym)
def ind(c): # polynomial in d as polynomial in e
    p = P_(0)
    for x in reversed(c): p = p * P_(4, 1) + fmpq(x.numerator, x.denominator) if not isinstance(x, int) else p * P_(4, 1) + x
    return p
half = fmpq(1, 2)
def gam(a, ca, b, cb): # Gamma(a+ca e)/Gamma(b+cb e) for ca = cb
    assert ca == cb; n, d = P_(1), P_(1)
    while a > b: a -= 1; n = n * P_(a, ca)
    while a < b: d = d * P_(a, ca); a += 1
    return n, d
def fac(n): return 1 if n < 2 else n * fac(n - 1)
def one0(a, b): # massless photon, on shell
    if a > 0 and b > 0:
        n, d = gam(a + b - 2, -half, 1, -half); n2, d2 = gam(4 - 2 * a - b, fmpq(1), 4 - a - b, fmpq(1)); return ratE(n * n2 * (-1) ** (a + b), d * d2 * fac(b - 1))
    if a == 0: n, d = gam(b - 2, -half, 1, -half); return ratE(n * (-1) ** b, d * fac(b - 1))
    if b <= 0: return None
    if a == -1: return add(one0(0, b - 1), one0(0, b), 2)
def add(x, y, f=1):
    if y is None: return x
    y = y.scale(q(f)) if f != 1 else y; return y if x is None else x + y
def one_t0(name):
    t = None
    for (a, b), c in OT[name].items():
        x = one0(a, b)
        if x is not None: t = add(t, ratE(ind(c), P_(1)) * x)
    return t
R = lambda d, sym: E(min(d), [{sym: from_pair(d[k])} if k in d else {} for k in range(min(d), max(d) + 1)])
Tm = lambda m: E(0, [{ID: RF(fmpq_poly([0] * m + [1]))}] + [{}] * NO)
# J(1,2) = -2 Bt, J(3,0) = -(1/4 + e Lg) 2/T, J(0,3) = -1/2  (tt = 1/4)
MS = {(1,2): E(0, [{('1','Bt'): q(-2)}] + [{}] * NO), (0,3): E(0, [{ID: q(fmpq(-1, 2))}] + [{}] * NO),
      (3,0): E(0, [{ID: RF(P_(fmpq(-1, 2)), (1,0,0,0,0))}, {('1','Lg'): RF(P_(-2), (1,0,0,0,0))}] + [{}] * NO)}
J = {}
for l, x in ONEL.items():
    t = None
    for m, d in x.items():
        # expansions known up to the order in the file
        s = R(d, ID); lead = 7 if l not in MS else NO
        s = E(s.v, s.c + [{}] * (NO if l in MS else (min(d) + 7 - (s.v + len(s.c)) if min(d) + 7 > s.v + len(s.c) else 0)))
        t = add(t, s * MS[m])
    J[l] = t
def one_t(name):
    t = None
    for (a, b), c in OT[name].items():
        for j in range(1 - a + 1):
            x = J.get((1 - j, b))
            if x is None: continue
            t = add(t, ratE(ind(c), P_(1)) * x * Tm(1 - a - j).scale(q(comb(1 - a, j))))
    return t
# two loops, massless: t1^2, S0, S3
t1 = (P_(4), P_(0, 2, 1))
t1sq = lambda: ratE(t1[0] ** 2, t1[1] ** 2)
R0n, R0d = P_(1, 2) * (-4), P_(0, 0, 1) * P_(1, 1) * P_(2, fmpq(3, 2)) * P_(1, fmpq(3, 2))
S0 = ratE(R0n, R0d) + ratE(R0n * P_(0, 0, 1), R0d, ('w', '1'))
c1 = P_(fmpq(1, 8), fmpq(13, 32), fmpq(27, 64), fmpq(9, 64)); c2 = P_(fmpq(-3, 16), fmpq(-17, 32), fmpq(-25, 64), fmpq(-11, 128))  # over e
S3 = ratE(c2 * t1[0] ** 2, c1 * t1[1] ** 2) + ratE(P_(0, 1), c1 * 2, ('w', '1')) + ratE(P_(0, 0, -1), c1, ('s', '1'))
def two0(name, tab):
    t = None
    for f in 'ab':
        M, den = tab[f + name]
        for l, c in M:
            x = {(0,0,1,0,1): t1sq, (0,0,1,1,0): t1sq, (1,1,0,1,0): lambda: S0.scale(q(-1)), (0,0,1,1,1): lambda: S3.scale(q(-1))}[tuple(l)]()
            t = add(t, ratE(ind(c), ind(den)) * x)
    return t
def two_t(name):
    t = None
    for fam in 'ab':
        for b in F:
            os_ = {o: C2[k, bb, o] for (k, bb, o) in C2 if k == fam + name and bb == b}
            if not os_: continue
            v = min(os_); v0 = min(o for (k, bb, o) in C2 if k == fam + name)
            sym = ('1', b) if b != 'tt' else ID
            if b == 'S3':
                r = [{} for _ in range(v0 + 5 - v)]
                for k, x in os_.items():
                    for o, a in S3s(from_pair(x), k):
                        if o < v0 + 5: r[o - v] = radd(r[o - v], a)
                t = add(t, E(v, r)); continue
            y = E(v, [{sym: from_pair(os_[k]) * (fmpq(1, 4) if b == 'tt' else 1)} if k in os_ else {} for k in range(v, v0 + 5)]); t = add(t, y)
    return t
def ct():
    tab = pickle.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'massless2.pkl'), 'rb'))
    e8, h = q(fmpq(1, 8)), q(half); P = {}
    for i, g in ((0, one_t0), (1, one_t)):
        P[i] = dict(f1=g('V0t').scale(e8), f1p=g('V1t').scale(e8), s=g('S0').scale(h), sp=g('S1').scale(h), V0=g('V0p'), V1=g('V1p'), V2=g('V2p'))
    P[0].update(f2=two0('V0t', tab).scale(e8), s2=two0('S0', tab).scale(h), W0=two0('V0p', tab), W1=two0('V1p', tab))
    P[1].update(f2=two_t('V0t').scale(e8), s2=two_t('S0').scale(h), W0=two_t('V0p'), W1=two_t('V1p'))
    for i in (0, 1): print('leading orders, massive' if i else 'leading orders, massless', {k: (x.v, x.v + len(x.c) - 1) for k, x in P[i].items()})
    terms = [(-1,'s','W1'), (-1,'f1','W0'), (-1,'f2','V0'), (-1,'s2','V1'), (1,'s','sp','V1'), (1,'s','s','V2'), (1,'f1','s','V1'), (1,'f1','f1','V0'), (1,'s','f1p','V0')]
    tot = None
    for t in terms:
        for i in range(len(t) - 1):
            x = None
            for j, n in enumerate(t[1:]): y = P[1 if j == i else 0][n]; x = y if x is None else x * y
            tot = add(tot, x, t[0])
    return tot
def target():
    c = ct(); print('counterterms: orders', c.v, 'to', c.v + len(c.c) - 1); assert c.v + len(c.c) > 0
    row = {}
    nm = lambda z: z[1] if z[0] == '1' else z[0] + '.' + z[1]
    for k, r in enumerate(c.c):
        if c.v + k <= 0:
            for z, x in r.items(): row[nm(z), -(c.v + k)] = x
    for (i, o), r in C3.items():
        r = from_pair(r)
        if i == 0: # b0 = -1/(2+e)
            for j in range(0, -o + 1): row = radd(row, {('1', -o - j): r * (fmpq(-1, 2) * fmpq(-1, 2) ** j)})
        else: row = radd(row, {('b%d' % i, -o): r})
    return row
def system():
    """D[j][master] = {master: RF}"""
    D = [{} for _ in range(7)]
    for j in range(3):
        for (a, b), r in A3[j].items():
            if a == 0: raise Exception('b0')
            if b == 0:
                for i in range(j, 7): # b0 expanded
                    D[i].setdefault('b%d' % a, {}); D[i]['b%d' % a] = radd(D[i]['b%d' % a], {'1': from_pair(r) * (fmpq(-1, 2) ** (i - j) * fmpq(-1, 2))})
            else: D[j].setdefault('b%d' % a, {}); D[j]['b%d' % a] = radd(D[j]['b%d' % a], {'b%d' % b: from_pair(r)})
    for j, a in AA.items():
        for (x, y), r in a.items():
            if x in (0, 8): assert not r; continue
            r = from_pair(r) * (fmpq(1, 4) if y == 0 else 1)
            if y == 8:
                for o, a in S3s(r, j):
                    if o < 7:
                        for z, c in a.items(): D[o].setdefault(F[x], {}); D[o][F[x]] = radd(D[o][F[x]], {z[0] + '.1': c})
                continue
            D[j].setdefault(F[x], {}); D[j][F[x]] = radd(D[j][F[x]], {'1' if y == 0 else F[y]: r})
    for c in 'ws':
        for m in ('Lg', 'Bt'):
            for j in range(7):
                if m in D[j]: D[j][c + '.' + m] = {c + '.' + y: r for y, r in D[j][m].items()}
    return D
def nabla(row, D):
    """derivative of a row: c' + c D"""
    o = {}
    for (m, k), x in row.items():
        o = radd(o, {(m, k): x.diff()})
        for j in range(min(k, 6) + 1):
            for b, r in D[j].get(m, {}).items(): o = radd(o, {(b, k - j): x * r})
    return o
if __name__ == '__main__':
    g = target(); D = system()
    import collections
    print('G:', len(g), 'terms; levels', collections.Counter(k for _, k in g)); print('by master', {m: max(k for a, k in g if a == m) for m, _ in g})
    pickle.dump(({k: (list(map(str, x.n.coeffs())), x.d) for k, x in g.items()}, [{a: {b: (list(map(str, x.n.coeffs())), x.d) for b, x in r.items()} for a, r in d.items()} for d in D]), open('exact.pkl', 'wb'))
