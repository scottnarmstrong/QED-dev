"""CT_X(d) = 8(d-1)(d-2) CT at one rational d: coefficients of J15 = T*S_mmm, J16 = T*S_m00, J18 = T^3.
usage: ct_at_d.py p/q"""
import sys, time
from flint import fmpq, fmpq_poly
from ibp import Family
d = fmpq(sys.argv[1]) if '/' not in sys.argv[1] else fmpq(*map(int, sys.argv[1].split('/')))
raw = eval(open('proj_all.out').read())
f1 = Family(1, [[1, 0], [-1, 1]], [0, 1], d)
f2 = Family(2, [[1, 0, 0], [0, 1, 0], [-1, 0, 1], [0, -1, 1], [-1, -1, 1]], [0, 0, 1, 1, 1], d)
def ev(cs):
    return fmpq_poly([fmpq(c) for c in cs])(d)
one = {}; two = {}
for name, dct in raw.items():
    vals = {k: ev(v) for k, v in dct.items()}
    if name in ('S2', 'S2d', 'X2', 'X2p'):
        two[name] = vals
    else:
        one[name] = {(k[0], k[2]): v for k, v in vals.items()}
        assert all(k[1] == 0 and k[3] == 0 and k[4] == 0 for k in dct)
t0 = time.time()
tg1 = set(k for v in one.values() for k in v)
r1, _, _ = f1.reduce(tg1, 2, 2)
tg2 = set(k for v in two.values() for k in v)
r2, ns, nr = f2.reduce(tg2, 2, 2)
def red(vals, r):
    out = {}
    for k, c in vals.items():
        if k not in r:
            continue      # zero sector
        for m, cm in r[k].items():
            out[m] = out.get(m, 0) + c * cm
    return {m: v for m, v in out.items() if v != 0}
O = {n: red(v, r1) for n, v in one.items()}
W = {n: red(v, r2) for n, v in two.items()}
# sectors {A3,A5} and {A4,A5} factorize into two tadpoles (shift k2 -> P-k1-k2, resp. k1): equal to T^2 = I(0,0,1,1,0)
for n, v in W.items():
    for m in ((0, 0, 1, 0, 1), (0, 0, 0, 1, 1)):
        if m in v:
            v[(0, 0, 1, 1, 0)] = v.get((0, 0, 1, 1, 0), 0) + v.pop(m)
masters1 = set(m for v in O.values() for m in v); masters2 = set(m for v in W.values() for m in v)
assert masters1 <= {(0, 1)}, masters1
T = lambda q: q.get((0, 1), fmpq(0))
# one-loop numbers in units of T
X1, X1p, X1pp = T(O['X1']), T(O['X1p']), T(O['X1pp'])
S1, S1d, S1m, S1dm = T(O['S1']), T(O['S1d']), T(O['S1m']), T(O['S1dm'])
# two-loop: dict master -> coeff; masters expected (0,0,1,1,0)=T^2, (1,1,0,0,1)=Sm00, (0,0,1,1,1)=Smmm
d1 = S1                 # delta1 / T
z1 = S1d                # z1 / T
# CT_X = -d1 X2' - d2 X1' + d1^2/2 X1'' + z1 X2 - z1 d1 X1' + z2 X1
# d2 = S2 - d1*S1m ; z2 = S2d - d1*S1dm + z1^2   (two-loop dicts)
def lin(*pairs):
    out = {}
    for c, dct in pairs:
        for m, v in dct.items():
            out[m] = out.get(m, 0) + c * v
    return out
TT = (0, 0, 1, 1, 0)
d2 = lin((1, W['S2']), (-d1 * S1m, {TT: fmpq(1)}))
z2 = lin((1, W['S2d']), (-d1 * S1dm + z1 * z1, {TT: fmpq(1)}))
# CT_X as T * (two-loop dict): every term has exactly one factor T (one-loop) times a two-loop object, or T^3
CT = lin((-d1, W['X2p']), (-X1p, d2), (d1 * d1 * X1pp / 2, {TT: fmpq(1)}), (z1, W['X2']), (-z1 * d1 * X1p, {TT: fmpq(1)}), (X1, z2))
J = {'J15': CT.get((0, 0, 1, 1, 1), 0), 'J16': CT.get((1, 1, 0, 0, 1), 0), 'J18': CT.get(TT, 0)}
extra = {m: v for m, v in CT.items() if m not in ((0, 0, 1, 1, 1), (1, 1, 0, 0, 1), TT) and v != 0}
print('d', d, 'masters2', sorted(masters2), 'seeds', ns, 'rules', nr, 'time', round(time.time() - t0, 1))
print('one-loop/T: X1', X1, 'X1p', X1p, 'X1pp', X1pp, 'S1', S1, 'S1d', S1d, 'S1m', S1m, 'S1dm', S1dm)
print('expected S1 = (d-1)(d-2)/(2(d-3)) =', (d - 1) * (d - 2) / (2 * (d - 3)), '; X1/(8(d-1)(d-2)) vs (4-d)(5-d)(d-2)/(2(d-3)):', X1 / (8 * (d - 1) * (d - 2)), (4 - d) * (5 - d) * (d - 2) / (2 * (d - 3)))
for n in ('S2', 'S2d', 'X2', 'X2p'):
    print(n, W[n])
print('CT_X', J, 'extra', extra)
