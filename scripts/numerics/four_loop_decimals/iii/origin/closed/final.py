# The final choice of the masters: five exchanges, one after the other. In each one the master x is replaced by g = -f', where f is a master
# in whose derivative x occurs. In the sign (-1)^(sum of the powers) of the tables, which all b_i have, f' is the label of f with the power of
# the massive photon raised from 1 to 2, and g is minus this label.  Exact over Q. F, A, B1, B2 are the same as in system.pkl; only C and D change.
# usage: TAG= python final.py            writes system_final.pkl and reduced_final.pkl; then TAG=_final python verify.py
from verify import *
STEPS = [('b83', 'b85', 'g83', 'c1 121111110 for 111112110'), ('b44', 'b45', 'g44', 'a1 121110110 for 111110210'), ('b75', 'b81', 'g75', 'c1 120111020 for 110111030'),
         ('b69', 'b72', 'g69', 'c0 211111110 for 111121110'), ('b59', 'b66', 'g59', 'c0 211101110 for 111201110')]
def unit_inv(y):
    n = y.n; d = [0] * 5
    for i, z in enumerate(PT):
        while n.degree() > 0 and n(fmpq(z)) == 0: n = divmod(n, LIN[i])[0]; d[i] += 1
    assert n.degree() == 0, y; q_ = fmpq_poly([1 / n[0]])
    for i in range(5): q_ = q_ * LIN[i] ** y.d[i]
    return RF(q_, d)
def exchange(D, P, C, EL, f, x, g):
    p = P[f]; row = D[f]; al = row[x]
    def mul(a, b):
        o = {}
        for i, u in a.items():
            for j, v in b.items():
                if i + j < p: o[i + j] = o.get(i + j, ZERO) + u * v
        return {k: v for k, v in o.items() if v}
    i0 = unit_inv(al[0]); inv = {0: i0}
    for k in range(1, p): inv[k] = -(sum((al.get(j, ZERO) * inv[k - j] for j in range(1, k + 1)), ZERO) * i0)
    neg = {k: -v for k, v in inv.items() if v}
    X = {b: mul(y, neg) for b, y in row.items() if b != x}; X[g] = neg          # x = sum X_b b + O(e^p)
    X = {b: y for b, y in X.items() if y}
    def sub(r):
        o = {b: dict(y) for b, y in r.items() if b != x}
        for i, u in r.get(x, {}).items():
            for b, y in X.items():
                t = o.setdefault(b, {})
                for j, v in y.items():
                    if i + j < p: t[i + j] = t.get(i + j, ZERO) + u * v
        return {b: z for b, z in ((b, {j: v for j, v in y.items() if v}) for b, y in o.items()) if z}
    gp = {}; q = min([p] + [P[b] for b in row if b != '1'])
    for b, y in row.items():
        for j, u in y.items():
            t = gp.setdefault(b, {}); t[j] = t.get(j, ZERO) - u.diff()
            for c, z in D[b].items() if b in D else ():
                t = gp.setdefault(c, {})
                for i, v in z.items():
                    if i + j < q: t[i + j] = t.get(i + j, ZERO) - u * v
    D2 = {b: sub(r) for b, r in D.items() if b != x}; D2[g] = sub(gp); D2[f] = {g: {0: -ONE}}
    P2 = {b: (min(v, p) if x in D[b] else v) for b, v in P.items() if b != x}; P2[g] = q; P2[f] = 99
    C2 = []
    for r in C:
        o = {k: v for k, v in r.items() if k[0] != x}
        for (m, k), u in r.items():
            if m == x:
                assert k < p
                for b, y in X.items(): o = radd(o, {(b, k - j): v for j, v in y.items() if k >= j}, u)
        C2.append(o)
    E2 = {m: (min(w, p) if x in r else w, sub(r) if x in r else r) for m, (w, r) in EL.items()}; E2[x] = (p, X)
    return D2, P2, C2, E2
if __name__ == '__main__':
    import json, hashlib
    assert TAG == ''
    dp = lambda R: {m: max(k for r in R for a, k in r if a == m) for m in {a for r in R for a, _ in r}}
    E0 = {m: (w, {b: {j: rf(y) if isinstance(y, tuple) else y for j, y in z.items()} for b, z in r.items()}) for m, (w, r) in EL.items()}
    st = (D, PREC, C, E0)
    print('start: entries of C', sum(map(len, C)), 'of D', sum(len(y) for r in D.values() for y in r.values()), 'poles at 0,1,2,4,16: C', pol(v for r in C for v in r.values()))
    for f, x, g, t in STEPS:
        a = dp(st[2]); st = exchange(*st, f, x, g); b = dp(st[2])
        print(g, '=', t, '| coefficient inverted; depth', x, a[x], '->', g, b.get(g), '; changed', {m: (a.get(m), b.get(m)) for m in set(a) | set(b) if m not in (x, g) and a.get(m) != b.get(m)}, '| C', sum(map(len, st[2])), pol(v for r in st[2] for v in r.values()), 'D of', g, pol(v for y in st[0][g].values() for v in y.values()))
    D2, P2, C2, E2 = st; sv = lambda v: (list(map(str, v.n.coeffs())), v.d)
    S2 = dict(S); S2['C'] = {(i, m, k): sv(v) for i, r in enumerate(C2) for (m, k), v in r.items()}
    pickle.dump(S2, open(HERE + 'system_final.pkl', 'wb'))
    pickle.dump(({k: sv(v) for k, v in C2[0].items()}, {b: {c: {j: sv(v) for j, v in y.items()} for c, y in r.items()} for b, r in D2.items()}, P2, {m: (w, {b: {j: sv(v) for j, v in y.items()} for b, y in r.items()}) for m, (w, r) in E2.items()}), open(HERE + 'reduced_final.pkl', 'wb'))
