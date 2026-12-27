# Independent masters: the nine exact relations of the products are solved for b5,b6,b8,b9,b10,b22,b26,S312,S213.
# Series in e have a precision p: the coefficients of e^j are known for j < p. Writes reduced.pkl.
import pickle, sys
from exact import *
from prodrows import rel
INFP = 99
D = system()
b9_3 = {}
for ((_, b), o3), r in pickle.load(open('order3_b9.pkl', 'rb')).items():
    r = from_pair(r)
    if b == 0: b9_3 = radd(b9_3, {'1': r * fmpq(-1, 2)})
    else: b9_3 = radd(b9_3, {'b%d' % b: r})
b9_3 = radd(b9_3, {'1': D[3]['b9'].get('1', ZERO)}) if D[3].get('b9') else b9_3
D[3]['b9'] = b9_3
def pr(m): return 4 if m == 'b9' else 3 if m[0] == 'b' else 6
class S:  # series: {master: {order: RF}}, precision p
    def __init__(s, c, p): s.c = {m: x for m, x in ((m, {j: y for j, y in x.items() if y and j < p}) for m, x in c.items()) if x}; s.p = p
    def add(s, o, f=None):
        """s + f*o, f a series {order: RF}"""
        f = f or {0: ONE}; c = {m: dict(x) for m, x in s.c.items()}; p = min(s.p, o.p + min(f))
        for m, x in o.c.items():
            t = c.setdefault(m, {})
            for j, y in x.items():
                for i, z in f.items():
                    if i + j < p: t[i + j] = t.get(i + j, ZERO) + y * z
        return S(c, p)
def nab(s, prec=pr, D=D):
    c = {}; p = s.p
    for m, x in s.c.items():
        t = c.setdefault(m, {})
        for j, y in x.items():
            t[j] = t.get(j, ZERO) + y.diff(); 
            if m != '1': p = min(p, j + prec(m))
            for i in range(len(D)):
                if i + j < s.p:
                    for b, z in D[i].get(m, {}).items(): u = c.setdefault(b, {}); u[i + j] = u.get(i + j, ZERO) + y * z
    return S(c, p)
EL = {}
def red(s):
    while True:
        k = next((m for m in s.c if m in EL), None)
        if k is None: return s
        f = s.c[k]; s = S({m: x for m, x in s.c.items() if m != k}, s.p).add(EL[k], f)
def rinv(x):
    n = x.n; d = [0] * 5
    for i, z in enumerate(PT):
        while n.degree() > 0 and n(fmpq(z)) == 0: n = divmod(n, LIN[i])[0]; d[i] += 1
    assert n.degree() == 0, str(x)
    p = fmpq_poly([1 / n[0]])
    for i in range(5): p = p * LIN[i] ** x.d[i]
    return RF(p, d)
def solve(s, m):
    f = s.c[m]; i0 = rinv(f[0]); inv = {0: i0}
    for k in range(1, s.p):
        t = ZERO
        for j in range(1, k + 1):
            if j in f and k - j in inv: t = t + f[j] * inv[k - j]
        if t: inv[k] = -(t * i0)
    rest = S({b: x for b, x in s.c.items() if b != m}, s.p)
    r = S({}, INFP).add(rest, {k: -x for k, x in inv.items()}); r.p = min(r.p, s.p); EL[m] = r
    for k in EL: EL[k] = red(EL[k])
def info(m): s = EL[m]; print(m, '=', {b: ('e^%d' % min(x), str(x[min(x)])) for b, x in s.c.items() if min(x) == 0}, '+ O(e),', len(s.c), 'terms, precision', s.p)
def product_relations():
    R = rel(); o = {}
    for i in (6, 8, 9, 10, 22, 26):
        c = {}
        for (m, k), x in R[i, 2].items():
            if m != 'b%d' % i: c.setdefault(m, {})[2 - k] = x
        o['b%d' % i] = c
    return o
if __name__ == '__main__':
    # products: exact in e; more orders than in prodrows
    import prodrows
    PROD = prodrows.exact_products()
    for m, c in PROD.items(): EL[m] = S(c, 10)
    for k in EL: EL[k] = red(EL[k])
    def relrow(m): return S({m: {0: q(-1)}}, INFP).add(S(PROD[m], 10))
    n = red(nab(relrow('b8'))); solve(n, 'b5'); info('b5')
    n = red(nab(relrow('b9'))); solve(n, 'S312'); info('S312')
    def erel(m): return S({m: {0: q(-1)}}, INFP).add(EL[m])
    n = red(nab(erel('S312'))); solve(n, 'S213'); info('S213')
    for m in list(PROD) + ['b5', 'S312', 'S213']:
        r = S({m: {0: q(-1)}}, INFP).add(S(PROD[m], 10) if m in PROD else EL[m]); n = red(nab(r)); print('derivative of the relation for', m, ': terms left', len(n.c), 'of order', sorted({min(x) for x in n.c.values()}), 'checked to order e^%d' % (n.p - 1))
    g = target(); G = S({}, INFP); mx = {}
    for (m, k), x in g.items():
        mx[m] = max(mx.get(m, 0), k); assert m not in EL or EL[m].p >= k + 1 or k == 3, (m, k, EL[m].p)
    # e^3 G as a series
    c = {}
    for (m, k), x in g.items(): c.setdefault(m, {})[3 - k] = x
    G = red(S(c, 4)); assert G.p == 4
    M = sorted({m for d in D for m in d} | {b for d in D for r in d.values() for b in r} | set(G.c)); M = [m for m in M if m not in EL]
    ND = {}; PREC = {}
    for m in M:
        s = red(nab(S({m: {0: ONE}}, INFP))); ND[m] = s.c; PREC[m] = s.p
    print('masters', len(M), 'levels in G', {m: 3 - min(x) for m, x in G.c.items() if min(x) < 3 and m[0] != 'b'}, 'b:', max(3 - min(x) for m, x in G.c.items() if m[0] == 'b'))
    dep = {m: 3 - min(x) for m, x in G.c.items()}
    print('precision problems', [(m, dep[m], PREC[m]) for m in G.c if PREC[m] < dep[m] + 1])
    pk = lambda x: (list(map(str, x.n.coeffs())), x.d)
    pickle.dump(({(m, 3 - j): pk(y) for m, x in G.c.items() for j, y in x.items()}, {m: {b: {j: pk(y) for j, y in x.items()} for b, x in r.items()} for m, r in ND.items()}, PREC,
        {m: (s.p, {b: {j: pk(y) for j, y in x.items()} for b, x in s.c.items()}) for m, s in EL.items()}), open('reduced.pkl', 'wb'))
