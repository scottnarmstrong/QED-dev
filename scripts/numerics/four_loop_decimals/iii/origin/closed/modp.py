# rows of the derivatives of G and of its pole parts modulo a prime, as polynomials in T (times powers of a common denominator)
import pickle, sys
from flint import nmod_poly, nmod, nmod_mat, fmpq
P = 2305843009213693951
def load(fn='exact.pkl'): return pickle.load(open(fn, 'rb'))
PT = (0, 1, 2, 4, 16)
def conv(x, p):
    n, d = x; c = []
    for s in n: a, b = (s.split('/') + ['1'])[:2]; c.append(int(a) * pow(int(b), -1, p) % p)
    return nmod_poly(c, p), d
def common(xs): return tuple(max((x[1][i] for x in xs), default=0) for i in range(5))
def lift(x, d, p):
    n, e = x
    for i, z in enumerate(PT):
        for _ in range(d[i] - e[i]): n = n * nmod_poly([-z % p, 1], p)
    return n
class Mod:
    def __init__(s, p=P, data=None):
        g, D = data or load(); s.p = p; D = D[:4]
        s.keys = set(g); st = list(g)
        # all functions in reach
        while st:
            m, k = st.pop()
            for n in [(m, k - 1)] + [(b, k - j) for j in range(min(k, 3) + 1) for b in D[j].get(m, {})]:
                if n[1] >= 0 and n not in s.keys: s.keys.add(n); st.append(n)
        Dc = [{a: {b: conv(x, p) for b, x in r.items()} for a, r in d.items()} for d in D]
        s.dD = common([x for d in Dc for r in d.values() for x in r.values()]); s.dg = common(g.values())
        s.D = [{a: {b: lift(x, s.dD, p) for b, x in r.items()} for a, r in d.items()} for d in Dc]
        s.g = {k: lift(conv(x, p), s.dg, p) for k, x in g.items()}
        one = (nmod_poly([1], p), (0,) * 5); s.E = lift(one, s.dD, p)
        s.rad = tuple(1 if x else 0 for x in map(max, s.dD, s.dg)); assert all(a >= b for a, b in zip(s.dD, s.rad))
        # E * n_i/(T-z_i)
        s.dl = [divmod(s.E, nmod_poly([-z % p, 1], p))[0] if s.dD[i] else None for i, z in enumerate(PT)]
    def shift(s, r, j): return {(m, k - j): x for (m, k), x in r.items() if k >= j}
    def rows(s, r, n):
        """r, then E^i * nabla^i r ; r stands for r/prod (T-z)^dg"""
        out = [r]; e = list(s.dg)
        for i in range(n - 1):
            r = out[-1]; o = {}
            f = nmod_poly([0], s.p)
            for t in range(5):
                if e[t]: f = f - s.dl[t] * e[t]
            for (m, k), x in r.items():
                y = s.E * x.derivative() + f * x; o[m, k] = o[m, k] + y if (m, k) in o else y
                for j in range(min(k, 3) + 1):
                    for b, d in s.D[j].get(m, {}).items(): q = (b, k - j); y = x * d; o[q] = o[q] + y if q in o else y
            out.append({k: x for k, x in o.items() if x}); e = [a + b for a, b in zip(e, s.dD)]
        return out
def ev(rows, order, T, p):
    ix = {x: i for i, x in enumerate(order)}; L = []
    for r in rows:
        v = [0] * len(order)
        for k, x in r.items(): v[ix[k]] = int(x(nmod(T, p)))
        L.append(v)
    return L
if __name__ == '__main__':
    import time; t = time.time(); n = int(sys.argv[1]); M = Mod(); O = sorted(M.keys); print('functions in reach', len(O), 'denominators', M.dD, M.dg)
    G = M.rows(M.g, n); Q = [M.rows(M.shift(M.g, j), n) for j in (1, 2, 3)]; print('rows', time.time() - t)
    rk = lambda L: nmod_mat(len(L), len(O), [x for r in L for x in r], M.p).rref()[1]
    for T in (3331, 123456789):
        g = ev(G, O, T, M.p); q = [ev(x, O, T, M.p) for x in Q]
        print('T', T, 'G alone', [(m, rk(g[:m])) for m in (n - 10, n)], 'poles singly', [rk(x) for x in q], 'poles together', rk(sum(q, [])), 'all', rk(g + sum(q, [])), time.time() - t, flush=True)
