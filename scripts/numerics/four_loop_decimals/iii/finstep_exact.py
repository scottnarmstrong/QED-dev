"""Exact coefficients from the values at many T modulo several primes.

usage: finstep_exact.py nu A ...     the multipliers for the masters A (0, ..., 90) or V (the vertex):
                                     writes QED_WORK/finstep/nu/A.pkl
       finstep_exact.py rows         the masters, their derivatives, the classes of labels, the pairs
                                     and the counterterms: writes QED_WORK/finstep/rows.pkl

A coefficient is N(T) / (c F(T)) with an integer polynomial N, an integer c and a product F of the
factors FAC. The denominator is found from the values modulo the first prime (rational
reconstruction), the integers from the values modulo two or more primes. A result is accepted only
if the product of the primes is larger than needed by a factor of about 2^40. This is not a proof:
the proof is the check of the generated files by Lean.
"""
import math, pickle, sys
from flint import nmod_poly
from finstep_data import FOLDER, MULTIPLICITY
from finstep_series import PRIMES, Row, load

FAC = [[0, 1], [-1, 1], [-2, 1], [-4, 1], [-16, 1], [-6, 1], [-10, 3], [-4, 3], [2, 1], [4, 1], [1, 2],
       [6, -1, 1], [-4, 5], [8, -4, 1]]                         # coefficients of 1, T, T^2
# the factors of the Lean files, as polynomials in t = d - 4 (outer list) and T
LEAN = [[[0], [1]], [[0, 1]], [[-1, 1]], [[-2, 1]], [[-4, 1]], [[-16, 1]], [[1], [2]], [[-6, 1]], [[-10, 3]], [[-4, 3]],
        [[2, 1]], [[4, 1]], [[1, 2]], [[6, -1, 1]], [[-4, 5]], [[8, -4, 1]],
        # only for the counterterms: d - 2, d - 3, d - 5, 3 d - 8, 3 d - 10, d T - 2 d - 4 T + 6
        [[2], [1]], [[1], [1]], [[-1], [1]], [[4], [3]], [[2], [3]], [[-2], [-2, 1]]]
PLACE = [LEAN.index([f]) for f in FAC]


class Points:
    """The values of one kind (n, c or v) modulo one prime."""

    def __init__(s, prime, kind, keep):
        s.P = PRIMES[prime]
        files = sorted((FOLDER / str(prime)).glob(f'{kind}*.pkl'), key=lambda f: int(f.stem[1:]))
        s.values = [(T, keep(x)) for T, x in (pickle.loads(f.read_bytes()) for f in files)]
        if not s.values:
            raise ValueError('no values', prime, kind)
        s.X = [T % s.P for T, _ in s.values]
        s.tree = s.products(0, len(s.X))
        s.all = s.tree[0]
        s.weight = [pow(int(s.all.derivative()(x)), -1, s.P) for x in s.X]
        s.factors = [nmod_poly(f, s.P) for f in FAC]
        s.factor_values = [[int(f(x)) for x in s.X] for f in s.factors]

    def products(s, a, b):
        if b - a == 1:
            return (nmod_poly([-s.X[a], 1], s.P),)
        l, r = s.products(a, (a + b) // 2), s.products((a + b) // 2, b)
        return l[0] * r[0], l, r

    def interpolate(s, L):
        def go(a, b, t):
            if b - a == 1:
                return nmod_poly([L[a] * s.weight[a]], s.P)
            m = (a + b) // 2
            return go(a, m, t[1]) * t[2][0] + go(m, b, t[2]) * t[1][0]
        return go(0, len(L), s.tree)

    def shape(s, L):
        """the exponents of FAC in the denominator, and the degree of the numerator"""
        r0, r1, t0, t1 = s.all, s.interpolate(L), nmod_poly([0], s.P), nmod_poly([1], s.P)
        best = None
        while True:
            c = max(r1.degree(), 0) + t1.degree()
            if best is None or c < best[0]:
                best = c, r1, t1
            if r1.is_zero():
                break
            q = r0 // r1
            r0, r1, t0, t1 = r1, r0 - q * r1, t1, t0 - q * t1
        c, r, t = best
        assert c <= len(L) - 6, 'more points are needed'
        e = []
        for f in s.factors:
            e.append(0)
            while t.degree() >= f.degree() and (t % f).is_zero():
                t = t // f
                e[-1] += 1
        assert t.degree() == 0, 'a new factor in a denominator'
        return e, r.degree()

    def numerator(s, L, e):
        o = []
        for i, x in enumerate(L):
            for k, v in zip(e, s.factor_values):
                x = x * pow(v[i], k, s.P) % s.P if k and x else x
            o.append(x)
        return [int(c) for c in s.interpolate(o).coeffs()]


def rational(r, m, B):
    """numerator and denominator below B, or None"""
    a0, a1, b0, b1 = m, r % m, 0, 1
    while a1 > B:
        q = a0 // a1
        a0, a1, b0, b1 = a1, a0 - q * a1, b1, b0 - q * b1
    return None if b1 == 0 or abs(b1) > B else (a1, b1) if b1 > 0 else (-a1, -b1)


class Exact:
    """the values of one kind, read for a prime when it is needed; `keep` selects the used part"""

    def __init__(s, kind, keep=lambda x: x):
        s.kind, s.keep, s.points = kind, keep, []

    def __getitem__(s, i):
        while len(s.points) <= i:
            s.points.append(Points(len(s.points), s.kind, s.keep))
        return s.points[i]

    def coefficients(s, get, orders):
        """{(m, j): (numerator, integer, exponents)} for the coefficient of e^j of the column m, j < orders(m, v);
        get(values) is the combination {m: (v, coefficients)}"""
        at = lambda x, j: x[1][j - x[0]] if x and 0 <= j - x[0] < len(x[1]) else 0
        o = {}
        for m, j in sorted({(m, j) for _, x in s[0].values[:3] for m, (v, _) in get(x).items() for j in orders(m, v)}):
            L = [[at(get(x).get(m), j) for _, x in s[0].values]]
            if not any(L[0]):
                continue
            e, degree = s[0].shape(L[0])
            M, c = 1, [0] * (degree + 1)
            for i in range(len(PRIMES)):
                p = s[i]
                n = p.numerator([at(get(x).get(m), j) for _, x in p.values], e)
                assert len(n) <= degree + 1
                inv = pow(M, -1, p.P)
                c = [x + M * ((y - x) * inv % p.P) for x, y in zip(c, n + [0] * (degree + 1 - len(n)))]
                M *= p.P
                den = 1
                for x in c:                     # the common denominator, step by step
                    y = rational(x * den % M, M, math.isqrt(M // 2))
                    if y is None:
                        break
                    den *= y[1]
                else:
                    z = [x * den % M for x in c]
                    z = [x - M if x > M // 2 else x for x in z]
                    if max(*map(abs, z), den).bit_length() * 2 + 40 <= M.bit_length():
                        o[m, j] = z, den, e
                        break
            else:
                raise ValueError('more primes are needed', m, j)
        return o


# ---------------------------------------------------------------- polynomials in t and T with a common denominator

def padd(a, b, s=1):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + s * (b[i] if i < len(b) else 0) for i in range(n)]


def pmul(a, b):
    o = [0] * (len(a) + len(b) - 1) if a and b else []
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            o[i + j] += x * y
    return o


def common(r):
    """{(m, j): (N, c, exponents)} -> {m: {j: N}}, c, exponents"""
    c, e, o = 1, [0] * len(FAC), {}
    for _, x, f in r.values():
        c, e = math.lcm(c, x), [max(a, b) for a, b in zip(e, f)]
    for (m, j), (n, x, f) in r.items():
        p = [v * (c // x) for v in n]
        for q, a, b in zip(FAC, e, f):
            for _ in range(a - b):
                p = pmul(p, q)
        o.setdefault(m, {})[j] = p
    return o, c, e


def exponents(t, e, half=0):
    """the powers of the factors LEAN: t, those of T, and 1 + 2 t"""
    v = [0] * len(LEAN)
    v[0], v[6] = t, half
    for i, x in zip(PLACE, e):
        v[i] = x
    while v and v[-1] == 0:
        v.pop()
    return v


def outer(p, s):
    """{j: polynomial in T} times t^s"""
    n = max((len(x) for x in p.values()), default=0)
    return [(p.get(j - s, []) + [0] * n)[:n] for j in range(max(p) + s + 1)] if p else []


def main():
    d = load()
    at = {m: i for i, m in enumerate(d['columns'])}
    plan = pickle.loads((FOLDER / 'plan.pkl').read_bytes())
    if sys.argv[1] == 'nu':
        (FOLDER / 'nu').mkdir(exist_ok=True)
        todo = [a if a == 'V' else int(a) for a in sys.argv[2:]]
        X = Exact('n', lambda x: {a: x[a] for a in todo})
        for a in todo:
            k = 1 if a == 'V' else d['depth'][a] + 1
            r = X.coefficients(lambda x: x[a], lambda b, v: range(k, k + plan['top'][b]))
            o = [None] * 91
            for b in {b for b, _ in r}:
                n, c, e = common({x: y for x, y in r.items() if x[0] == b})
                o[b] = c, exponents(0, e), outer(n[b], 0)
            while o and o[-1] is None:
                o.pop()
            (FOLDER / 'nu' / f'{a}.pkl').write_bytes(pickle.dumps(o))
        return

    def row(X, get, k):
        """a reduction below e^(k + order of the pole of the column)"""
        o, c, e = common(X.coefficients(get, lambda m, v: range(v, k + d['pole'][m])))
        s = max(0, -min((j for p in o.values() for j in p), default=0))
        return Row(c, exponents(s, e), {at[m]: outer(p, s) for m, p in o.items()})

    def special(terms):
        """a special master: the denominators are c t^p or c t^p (1 + 2 t)"""
        con, top, half, parts = 1, 0, 0, []
        for n, q, (_, m) in terms:
            p = min(b for _, b, _ in q)
            c = next(c for _, b, c in q if b == p)
            f = int(len(q) > 1)
            assert sorted(q) == [(0, p, c), (0, p + 1, 2 * c)][:f + 1]
            con, top, half = math.lcm(con, c), max(top, p), max(half, f)
            parts.append((n, p, c, f, m))
        num = {}
        for n, p, c, f, m in parts:
            t = {}
            for a, b, x in n:
                t[b + top - p] = padd(t.get(b + top - p, []), [0] * a + [x * (con // c)])
            if half and not f:
                u = {}
                for b, l in t.items():
                    u[b], u[b + 1] = padd(u.get(b, []), l), padd(u.get(b + 1, []), l, 2)
                t = u
            num[at[m]] = outer(t, 0)
        return Row(con, exponents(top, [0] * len(FAC), half), num)

    X, red = Exact('c'), []
    for b, r in enumerate(d['masters']):
        n, _, (kind, m) = r[0]
        if d['table'][b] is None:
            red.append(special(r))
        elif kind == 'class':
            red.append(Row(1, [], {at[m]: [[n[0][2]]]}))
        else:
            red.append(row(X, lambda x: x[0][b], plan['need'][b]))
    slopes = [row(X, lambda x: x[1][a], d['depth'][a] + 1) for a in range(91)]
    X = Exact('v')
    orders = {m: k if m in d['links'] else 4 for m, k in plan['classes'].items()}
    classes = {m: row(X, lambda x: x[0][m], k) for m, k in orders.items()}
    # the Lean files contain the pairs without their multiplicities, and the counterterms
    pairs = {t: row(X, lambda x: x[1][t], 1) for t in [*d['pairs'], 'ct']}
    pairs = {t: r._replace(con=r.con * (64 if t == 'ct' else MULTIPLICITY[t])) for t, r in pairs.items()}
    (FOLDER / 'rows.pkl').write_bytes(pickle.dumps((red, slopes, orders, classes, pairs)))
    print('rows', len(red) + len(slopes) + len(classes) + len(pairs))


if __name__ == '__main__':
    main()
