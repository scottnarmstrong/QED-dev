"""The finite step modulo a prime at one value of T: Laurent series in e = d - 4.

`System` reduces the masters, their derivatives and the vertex to the 87 columns, and solves
      left side - row of the closed system = sum over b of nu_b * (master b)
for the multipliers nu_b. The left side is the vertex or a derivative of a master. The equation has
to hold for the column m modulo e^(k + p), where p is the order of the pole of m, with nu_b = O(e^k);
then the difference of the two sides is O(e^k).
"""
import collections, pickle
from flint import nmod_poly
from finstep_data import FOLDER, pack

PRIMES = [2**61 - k for k in (1, 31, 45, 229, 259, 283)]
TERMS = 18                                          # series are known below e^TERMS at most
point = lambda i: 1000003 + 7919 * i * i + i        # the values of T

# a reduction: 1 / (con * product of factors^exp) times the sum over the columns of num[m], see finstep_exact.py
Row = collections.namedtuple('Row', 'con exp num')


def load():
    d = pickle.loads((FOLDER / 'data.pkl').read_bytes())
    d['label'] = labels(d)
    d['pole'] = {m: d['poles'][x] for m, x in d['label'].items()}
    return d


def labels(d):
    """The label of each column: as in the table of the masters, else the first one of the four sectors."""
    o = {r[0][2][1]: x for r, x in zip(d['masters'], d['table']) if x and r[0][2][0] == 'class'}
    number = {i: c for c, i in d['number'].items()}
    for m in d['columns']:
        if m in d['last']:
            o[m] = pack(*number[m])
        elif m not in o:
            tags = d['classes'][number[m]]
            t = next(t for t in ('a0', 'a1', 'c0', 'c1') if t in tags)
            o[m] = pack({'a': 0, 'c': 6}[t[0]] + int(t[1]), min(tags[t]))
    return {m: o[m] for m in d['columns']}


class Series:
    """e^v (c0 + c1 e + ...), n known coefficients; c0 is not zero, or n = 0"""
    __slots__ = ('v', 'p', 'n')

    def __init__(s, v, p, n):
        n = max(0, min(n, TERMS - v))
        p, i = p.truncate(n), 0
        if p.is_zero():
            i = n
        else:
            while p[i] == 0:
                i += 1
        s.v, s.p, s.n = v + i, p.right_shift(i), n - i

    def __add__(s, o):
        if s.v > o.v:
            s, o = o, s
        return Series(s.v, s.p + o.p.left_shift(o.v - s.v), min(s.v + s.n, o.v + o.n) - s.v)

    def __mul__(s, o):
        if isinstance(o, int):
            return Series(s.v, s.p * o, s.n)
        n = min(s.n, o.n)
        return Series(s.v + o.v, s.p.mul_low(o.p, n), n) if n else Series(s.v + o.v, s.p * 0, 0)

    def __neg__(s):
        return s * -1

    def inverse(s):
        return Series(-s.v, s.p.inverse_series_trunc(s.n), s.n)

    def cut(s, k):
        """(v, coefficients) below e^k"""
        return s.v, [int(s.p[i]) for i in range(max(0, min(s.n, k - s.v)))]


def add(a, b, x=None):
    a = dict(a)
    for m, y in b.items():
        z = y if x is None else y * x
        a[m] = a[m] + z if m in a else z
    return a


class System:
    def __init__(s, d, T, P):
        s.d, s.T, s.P, s.cache = d, T, P, {}
        s.power = [pow(T, i, P) for i in range(200)]
        s.one = s.monomial(0)
        s.product = {m: s.combination(*x) for m, x in d['products'].items()}
        s.master = [s.sum(x) for x in d['masters']]

    def monomial(s, v):
        return Series(v, nmod_poly([1], s.P), TERMS + 13)

    def series(s, p):
        o = [0] * (TERMS + 12)
        for a, b, c in p:
            if b < len(o):
                o[b] = (o[b] + c * s.power[a]) % s.P
        return Series(0, nmod_poly(o, s.P), len(o))

    def combination(s, q, M):
        q = s.series(q).inverse()
        return {m: s.series(y) * q for m, y in M.items()}

    def row(s, l):
        if l not in s.cache:
            s.cache[l] = s.combination(*s.d['rows'][l])
        return s.cache[l]

    def reduce(s, r):
        """a combination of classes by the columns: first the links, then the products"""
        for table in ({m: s.row(l) for m, l in s.d['links'].items() if m in r}, s.product):
            o = {}
            for m, x in r.items():
                o = add(o, table[m], x) if m in table else add(o, {m: x})
            r = o
        return r

    def sum(s, terms):
        """the sum of numerator / denominator * label"""
        o = {}
        for a, b, (kind, x) in terms:
            r = {x: s.one} if kind == 'class' else s.row(x)
            o = add(o, s.reduce(r), s.series(a) * s.series(b).inverse())
        return o

    def slope(s, a):
        return s.sum(s.d['slopes'][a])

    def pair(s, tag):
        return s.reduce(s.combination(*s.d['pairs'][tag]))

    def counterterms(s):
        """64 times the counterterms"""
        return s.combination(*s.d['ct'])

    def vertex(s):
        o = {m: x * pow(64, -1, s.P) for m, x in s.counterterms().items()}
        for tag in s.d['pairs']:
            o = add(o, s.pair(tag))
        return o

    def system_row(s, a):
        """the row of the closed system for the vertex ('V') or for the derivative of the master a"""
        o = {}
        for b, x in enumerate(s.d['vertex'] if a == 'V' else s.d['matrix'][a]):
            if x:
                den, (t, *e) = x[0], x[1]
                for z, n in zip((0, 1, 2, 4, 16), e):
                    den = den * pow(s.T - z, n, s.P) % s.P
                y = s.series([(i, j, c) for j, r in enumerate(x[2]) for i, c in enumerate(r) if c])
                o[b] = y * s.monomial(-t) * pow(den, -1, s.P)
        return o

    def difference(s, a):
        """the left side minus the row of the system, and the order k"""
        r = s.vertex() if a == 'V' else s.slope(a)
        for b, x in s.system_row(a).items():
            r = add(r, s.master[b], -x)
        return r, 1 if a == 'V' else s.d['depth'][a] + 1

    def eliminate(s, order=None):
        """Gauss elimination of the 87 equations for 91 multipliers, with pivots of the lowest order."""
        s.eqs = s.d['columns']
        shift = [s.monomial(3 - s.d['pole'][m]) for m in s.eqs]
        s.rows = [{j: c[m] * x for j, c in enumerate(s.master) if m in c and c[m].n} for m, x in zip(s.eqs, shift)]
        left, free, s.steps = set(range(len(s.eqs))), set(range(len(s.master))), []
        while left and free and (order is None or len(s.steps) < len(order)):
            if order:
                i, j = order[len(s.steps)]
            else:
                best = min(((x.v, len(s.rows[i]), i, j) for i in left for j, x in s.rows[i].items()
                            if j in free and x.n and x.v <= 8), default=None)
                if best is None:
                    break
                i, j = best[2:]
            v, inv = s.rows[i][j].v, s.rows[i][j].inverse()
            s.rows[i] = {k: x * inv for k, x in s.rows[i].items()}
            left.discard(i)
            free.discard(j)
            used = []
            for h in left:
                if j in s.rows[h]:
                    f = -s.rows[h].pop(j)
                    used.append((h, f))
                    s.rows[h] = add(s.rows[h], {k: x for k, x in s.rows[i].items() if k != j}, f)
            s.steps.append((i, j, inv, v, used))
        s.left = left
        return [(i, j) for i, j, *_ in s.steps]

    def solve(s, r, k):
        """the multipliers for the difference r, to the needed order; fails if the equation does not hold"""
        assert set(r) <= set(s.eqs)
        b = {i: r[m] * s.monomial(3 - s.d['pole'][m]) for i, m in enumerate(s.eqs) if m in r}
        for i, j, inv, v, used in s.steps:
            if i in b:
                b[i] = b[i] * inv
                b = add(b, {h: f for h, f in used}, b[i])
        nu = {}
        for i, j, inv, v, used in reversed(s.steps):
            x = b.get(i)
            for l, y in s.rows[i].items():
                if l != j and l in nu:
                    z = -(y * nu[l])
                    x = z if x is None else x + z
            if x is None:
                continue
            assert x.v + x.n >= k + 3 - v, 'precision'
            if x.v + v < k + 3 and x.n:
                nu[j] = x
        assert all(x.v >= k for x in nu.values()) and all(b[i].v >= k + 3 for i in s.left if i in b), 'not solved'
        return nu
