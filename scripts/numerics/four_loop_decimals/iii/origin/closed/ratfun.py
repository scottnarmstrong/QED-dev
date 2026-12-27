# rational functions of T over Q with denominators in the points PT: (numerator fmpq_poly, exponents)
from flint import fmpq, fmpq_poly
PT = (0, 1, 2, 4, 16)
LIN = [fmpq_poly([-z, 1]) for z in PT]
class RF:
    __slots__ = ('n', 'd')
    def __init__(s, n, d=(0,) * 5, red=True):
        d = list(d)
        if not n: d = [0] * 5
        elif red:
            for i, z in enumerate(PT):
                while n(fmpq(z)) == 0 and (d[i] > 0):
                    n = divmod(n, LIN[i])[0]; d[i] -= 1
        s.n, s.d = n, tuple(d)
    def __bool__(s): return bool(s.n)
    def up(s, d):
        n = s.n
        for i in range(5):
            if d[i] > s.d[i]: n = n * LIN[i] ** (d[i] - s.d[i])
        return n
    def __add__(s, o):
        if not s.n: return o
        if not o.n: return s
        d = tuple(map(max, s.d, o.d)); return RF(s.up(d) + o.up(d), d)
    def __neg__(s): return RF(-s.n, s.d, False)
    def __sub__(s, o): return s + (-o)
    def __mul__(s, o):
        if not isinstance(o, RF): return RF(s.n * o, s.d, False) if o else ZERO
        if not s.n or not o.n: return ZERO
        return RF(s.n * o.n, tuple(a + b for a, b in zip(s.d, o.d)))
    def __eq__(s, o): return not (s - o)
    def __hash__(s): return hash((str(s.n), s.d))
    def diff(s):
        # (n/q)' = (n' prod - n sum d_i prod_{j != i}) / (q prod) over the occurring points
        J = [i for i in range(5) if s.d[i]]; p = fmpq_poly([1])
        for i in J: p = p * LIN[i]
        r = s.n.derivative() * p
        for i in J: r = r - s.n * divmod(p, LIN[i])[0] * s.d[i]
        return RF(r, tuple(x + (1 if x else 0) for x in s.d))
    def __call__(s, T):
        T = fmpq(T); v = s.n(T)
        for z, m in zip(PT, s.d): v = v / (T - z) ** m
        return v
    def deg(s): return s.n.degree(), sum(s.d)
    def __repr__(s): return '(%s)/%s' % (s.n, s.d)
ZERO = RF(fmpq_poly([0])); ONE = RF(fmpq_poly([1]))
def q(x): return RF(fmpq_poly([x if isinstance(x, fmpq) else fmpq(getattr(x, 'numerator', x), getattr(x, 'denominator', 1))]))
def from_pair(r):
    """(coefficients, {point: multiplicity}) of the pickles in gt/"""
    return RF(fmpq_poly([fmpq(c.numerator, c.denominator) for c in r[0]]), [r[1].get(z, 0) for z in PT])
# ---- rows: dictionaries key -> RF
def radd(a, b, f=None):
    o = dict(a)
    for k, x in b.items():
        if f is not None: x = x * f
        y = o[k] + x if k in o else x
        if y: o[k] = y
        else: o.pop(k, None)
    return o
