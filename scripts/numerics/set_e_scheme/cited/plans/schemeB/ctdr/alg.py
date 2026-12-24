"""CT_DR, own derivation (schemeB, 2026-12-24). d-dimensional Dirac algebra, coefficients fmpq_poly in d.
Vectors are integer coordinate triples over the basis (P, k1, k2); P.P = 1 (on shell, m = 1).
Scalars: s0 = P.k1, s1 = P.k2, s2 = k1.k1, s3 = k1.k2, s4 = k2.k2.
A string is a tuple of atoms: ('v', coords) slashed vector, ('i', name) Lorentz index (each name twice).
tr(1) = 4."""
from flint import fmpq_poly, fmpq
from functools import lru_cache
DP = fmpq_poly([0, 1])          # the variable d
ONE = fmpq_poly([1])
Z5 = (0, 0, 0, 0, 0)

def padd(a, b, c=None):
    for m, v in b.items():
        w = a.get(m)
        w = (v if c is None else v * c) if w is None else (w + (v if c is None else v * c))
        if w == 0:
            a.pop(m, None)
        else:
            a[m] = w
    return a

def pmul(a, b):
    r = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = tuple(x + y for x, y in zip(m1, m2))
            w = r.get(m)
            w = c1 * c2 if w is None else w + c1 * c2
            if w == 0:
                r.pop(m, None)
            else:
                r[m] = w
    return r

_SP = {(0, 1): 0, (0, 2): 1, (1, 1): 2, (1, 2): 3, (2, 2): 4}

def dot(u, v):
    """u, v coordinate triples -> scalar polynomial"""
    r = {}
    for i in range(3):
        for j in range(3):
            c = u[i] * v[j]
            if not c:
                continue
            if (i, j) == (0, 0):
                m = Z5
            else:
                a, b = min(i, j), max(i, j)
                e = [0] * 5
                e[_SP[(a, b)]] = 1
                m = tuple(e)
            r[m] = r.get(m, 0) + c
    return {m: fmpq_poly([c]) for m, c in r.items() if c}

@lru_cache(None)
def _dot(u, v):
    return tuple(dot(u, v).items())

def simp(s):
    sc = {Z5: ONE}
    s = list(s)
    i = 0
    while i < len(s) - 1:
        if s[i] == s[i + 1]:
            sc = pmul(sc, dict(_dot(s[i], s[i])))
            del s[i:i + 2]
            if not sc:
                return {}, ()
            i = max(i - 1, 0)
        else:
            i += 1
    return sc, tuple(s)

@lru_cache(None)
def trv(s):
    """trace of slashed vectors (tuple of coordinate triples)"""
    n = len(s)
    if n == 0:
        return ((Z5, fmpq_poly([4])),)
    if n % 2:
        return ()
    acc = {}
    a = s[0]
    for k in range(1, n):
        dp = dict(_dot(a, s[k]))
        if not dp:
            continue
        sc, rest = simp(s[1:k] + s[k + 1:])
        if not sc:
            continue
        padd(acc, pmul(pmul(dp, sc), dict(trv(rest))), ONE if k % 2 else -ONE)
    return tuple(acc.items())

def _C(S):
    """gamma^a S gamma_a  ->  list of (coef, string)"""
    if not S:
        return [(DP, ())]
    X = S[0]
    rest = S[1:]
    out = [(fmpq_poly([2]), rest + (X,))]
    for c, s in _C(rest):
        out.append((-c, (X,) + s))
    return out

@lru_cache(None)
def trace_str(s):
    """full trace of a string of atoms; returns tuple of (monomial, coef)"""
    for i, x in enumerate(s):
        if x[0] == 'i':
            j = s.index(x, i + 1)
            acc = {}
            for c, m in _C(s[i + 1:j]):
                padd(acc, dict(trace_str(s[:i] + m + s[j + 1:])), c)
            return tuple(acc.items())
    vs = tuple(x[1] for x in s)
    sc, vs2 = simp(vs)
    if not sc:
        return ()
    return tuple(pmul(sc, dict(trv(vs2))).items())

# ---------------------------------------------------------------- line strings
# A "line" is a list of elements: ('g', atom) a gamma factor (atom = ('v',coords) or ('i',name)),
# ('S', mom) a propagator 1/(mom-slash - 1) (mom: coords triple), ('U',) unit (no-op).
# An expression is a list of (coef fmpq, line).

def expand_numerators(line):
    """returns list of (coef, atoms tuple, denominators tuple of moms) with S -> (mom-slash + 1)/(mom^2 - 1)"""
    out = [(fmpq(1), (), ())]
    for el in line:
        if el[0] == 'g':
            out = [(c, a + (el[1],), dn) for c, a, dn in out]
        elif el[0] == 'S':
            mom = el[1]
            new = []
            for c, a, dn in out:
                new.append((c, a + (('v', mom),), dn + (mom,)))
                new.append((c, a, dn + (mom,)))
            out = new
    return out

def ins_unit(expr):
    """d/dM : each S -> S S"""
    out = []
    for c, line in expr:
        for i, el in enumerate(line):
            if el[0] == 'S':
                out.append((c, line[:i] + [el, el] + line[i + 1:]))
    return out

def ins_vec(expr, vec, coeff_of):
    """derivative d/d(lambda) where mom depends on lambda with d mom/d lambda = coeff_of(mom) * vec:
    S -> - coeff * S vec-slash S   (vec given as an atom)"""
    out = []
    for c, line in expr:
        for i, el in enumerate(line):
            if el[0] == 'S':
                k = coeff_of(i, el[1])
                if k:
                    out.append((-c * k, line[:i] + [el, ('g', vec), el] + line[i + 1:]))
    return out
