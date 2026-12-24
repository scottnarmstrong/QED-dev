"""rational reconstruction of the CT_X coefficients from ct_many.out (exact; checked on all points)"""
from flint import fmpq, fmpq_mat, fmpq_poly
import sympy
data = []
for line in open('ct_many.out'):
    a, rest = line.split(' CT_X ')
    dct = eval(rest.split(' extra ')[0].replace("'", "'"), {}, {})
    data.append((fmpq(*map(int, a.split('/'))), dct))
# values are printed as fractions: re-parse
def parse(s):
    return fmpq(*map(int, s.split('/'))) if '/' in s else fmpq(int(s))
data = []
import re
for line in open('ct_many.out'):
    a, rest = line.split(' CT_X ')
    vals = dict(re.findall(r"'(J\d+)': (-?\d+(?:/\d+)?)", rest))
    data.append((parse(a), {k: parse(v) for k, v in vals.items()}))
def fit(pts, n, m):
    # N of degree n, D of degree m with leading coeff of D = 1 ... use D(d) = sum_{j<=m} b_j d^j, b_m = 1
    rows = []; rhs = []
    for x, y in pts[:n + m + 1]:
        rows.append([x ** i for i in range(n + 1)] + [-y * x ** j for j in range(m)])
        rhs.append([y * x ** m])
    A = fmpq_mat(rows); B = fmpq_mat(rhs)
    try:
        sol = A.solve(B)
    except Exception:
        return None
    N = fmpq_poly([sol[i, 0] for i in range(n + 1)]); D = fmpq_poly([sol[n + 1 + j, 0] for j in range(m)] + [1])
    if all(D(x) != 0 and N(x) / D(x) == y for x, y in pts):
        return N, D
    return None
d = sympy.Symbol('d')
res = {}
for key in ('J15', 'J16', 'J18'):
    pts = [(x, v[key]) for x, v in data]
    found = None
    for tot in range(0, 44):
        for m in range(0, tot + 1):
            r = fit(pts, tot - m, m)
            if r:
                found = r; break
        if found: break
    N, D = found
    e = sympy.factor(sympy.Poly([sympy.Rational(int(c.p), int(c.q)) for c in reversed(N.coeffs())], d).as_expr() /
                     sympy.Poly([sympy.Rational(int(c.p), int(c.q)) for c in reversed(D.coeffs())], d).as_expr())
    res[key] = e
    print(key, 'deg', N.degree(), D.degree(), 'points', len(pts))
    print('  ', e)
open('ct_symbolic.out', 'w').write(repr({k: str(v) for k, v in res.items()}) + '\n')
