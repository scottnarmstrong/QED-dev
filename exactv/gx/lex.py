"""Exact lazy series for the f3g engine.  A series X = sum_{j,n} s^j t^n X(j,n) (lex: s first) is given by
  jlo (no level below), lo(j) (no t-order below at level j; a proved lower bound), and co(j,n) computed on demand and memoised.
No truncation anywhere: every coefficient that is asked for is exact.  Coefficients lie in Q[c0..c8, d, i0..i{NI-1}], i_k = 1/L_k;
clear() multiplies out the i_k (exact zero test)."""
from flint import fmpq_mpoly_ctx, Ordering, fmpq
NI = 24
VN = ['c%d' % i for i in range(9)] + ['d'] + ['i%d' % k for k in range(NI)]
R = fmpq_mpoly_ctx.get(VN, Ordering.degrevlex); GN = R.gens(); C = GN[:9]; dS = GN[9]; IS = GN[10:]
ONE = R.constant(1); ZR = R.constant(0); BIG = 10**6
LEAD = {}
def newinv(L):
    for k, v in LEAD.items():
        if v == L: return k
    k = len(LEAD); assert k < NI, 'too many inverse symbols'; LEAD[k] = L; return k
def reset(): LEAD.clear()
def clear(X):
    if X == 0: return X
    dct = X.to_dict(); E = [max(int(e[10+k]) for e in dct) for k in range(NI)]
    rev = R.from_dict({tuple(int(z) for z in e[:10]) + tuple(E[k]-int(e[10+k]) for k in range(NI)): c for e, c in dct.items()})
    L = [LEAD.get(k, ONE) for k in range(NI)]; return rev.compose(*GN[:10], *L)
def dc(p, i):
    r = p.derivative(i)
    for k, L in LEAD.items():
        dL = L.derivative(i)
        if dL != 0:
            q = p.derivative(10+k)
            if q != 0: r = r - q*IS[k]*IS[k]*dL
    return r
class Ser:
    def __init__(s): s.m = {}; s._lo = {}
    def lo(s, j):
        if j < s.jlo: return BIG
        if j not in s._lo: s._lo[j] = s.lo_(j)
        return s._lo[j]
    def co(s, j, n):
        if j < s.jlo or n < s.lo(j): return ZR
        k = (j, n)
        if k not in s.m: s.m[k] = s.co_(j, n)
        return s.m[k]
class Poly(Ser):
    """exact finite series from a dict {(j,n): poly}"""
    def __init__(s, d):
        super().__init__(); s.d = {k: v for k, v in d.items() if v != 0}
        s.jlo = min((j for j, n in s.d), default=BIG); s.lv = {}
        for (j, n) in s.d: s.lv[j] = min(s.lv.get(j, BIG), n)
    def lo_(s, j): return s.lv.get(j, BIG)
    def co_(s, j, n): return s.d.get((j, n), ZR)
class Sum(Ser):
    def __init__(s, terms):     # [(coef poly or number, Ser)]
        super().__init__(); s.t = [(k, X) for k, X in terms]; s.jlo = min((X.jlo for _, X in s.t), default=BIG)
    def lo_(s, j): return min((X.lo(j) for _, X in s.t), default=BIG)
    def co_(s, j, n):
        r = ZR
        for k, X in s.t:
            x = X.co(j, n)
            if x != 0: r = r + x*k
        return r
class Prod(Ser):
    def __init__(s, A, B, jmax=None):
        super().__init__(); s.A, s.B = A, B; s.jlo = A.jlo+B.jlo
    def lo_(s, j):
        A, B = s.A, s.B
        return min((A.lo(j1)+B.lo(j-j1) for j1 in range(A.jlo, j-B.jlo+1)), default=BIG)
    def co_(s, j, n):
        A, B = s.A, s.B; r = ZR
        for j1 in range(A.jlo, j-B.jlo+1):
            la, lb = A.lo(j1), B.lo(j-j1)
            if la >= BIG or lb >= BIG: continue
            for n1 in range(la, n-lb+1):
                x = A.co(j1, n1)
                if x == 0: continue
                y = B.co(j-j1, n-n1)
                if y != 0: r = r + x*y
        return r
class Map(Ser):
    def __init__(s, A, f): super().__init__(); s.A, s.f = A, f; s.jlo = A.jlo
    def lo_(s, j): return s.A.lo(j)
    def co_(s, j, n):
        x = s.A.co(j, n); return s.f(x) if x != 0 else x
class Der(Ser):
    def __init__(s, A, i): super().__init__(); s.A, s.i = A, i; s.jlo = A.jlo
    def lo_(s, j): return s.A.lo(j)
    def co_(s, j, n):
        x = s.A.co(j, n); return dc(x, s.i) if x != 0 else x
class Shift(Ser):
    def __init__(s, A, dj, dn): super().__init__(); s.A, s.dj, s.dn = A, dj, dn; s.jlo = A.jlo+dj
    def lo_(s, j): return s.A.lo(j-s.dj)+s.dn
    def co_(s, j, n): return s.A.co(j-s.dj, n-s.dn)
class Inv(Ser):
    """1/U, U with lex-lowest term (j0,n0) of coefficient L (L must not vanish identically: it is a nonzero polynomial)"""
    def __init__(s, U, lead=None):
        super().__init__(); s.U = U; j0 = U.jlo
        n0 = U.lo(j0)
        # the lower bound at the lowest level must be attained: find the first nonzero coefficient
        while U.co(j0, n0) == 0: n0 += 1
        s.j0, s.n0 = j0, n0; s.L = U.co(j0, n0); s.k = newinv(s.L); s.iL = IS[s.k]; s.jlo = -j0
        s.dlo = {}      # lower bounds of X(j) relative: X level -j0+k
    def lo_(s, j):
        k = j+s.j0
        if k == 0: return -s.n0
        # X_k = -iL t^{-n0} sum_{m>=1} U_{j0+m} X_{k-m}  - (same level higher terms): lower bound min_m lo(U_{j0+m}) - n0 + lo(X_{k-m})
        r = BIG
        for m in range(1, k+1):
            lu = s.U.lo(s.j0+m)
            if lu < BIG: r = min(r, lu-s.n0+s.lo(j-m))
        return r
    def co_(s, j, n):
        # sum_{(j1,n1)} U(j1,n1) X(j-j1+?...) : U*X = 1 -> coefficient (0,0)
        J, N = j+s.j0, n+s.n0           # coefficient of s^J t^N in U*X  (with j1 = j0+m)
        r = ONE if (J, N) == (0, 0) else ZR
        U = s.U
        for m in range(0, J+1):
            lu = U.lo(s.j0+m)
            if lu >= BIG: continue
            for n1 in range(lu, BIG):
                if m == 0 and n1 == s.n0: continue
                jx, nx = j-m, n+s.n0-n1
                if nx < s.lo(jx): break
                x = U.co(s.j0+m, n1)
                if x != 0:
                    y = s.co(jx, nx)
                    if y != 0: r = r - x*y
        return r*s.iL
class Exp(Ser):
    """exp(A) for A at level 0 only with orders >= 1"""
    def __init__(s, A): super().__init__(); s.A = A; s.jlo = 0; assert A.jlo >= 0 and A.lo(0) >= 1
    def lo_(s, j): return 0 if j == 0 else BIG
    def co_(s, j, n):
        if n == 0: return ONE
        r = ZR
        for k in range(1, n+1):
            a = s.A.co(0, k)
            if a != 0: r = r + a*s.co(0, n-k)*k
        return r*fmpq(1, n)
class Pow(Ser):
    """(A/(L t^n0))^q : normalised power, A at level 0; q a polynomial in d (coefficient ring)"""
    def __init__(s, A, q):
        super().__init__(); s.A = A; s.jlo = 0; n0 = A.lo(0)
        while A.co(0, n0) == 0: n0 += 1
        s.n0 = n0; s.L = A.co(0, n0); s.k = newinv(s.L); s.iL = IS[s.k]; s.q = q
    def lo_(s, j): return 0 if j == 0 else BIG
    def co_(s, j, n):
        if n == 0: return ONE
        r = ZR
        for k in range(1, n+1):
            a = s.A.co(0, s.n0+k)
            if a != 0: r = r + (s.q*k-(n-k))*a*s.iL*s.co(0, n-k)
        return r*fmpq(1, n)
def fromP(P, u, w, filt=None):
    g = {}
    for e, cf in P.to_dict().items():
        j = sum(e[i]*u[i] for i in range(9)); n = sum(e[i]*w[i] for i in range(9)); g.setdefault((j, n), {})[e] = cf
    return Poly({k: R.from_dict(v) for k, v in g.items()})
