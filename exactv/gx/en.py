"""Exact E[N] on the curve alpha_i = c_i s^{u_i} t^{w_i} (lex: s first), lazily.
R_a = U^{d/2} e^{F/U} (-d/dalpha)^a [U^{-d/2} e^{-F/U}] = E[prod_i D_i^{a_i}];  Rt_a = s^{u.a} t^{w.a} R_a obeys
Rt_{a+e_i} = Yt_i Rt_a - d/dc_i Rt_a,  Yt_i = d/dc_i [ (d/2) log U + F/U ] on the curve.
Lines with nu = 0 carry alpha = 0: their derivatives are taken first with c_Z nilpotent (degree <= DZ), then c_Z = 0."""
from lex import *
def UFpoly(V, m2, lines):
    A = [[sum((C[i]*V[i][p]*V[i][q] for i in lines), ZR) for q in range(3)] for p in range(3)]
    b = [sum((C[i]*V[i][p]*V[i][3] for i in lines), ZR) for p in range(3)]
    dg = sum((C[i]*(m2[i]-V[i][3]**2) for i in lines), ZR)
    adj = [[None]*3 for _ in range(3)]
    for p in range(3):
        for q in range(3):
            p1, p2, q1, q2 = (p+1) % 3, (p+2) % 3, (q+1) % 3, (q+2) % 3
            adj[q][p] = A[p1][q1]*A[p2][q2]-A[p1][q2]*A[p2][q1]
    U = sum((A[0][q]*adj[q][0] for q in range(3)), ZR)
    F = dg*U+sum((b[p]*adj[p][q]*b[q] for p in range(3) for q in range(3)), ZR)
    return U, F
def pfilt(P, ok):
    if P == 0: return P
    return R.from_dict({e: c for e, c in P.to_dict().items() if ok(e)})
def dpoly(cf):
    k = ZR
    for e, z in enumerate(cf): k = k+R.constant(fmpq(z.numerator, z.denominator))*dS**e
    return k
class Fam:
    def __init__(s, fam):
        s.fam = fam; nu = fam['nu']; s.Z = [i for i in range(9) if nu[i] == 0]; s.M = [i for i in range(9) if nu[i] > 0]
        s.T = [(a, dpoly(c)) for a, c in fam['T']]; s.DZ = max(sum(a[z] for z in s.Z) for a, _ in s.T)
        s.Uf, s.Ff = UFpoly(fam['V'], fam['m2'], range(9))
        z0 = lambda e: all(e[z] == 0 for z in s.Z); s.z0 = z0
        s.U0, s.F0 = pfilt(s.Uf, z0), pfilt(s.Ff, z0)
        def par(a):
            for i in s.M+s.Z:
                if a[i]: return i, tuple(x-(k == i) for k, x in enumerate(a))
        s.par = par; need = set(a for a, _ in s.T); st = list(need)
        while st:
            a = st.pop()
            if any(a):
                i, p = par(a)
                if p not in need: need.add(p); st.append(p)
        s.nodes = sorted(need, key=lambda a: (sum(a), a))
        # ISP-only nodes exactly: R_a = P_a / U^m_a (c_Z symbolic, then c_Z = 0)
        U, F = s.Uf, s.Ff; s.ispP = {}; memo = {tuple([0]*9): (ONE, 0)}
        for a in s.nodes:
            if not any(a) or any(a[i] for i in s.M): continue
            i, p = par(a); P, m = memo[p]; dU = U.derivative(i); dF = F.derivative(i)
            Q = dS*fmpq(1, 2)*dU*U*P+(dF*U-F*dU)*P-P.derivative(i)*U*U+m*P*dU*U; m2 = m+2
            while m2 > 0:
                q, r = divmod(Q, U)
                if r != 0: break
                Q = q; m2 -= 1
            memo[a] = (Q, m2)
        for a, (P, m) in memo.items():
            if any(a): s.ispP[a] = (pfilt(P, z0), m)
    def EN(s, u, w):
        """lazy series of sum_T C_T R_{a_T} on the curve (u: s-weights, w: t-weights); ISP weights forced to 0"""
        Z, M = s.Z, s.M
        u = [0 if i in Z else u[i] for i in range(9)]; w = [0 if i in Z else w[i] for i in range(9)]
        U0 = fromP(s.U0, u, w); F0 = fromP(s.F0, u, w); iU = Inv(U0)
        def Y(Us, Fs, iUs, i, filt=None):
            dU, dF = Der(Us, i), Der(Fs, i)
            P = lambda A, B: Prod(A, B) if filt is None else Map(Prod(A, B), filt)
            return Sum([(dS*fmpq(1, 2), P(dU, iUs)), (1, P(dF, iUs)), (-1, P(P(Fs, dU), P(iUs, iUs)))])
        Ym = {i: Y(U0, F0, iU, i) for i in M}
        Rt = {tuple([0]*9): Poly({(0, 0): ONE})}
        isp = [a for a in s.nodes if any(a) and all(a[i] == 0 for i in M)]
        for a in isp:
            P, m = s.ispP[a]
            X = fromP(P, u, w)
            for _ in range(m): X = Prod(X, iU)
            Rt[a] = X
        for a in s.nodes:
            if a in Rt: continue
            i, p = s.par(a)
            Rt[a] = Sum([(1, Prod(Ym[i], Rt[p])), (-1, Der(Rt[p], i))])
        ua = lambda a: sum(a[i]*u[i] for i in range(9)); wa = lambda a: sum(a[i]*w[i] for i in range(9))
        E = Sum([(cf, Shift(Rt[a], -ua(a), -wa(a))) for a, cf in s.T])
        return E, U0
class Levels(Ser):
    """sum of the levels j <= J of a lex series, as a t-series at level 0"""
    def __init__(s, A, J): super().__init__(); s.A, s.J = A, J; s.jlo = 0
    def lo_(s, j): return min((s.A.lo(k) for k in range(s.A.jlo, s.J+1)), default=BIG) if j == 0 else BIG
    def co_(s, j, n):
        r = ZR
        for k in range(s.A.jlo, s.J+1): r = r+s.A.co(k, n)
        return r
class Level(Ser):
    """one level of a lex series as a t-series"""
    def __init__(s, A, J): super().__init__(); s.A, s.J = A, J; s.jlo = 0
    def lo_(s, j): return s.A.lo(s.J) if j == 0 else BIG
    def co_(s, j, n): return s.A.co(s.J, n)
