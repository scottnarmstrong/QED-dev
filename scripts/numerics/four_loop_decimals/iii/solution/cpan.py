"""Exact integer arithmetic for the discs of QED/Quadrature/ComplexDisc.lean and ColumnTest.lean: sizes of polynomials, weights, one disc.
System: list of rows (den, ent); den = list of factors, ent = list of (j, l); lists of integers, lowest power of T first.
Gaussian integers are pairs. The numbers are computed as in the Lean definitions."""
import math
def gm(x, y): return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])
def ga(x, y): return (x[0]+y[0], x[1]+y[1])
def coefs(al, et, m, l, d):
    assert len(l) <= d+1, 'degree of a numerator above that of the denominator'
    if not l: return []
    h = coefs(al, et, m, l[1:], max(d-1, 0)); u = (l[0]*m**d, 0); out = []
    for b in h: out.append(ga(u, gm(al, b))); u = gm(et, b)
    return out + [u]
def upper(x): a, b = abs(x[0]), abs(x[1]); return a+b+max(a, b)
def lower(x): return max(7*(abs(x[0])+abs(x[1])), 10*max(abs(x[0]), abs(x[1])))
def upsum(L): return sum(map(upper, L))
def lowsum(L): return max(0, lower(L[0])-5*upsum(L[1:])) if L else 0
def deg(F): return sum(len(f)-1 for f in F)
def pmul(a, b):
    r = [(0, 0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] = ga(r[i+j], gm(x, y))
    return r
def homsize(t, m, l, d): return abs(l[0])*m**d + t*homsize(t, m, l[1:], max(d-1, 0)) if l else 0
def ceil(a, b): return -(-a//b)
def stair(c, chunk=8):
    while c and c[-1] == 0: c = c[:-1]
    out = []
    for i in range(0, len(c), chunk):
        q = c[i:i+chunk]; a = max(max(abs(x) for x in q).bit_length()+1, 1)
        out.append((a, len(q), sum((x+(1 << (a-1))) << (a*k) for k, x in enumerate(q))))
    return out
def sizes(sys, al, et, m, s, N):
    """For each piece: the matrix of the majorants (floats) and the exact data of the test."""
    out = []
    for t in range(s):
        be = (s*al[0]+(2*t+1-s)*et[0], s*al[1]+(2*t+1-s)*et[1]); M = s*m; rows = []
        for den, ent in sys:
            d = deg(den); lo = 1
            for f in den: lo *= lowsum(coefs(be, et, M, f, len(f)-1))
            assert lo > 0, "a denominator is not bounded from below"
            rows.append((lo, 10**len(den), d, [(j, upsum(coefs(be, et, M, l, d))) for j, l in ent]))
        out.append(rows)
    return out
def pathWeights(sys, segs, size=8, fs=None, info=False):
    """One weight vector for all segments (al, et, m, s) of a path. With K the matrix of majorants of a piece and mu = f rho(K):
    w = sum over k of (max of K/mu over all pieces)^k 1, so K w <= mu w for each piece. f is chosen for the smallest total loss:
    growth on the path plus logarithm of (largest weight / smallest weight). Only positive numbers are added."""
    import numpy as np
    n = len(sys); Ks = []; best = None
    for al, et, m, s in segs:
        for rows in sizes(sys, al, et, m, s, n):
            K = np.zeros((n, n))
            for i, (lo, A, d, e) in enumerate(rows):
                for j, u in e: K[i, j] = upper(et)*u*A/(4*s*m*lo)
            Ks.append((K, radius(K)))
    for f in fs or [1.1*1.25**k for k in range(28)]:
        M = np.maximum.reduce([K/(f*r) for K, r in Ks]); w = np.ones(n); v = w; ok = False
        for _ in range(4000):
            v = M @ v; w = w+v
            if v.max() > 1e200: break
            if (v <= 1e-6*w).all(): ok = True; break
        if not ok: continue
        g = 2*sum(f*r for _, r in Ks)/np.log(2); l = np.log2(w.max()/w.min())
        if best is None or g+l < best[0]: best = (g+l, g, l, f, w)
    w = best[4]/best[4].min(); W = [max(1, math.ceil(float(x)*2**size)) for x in w]
    return (W, best[:4]) if info else W
def radius(K):
    """Spectral radius of a matrix with entries >= 0, by its strongly connected blocks."""
    import numpy as np
    n = len(K); R = (K > 0) | np.eye(n, dtype=bool); r = 0
    for k in range(n): R = R | (R[:, [k]] & R[[k], :])
    for i in range(n):
        c = [j for j in range(n) if R[i, j] and R[j, i]]; r = max(r, max(abs(np.linalg.eigvals(K[np.ix_(c, c)]))))
    return r
# --- text for Lean
def num(x): return hex(x) if x > 9 else str(x)
def wrap(items, ind="  ", w=98, op="[", cl="]"):
    out = []; cur = ind+op
    for i, t in enumerate(items):
        t += cl if i == len(items)-1 else ","
        if len(cur)+len(t)+1 > w and cur.strip() not in ("", op): out.append(cur.rstrip()); cur = ind+" "
        cur += t+" "
    if not items: cur += cl
    out.append(cur.rstrip()); return "\n".join(out)
# --- real polynomials on a disc, path of segments z = (a + b u)/q inside it (QED/Quadrature/ComplexDisc.lean)
def along(al, et, m, leg):
    a, b, q = leg; return (ga((q*al[0], q*al[1]), gm(et, a)), gm(et, b), m*q)
def arc():
    """-1 -> (-4+3i)/5 ... -> 1 on points of the unit circle: -1, (-3+4i)/5, (3+4i)/5, 1 with common denominator 10."""
    P = [(-10, 0), (-6, 8), (6, 8), (10, 0)]
    return [((A[0]+B[0], A[1]+B[1]), (B[0]-A[0], B[1]-A[1]), 20) for A, B in zip(P, P[1:])]
def disc(sys, al, et, m, sol, p, legs, s, wt, Y=1000, chunk=8):
    """sol: list of lists of integers (coefficients of z^k times 2^p); legs: list of (a, b, q); s: pieces for each leg."""
    n = len(sys); N = max(map(len, sol)); st = [(stair(c, chunk), []) for c in sol]
    a = max([c[0] for x, _ in st for c in x]+[1]); nm = max(sum(c[1] for c in x) for x, _ in st); E = []; k = W = 0
    t = abs(al[0])+abs(al[1])+abs(et[0])+abs(et[1])
    for i, (den, ent) in enumerate(sys):
        d = deg(den); Ec = [1]
        r = lambda f, d: [x[0] for x in coefs(al, et, m, f, d)]
        for f in den: Ec = conv(Ec, r(f, len(f)-1))
        R = [m*x for x in conv(Ec, [q*c for q, c in enumerate(sol[i])][1:] or [0])]
        for j, l in ent:
            q = conv([et[0]*x for x in r(l, d)], sol[j]); R += [0]*(len(q)-len(R))
            for i1, x in enumerate(q): R[i1] -= x
        while R and R[-1] == 0: R.pop()
        e = max(max(R+[0]).bit_length(), max(-min(R+[0])-1, 0).bit_length()); E.append(e); k = max(k, len(R)); ps = 1
        for f in den: ps *= homsize(t, m, f, len(f)-1)
        M = m*ps*nm*2**a+(abs(et[0])+abs(et[1]))*sum(homsize(t, m, l, d) for _, l in ent)*2**a+2**(e+1); W = max(W, (M-1).bit_length())
    k = max(k, 1); L = []
    for (la, lb, q), sl in zip(legs, s):
        A_, B_, M_ = along(al, et, m, (la, lb, q)); G_ = []; dn = 1
        for rows in sizes(sys, A_, B_, M_, sl, N):
            g = 0
            for i, (lo, A, d, e) in enumerate(rows):
                g = max(g, ceil(upper(B_)*sum(u*wt[j] for j, u in e)*A*Y, 4*wt[i]*sl*M_*lo))
                dn = max(dn, ceil(upper(lb)*k*2**E[i]*A*(sl*q)**d*2**p, wt[i]*M_*lo*2**p))
            G_.append(g)
        L.append(dict(a=la, b=lb, q=q, s=sl, G=G_, dn=dn))
    return dict(al=al, et=et, m=m, p=p, a=a, sol=st, raw=sol, wt=wt, w=W, n=nm, k=k, s=1, Y=Y, dn=1, dd=2**p, E=E, G=[], legs=L)
def conv(a, b):
    """Product of integer polynomials by packing."""
    if not a or not b: return []
    B = max(map(abs, a)).bit_length()+max(map(abs, b)).bit_length()+min(len(a), len(b)).bit_length()+2; v = lambda c: sum(x << (B*i) for i, x in enumerate(c))
    x = v(a)*v(b); out = []; h = 1 << (B-1); mk = (1 << B)-1
    for _ in range(len(a)+len(b)-1):
        r = ((x+h) & mk)-h; out.append(r); x = (x-r) >> B
    return out
