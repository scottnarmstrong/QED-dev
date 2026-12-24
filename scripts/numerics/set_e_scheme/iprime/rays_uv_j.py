"""UV rays for the soft terms of f3j, one at a time, d = 4 (same test as rays_uv.py). Numerators: plans/f3jdom/pieces.py, block variables
u=1/V, V=a2+a5, x=a5/V; v=1/W, W=a1+b4, y=b4/W; w=1/T, T=a0+b3, z=b3/T; prefactor a3^2 a4^2 a5 (uvw)^2.
b4 = a4 + a2 a5/V (A not contracted) or a4;  b3 = a3 + a1 y (D exact) or a3 (after C).  The exponentials tend to 1 on UV rays.
A-terms: the kinetic part u U1 and the mass part M(...)(u f + rho) are tested separately (M proportional to the insertion up to a multiple of the reduced graph)."""
import sys, os, itertools, math, random
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
D = 'QED-he6/plans/f3jdom'; os.chdir(D); sys.path.insert(0, D)
from pieces import *
import mpmath as mp; mp.mp.dps = 60
def rows(p):
    U1 = co(p, 'u', 1); c0, c1 = co(U1, 'x', 0), co(U1, 'x', 1); M = (d + 2) * c0 + 4 * c1; return u * U1, M * (u * f_d + rho)
CP, PC = C(P), Pl(C(P)); CD = C(Dt)
T_ = {'C': (CP, 1, 0), 'PC': (PC, 1, 0), 'D': (Dt, 0, 1), 'CD': (CD, 0, 0)}
for n, p, b, e in (('AC', CP, 0, 0), ('PAC', PC, 0, 0), ('AD', Dt, 0, 1), ('ACD', CD, 0, 0)):
    k, m = rows(p); T_[n + ' kin'] = (k, b, e)
    if m != 0: T_[n + ' mass'] = (m, b, e)
V4 = {n: [(tuple(map(int, k[1:7])), Fr(int(c.numerator), int(c.denominator)) * 4 ** int(k[0])) for k, c in p.to_dict().items()] for n, (p, _, _) in T_.items()}
random.seed(5); Cc = [Fr(random.randrange(20, 90), random.randrange(20, 90)) for _ in range(6)]
def value(n, a):
    _, b, e = T_[n]; a0, a1, a2, a3, a4, a5 = a; V = a2 + a5; X = a5 / V; b4 = a4 + (a2 * X if b else 0); W = a1 + b4; Y = b4 / W; b3 = a3 + (a1 * Y if e else 0); T = a0 + b3; Z = b3 / T
    q = (1 / V, 1 / W, 1 / T, X, Y, Z); r = Fr(0)
    pw = [[t ** i for i in range(16)] for t in q]
    for k, c in V4[n]:
        for i in range(6): c = c * pw[i][k[i]]
        r += c
    return r * a3 ** 2 * a4 ** 2 * a5 * (q[0] * q[1] * q[2]) ** 2
mn = {}; bad = 0; WR = [w for w in itertools.product((0, 1, 2), repeat=6) if any(w) and math.gcd(*w) == 1]
def job(w):
    o = {}
    for n in T_:
        a, b = (value(n, [c / Fr(2) ** (N * k) for c, k in zip(Cc, w)]) for N in (60, 61))
        if a and b: o[n] = mp.log(abs(mp.mpf(a.numerator) / a.denominator / (mp.mpf(b.numerator) / b.denominator)), 2)
    return w, o
if __name__ == '__main__':
    import multiprocessing as MP
    with MP.get_context('fork').Pool(8) as p:
        for w, o in p.imap_unordered(job, WR, 8):
            for n, s in o.items():
                r = int(mp.nint(s)); bad = max(bad, abs(s - r)); m = r + sum(w)
                for t, q in (('no reg', m), ('reg', m + sum(w[:3]))):
                    z_ = mn.setdefault((n, t), [q, []])
                    if q < z_[0]: z_[0] = q; z_[1] = []
                    if q == z_[0]: z_[1].append(w)
    print('family f3j rays', len(WR), 'max rounding', mp.nstr(bad, 3), 'zero polynomials:', [n for n in V4 if not V4[n]])
    for (n, t), (m, l) in sorted(mn.items()): print(f'  {n:9} {t:7} least margin {m} on {len(l)} rays, e.g.', min(l, key=sum))
