"""Lemma P1 on f3b (terms P and PA of plans/f3bdef/dens.py, the writer's exact numerators, d symbolic).
In these terms z = y = 0, the outer photon 0 with electron 3 factorizes (W = a0+a3, q = a3/W, p = 1/2W), and the numerator is
C0 + C1 q + C2 q^2 with C_j functions of the block variables (w = 1/2T, u = 1/2V, x) only.
Claim: after the integral over the block electrons a4, a5, a6 at fixed a1, a2:  C0 -> 0, no p, and I[C2]/I[C1] = -(d-2)/2,
so the reduced graph is const * a3 W^(-d/2) [4q - 2(d-2)q^2] e^(-a3^2/W)."""
import sys; sys.dont_write_bytecode = True; sys.path.insert(0, 'QED-he6/plans/f3bdef')
from dens import NUM, ROW
from mpmath import mp, mpf, beta, quad, nstr
mp.dps = 30
def split(P):
    o = {}
    for e, c in P.to_dict().items():
        z, w, p, q, y, u, x, dd = map(int, e)
        if z or y: continue
        o.setdefault((p, q), {}).setdefault((w, u, x), []).append((dd, mpf(int(c))))
    return o
def I(C, d, a1, a2, rho):
    """int a4 a5^2 a6 da4 da5 da6 (V T)^(-d/2) C, T = a1+a4+a5+rho a2 x, V = a2+a6; a4,a5 at fixed sum s give B(2,3) s^4"""
    def f(x):
        T0 = a1 + rho * a2 * x; V = a2 / (1 - x); r = mpf(0)
        for (w, u, k), l in C.items():
            c = sum(v * d ** n for n, v in l)
            r += c * mpf(2) ** (-w - u) * V ** (-u) * x ** k * beta(5, d / 2 + w - 5) * T0 ** (5 - d / 2 - w)
        return r * beta(2, 3) * a2 * x / (1 - x) * V ** (-d / 2) * a2 / (1 - x) ** 2
    return quad(f, [0, .25, .5, .75, 1])
for name, P, rho in (('P', NUM['P'], 1), ('PA', ROW['P'], 0)):
    o = split(P); print(name, 'monomials (p,q) left at z=y=0:', sorted(o))
    for d in (mpf(4), mpf('4.3'), mpf('3.7')):
        for a1, a2 in ((mpf('1.3'), mpf('0.4')), (mpf('0.2'), mpf(3))):
            i1, i2 = I(o[0, 1], d, a1, a2, rho), I(o[0, 2], d, a1, a2, rho)
            print('  d', nstr(d, 3), 'a1,a2', nstr(a1, 3), nstr(a2, 3), 'I1', nstr(i1, 12), ' I2/I1 + (d-2)/2 =', nstr(i2 / i1 + (d - 2) / 2, 5))
