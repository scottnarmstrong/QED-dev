"""S1 at d = 4, fixed regulators l = 0.7, L = 3: density and integral cut off at a_i > eta, electrons first.  reg(a) = exp(-l^2 a) - exp(-L^2 a).
The labels of S2: s2_eta.py."""
import numpy as np, math
from mpmath import mp, quad, exp, log, mpf, inf, nstr
l2, L2 = 0.7 ** 2, 3.0 ** 2
reg = lambda a: np.exp(-l2 * a) - np.exp(-L2 * a)
# --- S1: J(a) = int b (a+b)^-2 exp(-b^2/(a+b)) db
J = lambda a: quad(lambda t: (lambda b: b * b / (a + b) ** 2 * exp(-b * b / (a + b)))(exp(t)), [-60, -20, -5, 0, 3, 8])
print('S1 density J(a): J(a)/ln(1/a) at a = 1e-4,1e-8,1e-12:', [nstr(J(mpf(a)) / log(1 / mpf(a)), 6) for a in ('1e-4', '1e-8', '1e-12')], ';  2a J(a) at a = 1e2,1e4,1e6:', [nstr(2 * a * J(mpf(a)), 6) for a in (1e2, 1e4, 1e6)])
def I1(eta): return quad(lambda t: J(exp(t)) * exp(t) * (exp(-l2 * exp(t)) - exp(-L2 * exp(t))), [log(mpf(eta)), -6, -2, 0, 1, 2, 3, 5])
mp.dps = 15
for e in ('1e-1', '1e-2', '1e-3', '1e-5', '1e-8'): print('  eta', e, 'int reg J =', nstr(I1(e), 10))
print('  const/a would give int reg/(2a) = ln(L^2/l^2)/2 =', math.log(L2 / l2) / 2)
