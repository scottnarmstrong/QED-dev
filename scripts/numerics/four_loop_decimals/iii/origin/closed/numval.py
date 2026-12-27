# floating-point values of the level functions at some points (from the solution in gt/), and values of rows
import pickle, os
from mpmath import mp, mpf, zeta, pi, log, taylor, gamma, polylog
mp.dps = 40
def omega(e): return gamma(1+e/2)**2*gamma(1-e)*gamma(1+2*e)/(gamma(1+e)*gamma(1+3*e/2)*gamma(1-e/2))
with mp.workdps(80): _w = [x for x in taylor(omega, 0, 9)]
W = [mpf(x) for x in _w[2:]]
def load(fn):
    out = []
    for T, Y, Wc, g in pickle.load(open(fn, 'rb')):
        v = {('b%d' % i, k): mpf(Y[i][k]) for i in range(87) for k in range(3)}
        v['1', 0] = mpf(1); v.update({('1', k): mpf(0) for k in range(1, 5)})
        for (b, k), x in Wc.items():
            if b not in ('tt', 'S3'): v[b, k] = mpf(x)
        s3 = [mpf(Wc['S3', k]) for k in range(4)]
        s = [s3[k + 1] + W[k + 1] / 2 for k in range(3)]
        for c, a in (('w', W), ('s', s)):
            for k in range(3): v[c + '.1', k] = a[k]
            for m in ('Lg', 'Bt'):
                for k in range(3): v[c + '.' + m, k] = sum(a[j] * mpf(Wc[m, k - j]) for j in range(k + 1))
        out.append((mpf(T), v, {k: mpf(x) for k, x in g.items()}))
    return out
def val(row, T, v):
    t = mpf(0)
    for k, x in row.items():
        n, d = x if isinstance(x, tuple) else ([str(c) for c in x.n.coeffs()], x.d)
        s = mpf(0)
        for c in reversed(n): a, b = (c.split('/') + ['1'])[:2]; s = s * T + mpf(int(a)) / int(b)
        for z, m in zip((0, 1, 2, 4, 16), d): s /= (T - z) ** m
        t += s * v[k]
    return t
