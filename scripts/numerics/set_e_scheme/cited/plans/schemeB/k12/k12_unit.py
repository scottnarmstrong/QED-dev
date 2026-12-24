"""Per unit coefficient: DR value of the literal-H3-0 extra T_D term 2k1.k2[3,1,1] = [3,1,0]-[2,1,1]-[3,0,1]
minus its T_C letters (T_C1 = +(p.k2)[2,2,0], T_C2 = 0), Euclidean label units (measure d^dk/pi^{d/2}, p^2=-1:
the transverse average of 2k1.k2 gives 2(p.k1)(p.k2)/p^2, and p^2=-1 fixes the sign).
X = [3,1,0] - [2,1,1] - [3,0,1] - (p.k2)[2,2,0],  p.k2 = (K2 - D2)/2.  Finite at d = 4; DR at eps = k/1024, Richardson."""
import sys; sys.path.insert(0, 'QED-he6/plans/schemeB/ctdr')
from ibp import Family
from flint import fmpq
from mpmath import mp, mpf, gamma, quad, fsum, fprod, nstr
mp.dps = 34
def J1(a, b, d): return gamma(a + b - d / 2) * gamma(d - 2 * a - b) / (gamma(b) * gamma(d - a - b))
def G1(d): return gamma(d / 2 - 1) ** 2 * gamma(2 - d / 2) / gamma(d - 2)
def F221(d):   # Euclid D1^2 D12^2 D2 (as plans/scheme/work/asm/j2_dr.py)
    def f(x, y):
        a2 = x * (1 - y); a3 = x * y; a4 = 1 - x; U = a2 * a3 + a2 * a4 + a3 * a4; P = (a2 + a3) * (a3 + a4) * (a2 + a4) / U
        return x * a2 * a3 * U ** (-d / 2) * P ** (d - 5)
    return gamma(5 - d) * quad(f, [0, 0.5, 1], [0, 0.5, 1])
terms = [((1, 1, 3, 1, 0), 1), ((1, 1, 2, 1, 1), -1), ((1, 1, 3, 0, 1), -1), ((1, 0, 2, 2, 0), fmpq(-1, 2)), ((1, 1, 2, 1, 0), fmpq(1, 2))]
def val(e):
    d = 4 - 2 * e; D = mpf(int(d.p)) / int(d.q)
    f2 = Family(2, [[1, 0, 0], [0, 1, 0], [-1, 0, 1], [0, -1, 1], [-1, -1, 1]], [0, 0, 1, 1, 1], d)
    tg = [t for t, _ in terms] + [(0, 0, 2, 1, 2)]
    r, _, _ = f2.reduce(tg, 2, 2)
    fold = lambda m: (0, 0, 1, 1, 0) if m in ((0, 0, 1, 0, 1), (0, 0, 0, 1, 1)) else m
    T2 = gamma(1 - D / 2) ** 2; Sm00 = -G1(D) * J1(2 - D / 2, 1, D)      # Kira values
    def comb(idx):
        out = {}
        for m, c in r.get(idx, {}).items():
            out[fold(m)] = out.get(fold(m), 0) + mpf(int(c.p)) / int(c.q)
        return out
    c221 = comb((0, 0, 2, 1, 2)); assert set(c221) <= {(0, 0, 1, 1, 0), (0, 0, 1, 1, 1)}, c221
    Smmm = (-F221(D) - c221.get((0, 0, 1, 1, 0), 0) * T2) / c221[(0, 0, 1, 1, 1)]
    M = {(0, 0, 1, 1, 0): T2, (1, 1, 0, 0, 1): Sm00, (0, 0, 1, 1, 1): Smmm}
    tot = mpf(0)
    for idx, c in terms:
        cc = comb(idx); assert set(cc) <= set(M), cc
        kira = fsum(v * M[m] for m, v in cc.items())
        tot += mpf(int(fmpq(c).p)) / int(fmpq(c).q) * (-1) ** sum(idx) * kira
    return tot / gamma(1 + D * 0 + (4 - D) / 2) ** 2
if __name__ == '__main__':
    import multiprocessing as MP
    es = [fmpq(k, 1024) for k in range(1, 9)]
    with MP.get_context('fork').Pool(8) as p: W = p.map(val, es)
    ef = [mpf(int(e.p)) / int(e.q) for e in es]; n = len(es)
    ex = lambda m: fsum(W[i] * fprod(ef[j] / (ef[j] - ef[i]) for j in range(m) if j != i) for i in range(m))
    print('values', [nstr(w, 12) for w in W]); print('X(4) per unit, Euclid label units:', nstr(ex(n), 15), ' (one point fewer)', nstr(ex(n - 1), 15))
