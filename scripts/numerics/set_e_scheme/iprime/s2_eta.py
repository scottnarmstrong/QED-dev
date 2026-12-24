"""S2 = 8B - 16(J1 U2 + U1 J2) with cut-off a_i > eta, d = 4, l = 0.7, L = 3 (coarser and faster than labels_eta.py: x1 = r s etc. not used, float32 blocks)."""
import sys, numpy as np, math, multiprocessing as MP
l2, L2 = .49, 9.0; reg = lambda a: np.exp(-l2 * a) - np.exp(-L2 * a)
h = float(sys.argv[1]); hx = float(sys.argv[2])
A = np.exp(np.arange(-15.2, 4.6, h)); X = np.exp(np.arange(-22, 5.6, hx))
def lab(n):
    use = [i for i in range(3) if n[i]]; G = np.meshgrid(*[X if i in use else np.zeros(1) for i in range(3)], indexing='ij'); G = [g.ravel() for g in G]
    pre = np.ones_like(G[0])
    for i in use: pre = pre * G[i] ** n[i] / math.gamma(n[i]) * hx
    keep = pre > 1e-26; x1, x2, x3 = (g[keep] for g in G); pre = pre[keep]; r = np.zeros((len(A), len(A))); b = np.zeros_like(r)
    q = x1 * x2 + x1 * x3 + x2 * x3; h1 = x1 + x3; h2 = x2 + x3
    for i, a in enumerate(A):
        for j, c in enumerate(A):
            U = a * c + a * h2 + c * h1 + q; P = (h1 * h1 * (c + h2) - 2 * h1 * h2 * x3 + h2 * h2 * (a + h1)) / U
            v = pre / U ** 2 * np.exp(-P); r[i, j] = v.sum()
    return r
if __name__ == '__main__':
    with MP.get_context('fork').Pool(6) as p: R = dict(zip('211 112 121 301 310 202'.split(), p.map(lab, [(2, 1, 1), (1, 1, 2), (1, 2, 1), (3, 0, 1), (3, 1, 0), (2, 0, 2)], 1)))
    b = np.exp(np.arange(-40, 6, .05)); J = np.array([(b * b / (a + b) ** 2 * np.exp(-b * b / (a + b))).sum() * .05 for a in A]); Uu = np.array([(b ** 3 / (a + b) ** 3 * np.exp(-b * b / (a + b))).sum() * .05 for a in A])
    p31 = np.array([(b ** 3 / 2 / (a + b) ** 2 * np.exp(-b * b / (a + b))).sum() * .05 for a in A]); p11 = np.array([(b / (a + b) ** 2 * np.exp(-b * b / (a + b))).sum() * .05 for a in A])
    print('grid', len(A), len(X), ' check [3,1,0] = J13 J11: max rel', '%.1e' % np.max(np.abs(R['310'] / np.outer(p31, p11) - 1)), ' [1,2,1] = [2,1,1]^T:', '%.1e' % np.max(np.abs(R['121'] / R['211'].T - 1)))
    w = np.outer(A * reg(A), A * reg(A)) * h * h; hp = R['301'] - R['310']
    B = 2 * (R['211'] + R['112'] + R['121']) + 2 * (hp + hp.T) + R['202'] + R['202'].T
    S2 = 8 * B - 16 * (np.outer(J, Uu) + np.outer(Uu, J)); cuts = [1e-1, 1e-2, 1e-3, 1e-4, 1e-5, 1e-6]
    f = lambda r: ['%.5f' % (r * w)[np.ix_(A > c, A > c)].sum() for c in cuts]
    print('eta', cuts)
    for k in R: print(' [%s]' % ','.join(k), f(R[k]))
    print(' J1 U2', f(np.outer(J, Uu))); print(' S2   ', f(S2), ' int |S2 density|: %.5f' % (np.abs(S2) * w).sum()); print(' S1^2 ', f(16 * np.outer(J, J)))
    bg = np.outer(A * np.exp(-l2 * A), A * np.exp(-l2 * A)) * h * h; g = lambda r: ['%.4f' % (r * bg)[np.ix_(A > c, A > c)].sum() for c in cuts]
    print('without Pauli-Villars (Lambda = infinity), weight e^{-l^2 a}:')
    for k in R: print(' [%s]' % ','.join(k), g(R[k]))
    print(' h pair', g(hp)); print(' S2', g(S2))
