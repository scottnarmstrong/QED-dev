"""DR split of j2 over the graphs f2a, f2b (d = 4-2e, Richardson), compared with the laptop session's direct d = 4 values.
Per graph: bare F1 - UV letters - soft letters, each letter by Prop. I / its label (values normalized by Gamma(1+e) per loop, F1 = raw/8):
 f2a: 1 = F12a;  A = B = V1 F11;  P = V2a;  PA = PB = V1^2;  C = E = J12 Ha/8;  CA = EB = -4 J12 V1;  D = 16(J211+J121+J112);  DC = DE = 16 J12^2
 f2b: 1 = F12b;  A = -V1 F11 - h1 F11';  P = V2b;  PA = -V1^2;  C - CA = J12 Hb/8;  D - DA = 16 J22 + 32(J31 - J13 J11);  DC - DAC = J12 dc.
V2a, V2b: critical (UV) part of the complete tables tab.json (dump_tab.py; the certificate tables drop scaleless labels and are not usable here) (labels expanded in p to total degree 8, averaged, p^2 = -1), massless electrons, damped photons x^(1-l)/(x+1): own Gamma-function vacuum integrals.
Ha from the f2a label table; Hb, dc from sharp/j2_poly.json (exact in d, laptop code). Read only inputs: plans/scheme/work/asm."""
import sys, os, json, pickle; sys.dont_write_bytecode = True
from fractions import Fraction as Q
from mpmath import mp, mpf, gamma, beta, fsum, fprod, nstr
mp.dps = 34
ASM = 'QED-he6/plans/scheme/work/asm/'; SH = sys.argv[1]
RES = 'QED-he6/plans/scheme/study/residual'
sys.path.insert(0, RES); cwd = os.getcwd(); os.chdir(RES); os.environ.setdefault('QED_ROOT', 'QED-he6/wt/verify')
from tr import tgt
TA, TB = tgt('F2aV0t'), tgt('F2bV0t'); O0, O1 = tgt('F1aV0t'), tgt('F1aV1t'); os.chdir(cwd)
DAT = json.load(open(SH + '/j2_poly.json'))
es, W = pickle.load(open(ASM + 'dr_vals.pkl', 'rb')); W = [[mpf(x) for x in w] for w in W]
def coef(c, d): return sum(mpf(int(v)) * d ** i for i, v in enumerate(c))
def J(a, b, d): return mpf(0) if b <= 0 else gamma(a + b - d / 2) * gamma(d - 2 * a - b) / (gamma(b) * gamma(d - a - b))
rg = lambda x: mpf(0) if x == int(x) and x <= 0 else 1 / gamma(x)
def MM(c, d): return gamma(1 + c - d / 2) ** 2 * gamma(d / 2 - c) * gamma(2 + c - d) / (gamma(d / 2) * gamma(2 + 2 * c - d))
def M0(b, c, d): return gamma(d / 2 - b) * gamma(d / 2 - c) * gamma(b + c - d / 2) * gamma(1 + b + c - d) * rg(b) * rg(c) / gamma(d / 2) if b > 0 and c > 0 else mpf(0)
def pf(p):   # x^-p/(x+1) = s/(x+1) + sum of massless x^-j
    s = (-1) ** (abs(p) % 2)
    return s, ({j: (-1) ** (p - j) for j in range(1, p + 1)} if p > 0 else {-j: (-1) ** (-p - 1 - j) for j in range(-p)})
def vac(p1, p2, c, d):
    s1, m1 = pf(p1); s2, m2 = pf(p2)
    return s1 * s2 * MM(c, d) + s1 * sum(v * M0(b, c, d) for b, v in m2.items()) + s2 * sum(v * M0(b, c, d) for b, v in m1.items())
def dot(i, j):   # K_i.K_j as polynomial in (x1, x2, x12) = (k1^2, k2^2, (k1+k2)^2); i, j in 0, 1, 2 (2 = k1+k2)
    u = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]; h = mpf(1) / 2
    if i == j: return {u[i]: mpf(1)}
    k = 3 - i - j; s = -1 if 2 not in (i, j) else 1      # k1.k2 = (x12-x1-x2)/2 ; k1.k12 = (x1+x12-x2)/2
    return {u[i]: s * h, u[j]: s * h, u[k]: -s * h}
def expand(ls, order, d):
    """order-p^order part of prod_i (x_i - 2 p.K_i)^(-l_i), averaged over p with p^2 = -1; ls = powers for K1, K2, K12.
    returns {(powers of 1/x1, 1/x2, 1/x12): coefficient}"""
    if order == 0: return {tuple(ls): mpf(1)}
    from mpmath import binomial
    from itertools import product
    out = {}
    def mul(a, b):
        r = {}
        for m, x in a.items():
            for n, y in b.items(): k = tuple(p + q for p, q in zip(m, n)); r[k] = r.get(k, 0) + x * y
        return r
    def pairings(v):
        if not v: yield []; return
        for t in range(1, len(v)):
            for r in pairings(v[1:t] + v[t + 1:]): yield [(v[0], v[t])] + r
    norm = mpf(1)
    for t in range(order // 2): norm *= (d + 2 * t)
    for js in product(range(order + 1), repeat=3):
        if sum(js) != order: continue
        c = fprod(binomial(-l, t) * (-2) ** t for l, t in zip(ls, js))
        if c == 0: continue
        v = [i for i, t in enumerate(js) for _ in range(t)]
        for pr in pairings(v):
            q = {(0, 0, 0): mpf(1)}
            for a, b_ in pr: q = mul(q, dot(a, b_))
            for m, x in q.items():
                k = tuple(l + t - y for l, t, y in zip(ls, js, m)); out[k] = out.get(k, 0) + c * x * (-1) ** (order // 2) / norm
    return out
TAB = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'tab.json')))
def full(graph):
    """complete Euclidean table (nothing dropped as scaleless) on (k1, k2, D1, D12, D2), signs included; f2b: line 5 = (k2+p)^2 = D2 - 1"""
    from math import comb
    o = {}
    for l, c in TAB['2' + graph]['T']:
        c = [Q(x) for x in c]; s = (-1) ** (sum(l) % 2)
        for t in range((-l[5] if graph == 'b' else 0) + 1):
            k = (l[0], l[1], l[3], l[4], l[5] if graph == 'a' else -t); f = s * (1 if graph == 'a' else comb(-l[5], t) * (-1) ** (-l[5] - t))
            for i, x in enumerate(c): o.setdefault(k, {}); o[k][i] = o[k].get(i, 0) + f * x
    return {k: [v.get(i, 0) for i in range(max(v) + 1)] for k, v in o.items()}
FT = {g_: full(g_) for g_ in 'ab'}
def fc(c, d): return sum(mpf(Q(v).numerator) / Q(v).denominator * d ** i for i, v in enumerate(c))
def V2(graph, d):
    r = mpf(0); lead = {}
    for l, c in FT[graph].items():
        s = sum(l)
        if s > 4: continue
        for (p1, p2, cc), v in expand((l[2], l[4], l[3]), 2 * (4 - s), d).items():
            r += fc(c, d) * v * vac(l[0] - 1 + p1, l[1] - 1 + p2, cc, d)
        if s == 3: k = (l[0] + l[2], l[1] + l[4], l[3]); lead[k] = lead.get(k, 0) + fc(c, d)
    MINS[graph] = min(sum(l) for l in FT[graph]); LEAD[graph] = max([abs(x) for x in lead.values()] + [mpf(0)]); return r / 8
MINS = {}; LEAD = {}
def B(n, m, q, kind, D, p=1):
    t = p + 2 - D / 2 - n + q; return gamma(t) * (beta(p + m + q + 1 - 2 * t, q + 1) if kind == 'F' else beta(p + m + q + 1, q + 1 - t))
def val(nm, D): return sum(sum(mpf(a) / b * D ** i for i, (a, b) in enumerate(co)) * B(k[0], k[1], k[6], m, D) / 2 for m, k, co in DAT[nm])
rows = {}
def put(k, v): rows.setdefault(k, []).append(v)
for e, w in zip(es, W):
    e = mpf(int(Q(str(e)).numerator)) / int(Q(str(e)).denominator); d = 4 - 2 * e; g = gamma(1 + e)
    one = lambda T: sum(coef(c, d) * (-1) ** (sum(l) % 2) * J(l[0], l[1], d) for l, c in T if l[1] > 0) / g / 8
    F11, F11p = one(O0), one(O1); h1 = -F11; V1 = 2 * (d - 2) / d / e
    gA = gamma(d / 2) * gamma(2 - d / 2) * gamma(4 - d) / g ** 2; gB = gamma(2 - d / 2) ** 2 / g ** 2
    V2tot = (4 * (d ** 2 - 5 * d + 10) * gA + 2 * (d ** 3 - 11 * d ** 2 + 40 * d - 52) * gB) / (d * (d - 2) * (d - 3))
    V2a, V2b = V2('a', d) / g ** 2, V2('b', d) / g ** 2; put('check V2a+V2b-V2', V2a + V2b - V2tot)
    J12, J13, J11 = J(1, 2, d) / g, J(1, 3, d) / g, J(1, 1, d) / g
    Ha = sum(coef(c, d) * (-1) ** (sum(l) % 2) * J(l[1], l[3] + l[4], d) for l, c in TA if 2 * l[0] + l[2] == 4) / g
    Hm = sum(coef(c, d) * (-1) ** (sum(l) % 2) * J(l[0], l[3] + l[2], d) for l, c in TA if 2 * l[1] + l[4] == 4) / g
    put('check Ha mirror', Ha - Hm); Hb, dc = 2 * val('C', d) / g, 2 * val('DC', d) / 8 / g
    put('check C sum rule', 2 * Ha / 8 + 8 * V1 + Hb / 8 + 4 * (F11 - V1))
    put('check nested f2b', dc - (16 * J12 + 32 * (-J12 + 1 / (1 - 2 * e))))
    J22, J31, J121, J112, J211 = w[6:]
    a = {'1': w[0] / 8, 'A+B': -2 * V1 * F11, 'P': -V2a, 'PA+PB': 2 * V1 ** 2, 'C+E': -2 * J12 * Ha / 8, 'CA+EB': -8 * J12 * V1, 'D': -16 * (J211 + J121 + J112), 'DC+DE': 32 * J12 ** 2}
    b = {'1': w[1] / 8, 'A': V1 * F11 + h1 * F11p, 'P': -V2b, 'PA': -V1 ** 2, 'C-CA': -J12 * Hb / 8, 'D-DA': -16 * J22 - 32 * (J31 - J13 * J11), 'DC-DAC': J12 * dc}
    A_, B_ = sum(a.values()), sum(b.values()); put('f2a', A_); put('f2b', B_); put('sum', A_ + B_)
    put('ctl f2a without CA+EB', (A_ - a['CA+EB']) * e ** 2); put('ctl f2b, mass row sign', (B_ - 2 * h1 * F11p) * e ** 2)
ef = [mpf(int(Q(str(e)).numerator)) / int(Q(str(e)).denominator) for e in es]; n = len(ef)
ex = lambda v, m=n: fsum(v[i] * fprod(ef[j] / (ef[j] - ef[i]) for j in range(m) if j != i) for i in range(m))
print('least label sum (4 = critical without expansion):', MINS, ' degree +2 part (must be 0):', {k: nstr(v, 3) for k, v in LEAD.items()})
tgtv = {'f2a': '-24.9410827(3)', 'f2b': '69.942296743(4)', 'sum': '45.0012140699'}
for k, v in rows.items():
    if k.startswith('check'): print(k, 'max', nstr(max(abs(x) for x in v), 5))
    else: print(k, nstr(ex(v), 14), ' (one point fewer)', nstr(ex(v, n - 1), 14), ' at eps1:', nstr(v[0], 10), ' laptop:' if k in tgtv else '(times eps^2)', tgtv.get(k, ''))
from mpmath import pslq, pi, zeta, log
for k in ('f2a', 'f2b', 'sum'):
    v = ex(rows[k]); print(k, 'digits', nstr(v, 22), 'spread', nstr(abs(v - ex(rows[k], n - 1)), 3), 'pslq [v,1,pi^2,zeta3,pi^2 ln2,pi^4]:', pslq([v, 1, pi ** 2, zeta(3), pi ** 2 * log(2), pi ** 4], maxcoeff=5000, maxsteps=100000, tol=mpf(10) ** -18))
