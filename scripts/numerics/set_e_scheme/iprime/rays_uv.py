"""UV rays, one term at a time: every soft term of f3b, f3g, f3h, f3i (writers' exact terms, = Lean definitions) at d = 4.
Ray: alpha_l = c_l s^{w_l}, w in {0,1,2}^lines, not 0, s -> 0.  margin = slope of |term| + sum w  [measure], and + sum over photons w
[Pauli-Villars weight reg(a) ~ a (Lambda^2-lambda^2)].  Convergence at fixed regulators needs margin_reg > 0 on every ray.
Large electron parameters are suppressed by exp(-Phi), large photon parameters by exp(-lambda^2 a): not tested here.   usage: rays_uv.py family"""
import sys, itertools, random, math, os
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
fam = sys.argv[1]; P = 'QED-he6/plans/f3%sdef' % fam; os.chdir(P); sys.path.insert(0, P); argv = sys.argv; sys.argv = ['x']
import mpmath as mp; mp.mp.dps = 60
lg = lambda x: mp.log(abs(x), 2)
f = lambda q: mp.mpf(int(q.numerator)) / int(q.denominator) if hasattr(q, 'numerator') else mp.mpf(int(q.p)) / int(q.q)
if fam == 'b':
    from dens import *
    from flint import arb, fmpq, ctx as FC
    FC.prec = 300; L = 7; NMS = [(c, A) for c, A in KEYS]; name = lambda k: nm(*k); soft = lambda k: 'D' in k[0] or 'E' in k[0]
    def value(k, a): return mp.mpf(val(k[0], k[1], [fmpq(x.numerator, x.denominator) for x in a], fmpq(4)).mid().str(50, radius=False))
elif fam == 'h':
    from val import *; setup(); mp.mp.dps = 60; L = 6; NMS = list(ob); name = str; soft = lambda k: any(c in k for c in 'CDE')
    def value(k, a): return dens_(Fr(4), a, [k])
elif fam == 'i':
    from dens import *; L = 7; NMS = FOR; name = lambda k: k[0] + ('C' if k[1] else ''); soft = lambda k: k[1] == 1
    for k_ in list(DER): DER[k_] = {m: c for m, c in DER[k_].items() if not (m[0] or m[3] or m[4] or m[5])}   # these variables are 0 at the soft point (soft0)
    def value(k, a): return term(k[0], k[1], Fr(4), a)
elif fam == 'g':
    from dens import *; mp.mp.dps = 60; L = 7; NMS = XS; name = str; soft = lambda k: 'd' in k
    def value(k, a): return mpterm(k, a, 4)
random.seed(11); C = [Fr(random.randrange(20, 90), random.randrange(20, 90)) for _ in range(L)]
W = [w for w in itertools.product((0, 1, 2), repeat=L) if any(w) and math.gcd(*w) == 1]
def job(w):
    out = {}
    for k in NMS:
        if not soft(k): continue
        v = []
        for n in (60, 61): v.append(value(k, [c / Fr(2) ** (n * x) for c, x in zip(C, w)]))
        if v[0] == 0 and v[1] == 0: continue
        out[name(k)] = lg(v[0]) - lg(v[1])
    return w, out
if __name__ == '__main__':
    import multiprocessing as MP
    mn = {}; bad = 0
    with MP.get_context('fork').Pool(8) as p:
        for w, o in p.imap_unordered(job, W, 16):
            for k, sl in o.items():
                r = int(mp.nint(sl)); bad = max(bad, abs(sl - r)); m0 = r + sum(w); m1 = m0 + sum(w[:3])
                for tag, m in (('no reg', m0), ('reg', m1)):
                    q = mn.setdefault((k, tag), [m, []])
                    if m < q[0]: q[0] = m; q[1] = []
                    if m == q[0]: q[1].append(w)
    print('family f3' + fam, 'rays', len(W), 'max rounding of slope', mp.nstr(bad, 3))
    for (k, tag), (m, l) in sorted(mn.items()): print(f'  {k:5} {tag:7} least margin {m}', 'on', len(l), 'rays, e.g.', min(l, key=sum))
