import k12_unit as K
from flint import fmpq
from mpmath import mpf, fsum, fprod, nstr
import multiprocessing as MP
full = list(K.terms)
def run(args):
    e, sel = args
    K.terms = [full[i] for i in sel]
    return K.val(e)
if __name__ == '__main__':
    es = [fmpq(k, 1024) for k in range(1, 9)]; ef = [mpf(int(e.p)) / int(e.q) for e in es]
    for name, sel in (('delta', [0, 1, 2]), ('minus T_C1 (-p.k2[2,2,0])', [3, 4])):
        with MP.get_context('fork').Pool(8) as p: W = p.map(run, [(e, sel) for e in es])
        # fit W = a/e^2 + b/e + c + ... : Richardson on e^2 W
        n = len(es)
        ex = lambda V, m: fsum(V[i] * fprod(ef[j] / (ef[j] - ef[i]) for j in range(m) if j != i) for i in range(m))
        a = ex([w * e ** 2 for w, e in zip(W, ef)], n)
        b = ex([(w - a / e ** 2) * e for w, e in zip(W, ef)], n - 1)
        c = ex([(w - a / e ** 2 - b / e) for w, e in zip(W, ef)], n - 2)
        print(name, 'eps^-2:', nstr(a, 10), 'eps^-1:', nstr(b, 10), 'eps^0:', nstr(c, 10))
