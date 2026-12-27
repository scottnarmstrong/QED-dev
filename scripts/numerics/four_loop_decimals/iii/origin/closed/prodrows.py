# b_i - (its expression by the masters of the counterterms) = 0 as rows; all orders e^-k with k <= 2
import pickle
from flint import fmpq, fmpq_poly
from ratfun import *
from exact import ratE, P_, E, ID, NO
X = lambda sym, f: E(0, [{sym: f}] + [{}] * NO)
T_ = RF(fmpq_poly([0, 1])); TI = RF(fmpq_poly([1]), (1, 0, 0, 0, 0))
def inv_lin(a, b):
    """1/(a + e b), a, b in Q[T], a a product of the factors of ratfun; here a = -2"""
    c = [q(1 / a)]
    for k in range(NO): c.append(c[-1] * b * (-1 / a))
    return E(0, [{ID: x} for x in c])
def rel(raw=False):
    ep = lambda *c: ratE(P_(*c), P_(1)); Bt, Lg, V, S2 = ('1', 'Bt'), ('1', 'Lg'), ('1', 'V'), ('1', 'S212')
    S3 = lambda m: X(('w', m), q(fmpq(-1, 2))) + E(1, X(('s', m), q(1)).c)          # S3 times m
    r = {}
    r[6] = S3('1').scale(q(fmpq(-1, 2)))
    num = E(0, [{V: RF(fmpq_poly([-4, 2])), Lg: q(16)}, {V: RF(fmpq_poly([0, -1]))}] + [{}] * NO)
    r[8] = (num * inv_lin(fmpq(-2), RF(fmpq_poly([-2, 1])))).scale(q(fmpq(-1, 2)))
    r[9] = X(S2, q(fmpq(-1, 2)))
    r[10] = ratE(P_(-4), P_(2, 1), Bt)
    r[22] = S3('Bt').scale(q(-2))
    J = lambda c: E(0, [{k: x for k, x in (((c, 'Bt'), RF(fmpq_poly([-4, 2]), (1,0,0,0,0))), ((c, 'Lg'), RF(fmpq_poly([-8]), (1,0,0,0,0))))}] + [{}] * NO)
    r[26] = J('w').scale(q(fmpq(-1, 2))) + E(1, J('s').c)
    if raw: return {'b%d' % i: x for i, x in r.items()}
    out = {}
    for i, x in r.items():
        for k in range(3): # e^-k b_i
            row = {('b%d' % i, k): q(-1)}
            for o, c in enumerate(x.c):
                for z, f in c.items():
                    if k - x.v - o >= 0: row = radd(row, {(z[1] if z[0] == '1' else z[0] + '.' + z[1], k - x.v - o): f})
            out[i, k] = row
    return out
def exact_products():
    o = {}
    for m, x in rel(True).items():
        c = {}
        for j, r in enumerate(x.c):
            for z, f in r.items(): c.setdefault(z[1] if z[0] == '1' else z[0] + '.' + z[1], {})[x.v + j] = f
        o[m] = c
    return o
if __name__ == '__main__':
    import sys, numval
    R = rel(); g, D = pickle.load(open('exact.pkl', 'rb'))
    for T, v, G in numval.load(sys.argv[1]):
        print('T =', T, 'products, largest error', max(float(abs(numval.val(r, T, v))) for r in R.values()), ' G exact row - G of gt:', float(numval.val(g, T, v) - G[0]),
              'poles', [float(numval.val({(m, k - j): x for (m, k), x in g.items() if k >= j}, T, v)) for j in (1, 2, 3)])
