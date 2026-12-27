# the quotient (derivatives of G)/(pole parts) for the independent masters; pivots for several orders of the functions
import sys, pickle
from modp import *
G, ND, PREC, EL = pickle.load(open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'reduced.pkl'), 'rb'))
Dl = [{m: {b: x[j] for b, x in r.items() if j in x} for m, r in ND.items()} for j in range(3)]
CT = {'1': 0, 'w.1': 1, 's.1': 2, 'Lg': 3, 'Bt': 4, 'w.Lg': 5, 'w.Bt': 6, 's.Lg': 7, 's.Bt': 8, 'V': 9, 'S212': 10, 'M8': 11}
num = lambda m: 20 + int(m[1:]) if m[0] == 'b' else CT[m]
class Quot:
    def __init__(s, n=90, p=P, np_=40):
        s.M = Mod(p, (G, Dl)); s.p = p; s.G = s.M.rows(s.M.g, n); s.Q = sum([s.M.rows(s.M.shift(s.M.g, j), np_) for j in (1, 2)], []); s.keys = s.M.keys
    def rr(s, O, T):
        f = lambda L: nmod_mat(len(L), len(O), [x for a in L for x in a], s.p).rref()
        q = ev(s.Q, O, T, s.p); g = ev(s.G, O, T, s.p); m, r = f(q); mp = m.tolist()[:r]; m, r = f(mp + g); ma = m.tolist()[:r]
        pv = lambda M: [next(j for j, x in enumerate(a) if int(x)) for a in M]
        return mp, pv(mp), ma, pv(ma)
if __name__ == '__main__':
    U = Quot(); print('reach', len(U.keys), U.M.dD, U.M.dg)
    for nm, key in (('master top, level high', lambda x: (-num(x[0]), -x[1])), ('level high', lambda x: (-x[1], -num(x[0]))), ('level low', lambda x: (x[1], -num(x[0]))), ('master top, level low', lambda x: (-num(x[0]), x[1]))):
        O = sorted(U.keys, key=key); mp, pp, ma, pa = U.rr(O, 987654321); new = [j for j in pa if j not in pp]
        print(nm, 'P', len(pp), 'n', len(new)); f = lambda js: ' '.join('%s:%d' % O[j] for j in js); print('  P', f(pp)); print('  F', f(new)); print('  entries', [sum(1 for x in a if int(x)) for a, j in zip(ma, pa) if j in new])
