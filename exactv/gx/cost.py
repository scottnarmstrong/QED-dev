"""cost of the direct symbolic E[N] per family: labels, derivative nodes, size of the lowest coefficient along the deepest chain on a UV ray (all lines of the largest UV element at weight 1)"""
import sys, time, pickle
from en import *
x = sys.argv[1]; D = pickle.load(open('../gx/fam_%s.pkl' % x, 'rb'))
F = Fam(D['f']); els = D['els']
uv = [k for k in els if els[k][0] == 'UV']; big = max(uv, key=lambda k: len(els[k][1]))
w = list(els[big][2]); u = [0]*9
print(x, 'labels', len(F.T), 'nodes', len(F.nodes), 'max |a|', max(sum(a) for a, _ in F.T), 'ray u_%s' % big, w, flush=True)
E, U0 = F.EN(u, w)
a = max(F.T, key=lambda z: sum(z[0]))[0]
for k, (cf, S_) in enumerate(E.t):
    if F.T[k][0] == a: tgt = S_.A; break
objs = []; o = tgt
while isinstance(o, Sum): objs.append(o); o = o.t[1][1].A
t0 = time.time()
for d_, o in enumerate(objs[::-1]):
    lo = o.lo(0); t1 = time.time(); c = o.co(0, lo)
    print(x, 'depth', d_+1, 'terms of the lowest coefficient', len(c), 'degree', c.total_degree() if c != 0 else None, round(time.time()-t1, 2), 's', flush=True)
    if time.time()-t0 > 100: break
