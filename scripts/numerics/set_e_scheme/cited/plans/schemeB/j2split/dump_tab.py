"""Full (nothing dropped as scaleless) kind-t label tables of f1, f2a, f2b from sharp/objs.py -> tab.json. Run in the sharp folder."""
import json, sys
out = sys.argv[1]; sys.argv = sys.argv[:1]
from objs import *
r = {}
for x in ('1', '2a', '2b'):
    V, m2 = geo(x); T = numer('t', tokens(x), V, m2)
    r[x] = dict(V=[list(map(str, v)) for v in V], m2=[str(m) for m in m2], T=[[list(l), [str(z) for z in c]] for l, c in T])
    print(x, 'V', V, 'm2', m2, 'labels', len(T), 'index ranges', [(min(l[i] for l, _ in T), max(l[i] for l, _ in T)) for i in range(len(T[0][0]))])
json.dump(r, open(out, 'w'))
