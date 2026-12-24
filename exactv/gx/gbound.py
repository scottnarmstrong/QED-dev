"""proved lower bounds of single pieces on all rays of a family; a ray is settled exactly when every non-flat piece has bound >= 1"""
import sys, time, json
from gpieces import *
x = sys.argv[1]; G = Family(x); ch = sys.argv[2] if len(sys.argv) > 2 else '0/1'; ci, cn = map(int, ch.split('/'))
RY = [tuple(map(int, l.split())) for l in open('../../fans/rays/%s.txt' % x)]
res = {}; t0 = time.time()
import glob,os,re
done_ = set()
for f_ in glob.glob(GX+'/log/gb_%s_*.txt' % x):
    for l in open(f_):
        m_ = re.match(r'(\(.*?\)) min bound', l)
        if m_: done_.add(eval(m_[1]))
RY = [r for r in RY if r not in done_] if os.environ.get('SKIPDONE') else RY
for k, wr in enumerate(RY):
    if k % cn != ci: continue
    w = [0]*9
    for l, z in zip(G.L, wr): w[l] = z
    rr = {}
    for F in G.forests:
        reset(); b, lO = piece_bounds(G, F, w)
        rr[''.join(F) or '1'] = [(p, int(z)) for p, z in b]
    mn = min((int(z) for v in rr.values() for _, z in v), default=None)
    res[str(wr)] = dict(bounds=rr, min=mn)
    print(wr, 'min bound', mn, {k: [z for _, z in v] for k, v in rr.items()}, round(time.time()-t0, 1), 's', flush=True)
json.dump(res, open(GX+'/log/bound_%s_%d_%d.json' % (x, ci, cn), 'w'))
