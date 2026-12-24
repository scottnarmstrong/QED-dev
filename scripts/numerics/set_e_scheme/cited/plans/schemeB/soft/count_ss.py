"""How many of the '32 structures' of ss_test (P-d1) are nonzero; values on the F1 side against the eikonal prediction 16*8=128 per mu position."""
import random,sys
seed=int(sys.argv[1]) if len(sys.argv)>1 else 41
from face_ss import *
from face_nest import FaceNest
random.seed(seed); d,M=random.randrange(P),random.randrange(P); fs=FaceSS(d,M)
def segs(o):
    out=[]; op=set()
    for v in o[:-1]: op^={v}; out.append(tuple(sorted(op)))
    return out
F1=defaultdict(int)
for nm,o in (('f2a',[0,1,0,1]),('f2b',[0,1,1,0])):
    for R in ({0:'s1',1:'s2'},{0:'s2',1:'s1'}):
        r=fs.graph(segs(o),o,R,'t')
        for k,v in r.items():
            x=v.get('1',0)%P
            if x: print(nm,R,k,x); F1[k]=(F1[k]+x)%P
print('nonzero F1 two-soft structures in the sum:',sum(1 for v in F1.values() if v))
import pickle,os
fn='QED-he6/plans/schemeB/soft/ss_test_%d.pkl'%seed
if os.path.exists(fn):
    per=pickle.load(open(fn,'rb'))['per']; T=defaultdict(lambda:defaultdict(int))
    for fam,t in per.items():
        nz=[k for k,v in t.items() if any(x%P for x in v.values())]
        if nz: print(fam,'nonzero F2 structures',sorted(nz))
        for k,v in t.items():
            for i,x in v.items(): T[k][i]=(T[k][i]+x)%P
    print('keys',len(T),' nonzero F2 structures in the sum:',sum(1 for v in T.values() if any(v.values())))
