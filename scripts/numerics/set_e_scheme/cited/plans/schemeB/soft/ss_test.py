"""(d1) two-soft faces. PREDICTIONS (written before the run, see SOFT.md):
 P-d0: F1 one-soft face of the tree = 8 x 4 sigma (S1 x tree; tree F1 trace = 8).
 P-d1: sum over the ten families, the three choices of hard photon and both orders of the soft photons, of the bare F2 two-soft
       faces (hard self-energy with Sigma_os when the hard photon forms one) = F2_1(M) x (1/8) x [same sum of the F1 two-soft faces of
       f2a, f2b (no hard loop)], structure by structure, raw.
 P-d2: the F2 two-soft faces of f2a, f2b (two soft photons over the tree) vanish (needed for the sharp UV terms)."""
import random,sys
from face_ss import *
from face import Face
from two_soft_test import F21,reduce_soft
seed=int(sys.argv[1]) if len(sys.argv)>1 else 41
random.seed(seed); d,M=random.randrange(P),random.randrange(P); fs=FaceSS(d,M); print('seed',seed)
f1=Face(d,{'h1':M}); T1=f1.graph([(0,)],[0,0],{0:'s'},'t'); print('P-d0: F1 tree soft face reduced',reduce_soft(T1,d),' expected 32 ->',32%P)
ORD={'a':[0,1,0,2,1,2],'b':[0,1,0,2,2,1],'c':[0,1,2,0,1,2],'d':[0,1,2,0,2,1],'e':[0,1,1,2,0,2],'f':[0,1,2,1,0,2],'g':[0,1,2,2,0,1],'h':[0,1,1,2,2,0],'i':[0,1,2,1,2,0],'j':[0,1,2,2,1,0]}
def segs(o):
    """letters between consecutive vertices: photons open so far"""
    out=[]; openp=set()
    for v in o[:-1]:
        openp^={v}; out.append(tuple(sorted(openp)))
    return out
F2=defaultdict(lambda:defaultdict(int)); c=fs.sig(); cvec={i:x for i,x in enumerate(c) if x}
def add(acc,f,mult=None):
    for k,v in f.items():
        for i,x in v.items():
            if mult is None: acc[k][i]=(acc[k][i]+x)%P
            else:
                assert i=='1'
                for j,y in mult.items():   # reduced graph has no hard loop: master j of the mass constant
                    acc[k][j]=(acc[k][j]+x*y)%P
per={}
import multiprocessing as mp_, pickle
def famrun(fam):
    o=ORD[fam]
    sg=segs(o); tot=defaultdict(lambda:defaultdict(int))
    for h in (0,1,2):
        s1,s2=[x for x in (0,1,2) if x!=h]
        for R in ({s1:'s1',s2:'s2',h:'h'},{s1:'s2',s2:'s1',h:'h'}):
            add(tot,fs.graph(sg,o,R))
            pos=[i for i,v in enumerate(o) if v==h]
            if pos[1]==pos[0]+1:   # hard photon forms a self-energy: true mass insertion
                o2=o[:pos[0]]+['I']+o[pos[1]+1:]; sg2=sg[:pos[0]]+sg[pos[1]:]
                R2={k:v for k,v in R.items() if k!=h}
                add(tot,fs.graph(sg2,o2,R2),cvec)
    return fam,{k:dict(v) for k,v in tot.items()}
with mp_.get_context('fork').Pool(10) as pool:
    for fam,tot in pool.map(famrun,list(ORD)):
        per[fam]=tot
        for k,v in tot.items():
            for i,x in v.items(): F2[k][i]=(F2[k][i]+x)%P
        print(fam,'raw nonzero F2 two-soft coefficients:',sum(1 for v in tot.values() for x in v.values() if x),flush=True)
pickle.dump({'per':per},open('QED-he6/plans/schemeB/soft/ss_test_%d.pkl'%seed,'wb'))
F1=defaultdict(lambda:defaultdict(int)); Z2=defaultdict(lambda:defaultdict(int))
for o in ([0,1,0,1],[0,1,1,0]):
    for R in ({0:'s1',1:'s2'},{0:'s2',1:'s1'}):
        add(F1,fs.graph(segs(o),o,R,'t')); add(Z2,fs.graph(segs(o),o,R,'p'))
print('P-d2: F2 two-soft faces of f2a+f2b, raw nonzero:',sum(1 for v in Z2.values() for x in v.values() if x))
Fv=F21(f1,M); Fm={k[0][1]:v for k,v in Fv.items()}
# compare: F2[k] (master vectors; mass terms give pairs (i,j) = products, convert via One: products not reducible -> keep separately)
bad=0; tot_k=0
for k in set(F1)|set(F2):
    lhs=F2.get(k,{}); f1v=F1.get(k,{}).get('1',0)
    pred={i:f1v*x%P*iv(8)%P for i,x in Fm.items()}
    keys=set(lhs)|set(pred); tot_k+=1
    if any((lhs.get(i,0)-pred.get(i,0))%P for i in keys): bad+=1; print('  mismatch at',k,{i:lhs.get(i,0) for i in keys if lhs.get(i,0)},'pred',pred) if bad<4 else None
print('P-d1: structures',tot_k,' mismatches',bad)
