"""(P-d3) D-nested one-soft terms T_D T_C. PREDICTION (SOFT.md 2.3): sum over families, hard photon, ordered soft pair (C photon s1)
of the F2 nested terms (hard SE with Sigma_os) = F2_1(M) x (1/8) x [same for F1 of f2a, f2b], structure by structure, raw.
Rows: Sigma_os rows of the hard photon h (constant x reduced graph), their product with the s2 row, and of the D-soft photon s2 (soft structure of Sigma_os(k2) x reduced graph),
on both sides. W# rows and sharp vertex rows give constant x graphs without h, i.e. two soft photons over the tree: checked to have no F2 nested face (P-d2').
Negative controls: NEG=1 drop the h rows; NEG=2 flip the sign of family e; NEG=3 drop the s2 rows on the F2 side only."""
import random,sys,os
from face_nest import *
from face import Face
from two_soft_test import F21
import multiprocessing as mp_
seed=int(sys.argv[1]) if len(sys.argv)>1 else 51; NEG=os.environ.get('NEG','0'); BARE=os.environ.get('BARE')=='1'   # BARE=1: no rows of the D-soft photon, on both sides
random.seed(seed); d,M=random.randrange(P),random.randrange(P); fs=FaceNest(d,M); print('seed',seed,'NEG',NEG,flush=True)
ORD={'a':[0,1,0,2,1,2],'b':[0,1,0,2,2,1],'c':[0,1,2,0,1,2],'d':[0,1,2,0,2,1],'e':[0,1,1,2,0,2],'f':[0,1,2,1,0,2],'g':[0,1,2,2,0,1],'h':[0,1,1,2,2,0],'i':[0,1,2,1,2,0],'j':[0,1,2,2,1,0]}
def segs(o):
    out=[]; op=set()
    for v in o[:-1]: op^={v}; out.append(tuple(sorted(op)))
    return out
c=fs.I; cv=[0,0,0]
for (a,n),cc in {(0,1):2,(1,1):(d-2)*H%P,(0,0):(P-(d-2)*H)%P}.items():
    for i,x in enumerate(c.J(a,n)): cv[i]=(cv[i]-cc*x)%P
cvec={i:x for i,x in enumerate(cv) if x}
def add(acc,f,mult=None):
    for k,v in f.items():
        for i,x in v.items():
            if mult is None: acc[k][i]=(acc[k][i]+x)%P
            else:
                assert i=='1'
                for j,y in mult.items(): acc[k][j]=(acc[k][j]+x*y)%P
SX=[((P-2)%P,0,1),((P-(d-2)*H)%P,1,1),((d-2)*H%P,0,0)]   # -Sigma_os as soft structures (c,a,n)
def srow(o,sg,R,s2,kind):
    p2=[i for i,v in enumerate(o) if v==s2]; o2=o[:p2[0]]+['I']+o[p2[1]+1:]; sg2=sg[:p2[0]]+sg[p2[1]:]
    R2={k:v for k,v in R.items() if k!=s2}
    # relabel loops so that the reduced graph's photon indices are 0..n-1
    keep=sorted(set(v for v in o2 if v!='I')); mp={v:i for i,v in enumerate(keep)}
    o3=[v if v=='I' else mp[v] for v in o2]; sg3=[tuple(sorted(mp[x] for x in t if x in mp)) for t in sg2]
    return fs.graph(sg3,o3,{mp[k]:v for k,v in R2.items()},kind,extra=SX)
def famrun(fam):
    o=ORD[fam]; sg=segs(o); tot=defaultdict(lambda:defaultdict(int))
    for h in (0,1,2):
        a_,b_=[x for x in (0,1,2) if x!=h]
        for s1,s2 in ((a_,b_),(b_,a_)):
            R={s1:'s1',s2:'s2',h:'h'}; add(tot,fs.graph(sg,o,R))
            pos=[i for i,v in enumerate(o) if v==h]
            if pos[1]==pos[0]+1 and NEG!='1':
                o2=o[:pos[0]]+['I']+o[pos[1]+1:]; sg2=sg[:pos[0]]+sg[pos[1]:]
                add(tot,fs.graph(sg2,o2,{k:v for k,v in R.items() if k!=h}),cvec)
            p2=[i for i,v in enumerate(o) if v==s2]
            if p2[1]==p2[0]+1 and NEG!='3' and not BARE:
                add(tot,srow(o,sg,R,s2,'p'))
                if pos[1]==pos[0]+1 and NEG!='1':   # product row: both self-energies replaced
                    o2=o[:pos[0]]+['I']+o[pos[1]+1:]; sg2=sg[:pos[0]]+sg[pos[1]:]
                    add(tot,srow(o2,sg2,{k:v for k,v in R.items() if k!=h},s2,'p'),cvec)
    if NEG=='2' and fam=='e': tot={k:{i:(-x)%P for i,x in v.items()} for k,v in tot.items()}
    return fam,{k:dict(v) for k,v in tot.items()}
F2=defaultdict(lambda:defaultdict(int))
with mp_.get_context('fork').Pool(10) as pool:
    for fam,tot in pool.map(famrun,list(ORD)):
        for k,v in tot.items():
            for i,x in v.items(): F2[k][i]=(F2[k][i]+x)%P
        print(fam,'raw nonzero nested F2 coefficients:',sum(1 for v in tot.values() for x in v.values() if x),flush=True)
F1=defaultdict(lambda:defaultdict(int))
for o in ([0,1,0,1],[0,1,1,0]):
    for R in ({0:'s1',1:'s2'},{0:'s2',1:'s1'}):
        add(F1,fs.graph(segs(o),o,R,'t'))
        s2=[k for k,v in R.items() if v=='s2'][0]; p2=[i for i,v in enumerate(o) if v==s2]
        if p2[1]==p2[0]+1 and not BARE: add(F1,srow(o,segs(o),R,s2,'t'))
Z=defaultdict(lambda:defaultdict(int))
for o in ([0,1,0,1],[0,1,1,0]):
    for R in ({0:'s1',1:'s2'},{0:'s2',1:'s1'}):
        add(Z,fs.graph(segs(o),o,R,'p'))
        s2=[k for k,v in R.items() if v=='s2'][0]; p2=[i for i,v in enumerate(o) if v==s2]
        if p2[1]==p2[0]+1 and not BARE: add(Z,srow(o,segs(o),R,s2,'p'))
print("P-d2': F2 nested faces of f2a+f2b (both orders), raw nonzero:",sum(1 for v in Z.values() for x in v.values() if x))
print('BARE',BARE,'F1 nested structures (nonzero):',sorted((k,v['1'] if v['1']<P//2 else v['1']-P) for k,v in F1.items() if v.get('1',0)))
Fm={k[0][1]:v for k,v in F21(Face(d,{'h1':M}),M).items()}
bad=0; n=0
for k in set(F1)|set(F2):
    lhs={i:x for i,x in F2.get(k,{}).items() if x}; f1v=F1.get(k,{}).get('1',0); pred={i:f1v*x%P*iv(8)%P for i,x in Fm.items() if f1v}
    if not lhs and not pred: continue
    n+=1
    if any((lhs.get(i,0)-pred.get(i,0))%P for i in set(lhs)|set(pred)): bad+=1; print('  mismatch at',k[:2],'lhs',len(lhs),'pred',len(pred))
    else: print('  match at',k[:2],'masters',len(lhs))
print('P-d3: structures',n,' mismatches',bad)
