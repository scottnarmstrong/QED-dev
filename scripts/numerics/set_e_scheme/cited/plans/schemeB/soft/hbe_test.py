"""Three loops: one-soft faces of f3h (C2), f3b (E), f3e (E), bare + true on-shell mass insertions (no sharp parts),
hard photons with Laplace masses M1, M2 (pointwise in their parameters), symmetrised over M1<->M2. DR-reduced soft structures."""
import random,sys,time,os
from face import *
from two_soft_test import reduce_soft,F21
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
d=random.randrange(P); M1,M2=random.randrange(P),random.randrange(P)
def neg(v): return {k:(P-x)%P for k,x in v.items()}
def run(Ma,Mb):
    fc=Face(d,{'h1':Ma,'h2':Mb}); cA=neg(fc.sigma1(Ma)); cB=neg(fc.sigma1(Mb)); out={}
    # f3h: soft 0, SE photon 1 (h1, mass Ma), SE photon 2 (h2, mass Mb)
    out['h bare']=fc.graph([(0,),(0,1),(0,),(0,2),(0,)],[0,1,1,2,2,0],{0:'s',1:'h1',2:'h2'})
    out['h A->I']=scale(fc.graph([(0,),(0,),(0,2),(0,)],[0,'I',2,2,0],{0:'s',2:'h2'}),cA)
    out['h B->I']=scale(fc.graph([(0,),(0,1),(0,),(0,)],[0,1,1,'I',0],{0:'s',1:'h1'}),cB)
    out['h AB->I']=scale(fc.graph([(0,),(0,),(0,)],[0,'I','I',0],{0:'s'}),vmul(cA,cB))
    # f3b: soft photon 1; photon 0 vertex block (h1, Ma); photon 2 SE/F2 block (h2, Mb)
    out['b bare']=fc.graph([(0,),(0,1),(1,),(1,2),(1,)],[0,1,0,2,2,1],{1:'s',0:'h1',2:'h2'})
    out['b A->I']=scale(fc.graph([(0,),(0,1),(1,),(1,)],[0,1,0,'I',1],{1:'s',0:'h1'}),cB)
    # f3e: soft photon 0; photon 1 SE/F2 block (h2, Mb); photon 2 vertex block (h1, Ma)
    out['e bare']=fc.graph([(0,),(0,1),(0,),(0,2),(2,)],[0,1,1,2,0,2],{0:'s',1:'h2',2:'h1'})
    if os.environ.get('NEG')!='1': out['e A->I']=scale(fc.graph([(0,),(0,),(0,2),(2,)],[0,'I',2,0,2],{0:'s',2:'h1'}),cB)
    return out
t=time.time(); A=run(M1,M2); B=run(M2,M1); print('computed %.0fs'%(time.time()-t))
tot=defaultdict(lambda:defaultdict(int)); fam=defaultdict(lambda:defaultdict(lambda:defaultdict(int)))
for X_ in (A,B):
    for k,v in X_.items(): vadd(tot,v); vadd(fam[k[0]],v)
fc=Face(d,{'h1':M1,'h2':M2}); F1v,F2v=F21(fc,M1),F21(fc,M2)
for k in A: print(k,'orders',sorted({o for (o,a,n) in A[k]}))
for f in 'hbe':
    print('family',f,'log face, reduced, #keys:',len(reduce_soft(fam[f],d)),' power faces nonzero:',[o for o in (-1,-2,-3) if reduce_soft(fam[f],d,o)])
for o in (0,-1,-2,-3):
    T=reduce_soft(tot,d,o); print('TOTAL order',o,': reduced', 'ZERO' if not T else T)
# raw (unreduced) structures of the total at the log face
raw={k:{l:x for l,x in v.items() if x} for k,v in tot.items()}; raw={k:v for k,v in raw.items() if v}
print('raw nonzero structures of total:',sorted(raw))
# unsymmetrised
totA=defaultdict(lambda:defaultdict(int))
for k,v in A.items(): vadd(totA,v)
print('unsymmetrised total zero (raw):',not any(x for v in totA.values() for x in v.values()))
b_=defaultdict(lambda:defaultdict(int)); e_=defaultdict(lambda:defaultdict(int)); vadd(b_,A['b bare']);vadd(b_,A['b A->I']);vadd(e_,A['e bare']);vadd(e_,A['e A->I'])
print('b E == e E (reduced, same mass roles):',reduce_soft(b_,d)==reduce_soft(e_,d))
# own check of SETE-MARGINS-D: h group vs F2_1 x (C2 face of F1[f2b]); b group vs F2_1 x (C face of F1[f2a])
def f1faces(M):
    fc=Face(d,{'h1':M}); c=neg(fc.sigma1(M))
    C2=defaultdict(lambda:defaultdict(int)); vadd(C2,fc.graph([(0,),(0,1),(0,)],[0,1,1,0],{0:'s',1:'h1'},'t')); vadd(C2,scale(fc.graph([(0,),(0,)],[0,'I',0],{0:'s'},'t'),c))
    Ca=fc.graph([(0,),(0,1),(1,)],[0,1,0,1],{0:'s',1:'h1'},'t')
    return reduce_soft(C2,d),reduce_soft(Ca,d)
def F1tree():
    fc=Face(d,{}); return reduce_soft(fc.graph([(0,),(0,)],[0,0],{0:'s'},'t'),d)
c2a,caa=f1faces(M1); c2b,cab=f1faces(M2)
def vm(x,y): return vmul(x,y)
hgrp=defaultdict(lambda:defaultdict(int))
for k in ('h bare','h A->I','h B->I','h AB->I'): vadd(hgrp,A[k])
H_=reduce_soft(hgrp,d); bgrp=reduce_soft(b_,d)
def prop(T,F):
    k0=next(iter(F)); r=T.get(k0,0)*iv(F[k0])%P; ok=all(T.get(k,0)==r*F.get(k,0)%P for k in set(T)|set(F)); return (r if r<10**6 else r-P, 'Q' if r>=10**6 and P-r>=10**6 else ''),ok
print('h group / [F2_1(M2) C2F1f2b(M1) + F2_1(M1) C2F1f2b(M2)]:',prop(H_,{k:(vm(F2v,c2a).get(k,0)+vm(F1v,c2b).get(k,0))%P for k in set(vm(F2v,c2a))|set(vm(F1v,c2b))}))
print('b group / [F2_1(M2) CF1f2a(M1)]:',prop(bgrp,vm(F2v,caa)))
print('C2F1f2b(M) / CF1f2a(M):',prop(c2a,caa), '  tree F1 soft face:',F1tree())
