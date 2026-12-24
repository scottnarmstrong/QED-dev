"""Generic d: (1) f3j D / (eikonal label * F2_1(d)) after one-loop IBP; (2) one-loop F1 soft. f3j completion is polynomial in d."""
from eik import *
from softC import means
from softC2 import ibp_reduce as red2
import sympy as sp, itertools
T1=mg('1a','F1aV0p',SC1p); unk=[(a,b) for a in range(1,-3,-1) for b in range(2,-4,-1)]
for dv in (987654321987,55555555557):
    f=Fam('j',dv); e=els(f)['D']; blk=(2,5); M,pr,pb,rest=table(f,e,blk,len(unk)+4,1,seed=5); e0=eik({3:2,4:2},{3:f.nu[3],4:f.nu[4]},{3:(0,),4:(0,1)},pr[0]); rows=[]
    for (v,),p_ in zip(M,pb):
        E_,U=means('1a',(1,2),[p_[2],p_[5]],dv); rows.append([E_(l) if l[0]<=1 and l[1]<=2 else 0 for l in unk]+[v*U%PP*U%PP*iv(e0)%PP])
    s,ok,r=lsolve(rows); s={unk[c]:x for c,x in s.items() if x}
    ex={l:(int(sum(int(c)*pow(dv,int(m[0]),PP) for m,c in sp.Poly(q,dS).terms()))*(-1)**(sum(l)%2))%PP for l,q in T1.items()}
    A,_=red2('1a',s,dv); B,_=red2('1a',ex,dv); print('d',dv,'consistent',ok,'ratio to F2_1(d):',[rr(A.get(k,0)*iv(B[k])%PP) for k in B],'extra masters',[k for k in A if k not in B],flush=True)
