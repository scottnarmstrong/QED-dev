"""f3i C (interior f2a) at random d, zero-sector labels dropped (scaleless in DR after the soft expansion), against F2[f2a]."""
import time,sys
import forest
from fac import *
from softC import means
from softC2 import ibp_reduce as red2
from eik import eik,rr
from softC import lsolve
import itertools, sympy as sp
t=time.time(); D_=setE('i')
def FamT(dv,keep):
    old=forest.setE; F=dict(D_); 
    if not keep: F['S']=[]
    forest.setE=lambda x:F
    try: return Fam('i',dv)
    finally: forest.setE=old
for keep,dv in ((True,4),(False,4),(False,987654321987)):
    f=FamT(dv,keep); e=els(f)['C']; v,_,_=raw(f,(e,),[0]*9,1,2,(1,)*9); w0=raw(f,(),[0]*9,1,2,(1,)*9)[0][0]; print('S kept',keep,'d',dv,'nu',f.nu,'C leading order in raw units',v[0],'inner V',geom(D_)[0][4:7],flush=True)
    a=f.eng([MM*z for z in e.u] if False else [0]*9,1); W=[48*z for z in e.u]; print('   engine order at large C weight',f.eng(W,1,2,(1,)*9)[0])
print(g2('2a')[:3])
from two_k import SC2a,merged as mg2,dS
T2=mg2('2a','F2aV0p',{}); nu=(1,1,2,2,2); blk=(1,2,4,5,6)
T=[tuple(l) for l,c in D_['T']]; print('F2a target labels',len(T2),'ranges',[(min(l[i] for l in T2),max(l[i] for l in T2)) for i in range(5)],'sums',{sum(l) for l in T2},'neg',max(-sum(min(0,x) for x in l) for l in T2))
print('f3i inner label ranges',[(min(l[i] for l in T),max(l[i] for l in T)) for i in blk],'l0,l3>0 with l3==3:',len([l for l in T if l[0]==1 and l[3]==3]))
dv=987654321987; f=FamT(dv,False); e=els(f)['C']; NEG=int(sys.argv[1]); LO,HI=int(sys.argv[2]),int(sys.argv[3])
unk=[l for l in itertools.product(range(-2,2),range(-2,2),range(-2,3),range(-2,3),range(-2,3)) if LO<=sum(l)<=HI and -sum(min(0,x) for x in l)<=NEG]
print('unknown',len(unk),flush=True)
if len(sys.argv)>4: raise SystemExit
M,pr,pb,rest=table(f,e,blk,len(unk)+4,1,seed=5); print('table',round(time.time()-t),flush=True); e0=eik({3:2},{3:3},{3:(0,)},pr[0]); rows=[]
for (v,),p_ in zip(M,pb):
    E_,U=means('2a',nu,[p_[b] for b in blk],dv); rows.append([E_(l)%PP for l in unk]+[v*U%PP*U%PP*iv(e0)%PP])
print('rows',round(time.time()-t),flush=True)
import numpy as np
s,ok,r=lsolve(rows); s={unk[c]:x for c,x in s.items() if x}; print('consistent',ok,'rank',r,'labels',len(s),round(time.time()-t),flush=True)
if ok:
    ex={l:(int(sum(int(c)*pow(dv,int(m[0]),PP) for m,c in sp.Poly(q,dS).terms()))*(-1)**(sum(l)%2))%PP for l,q in T2.items()}
    A,_=red2('2a',s,dv); B,n_=red2('2a',ex,dv); print('masters',list(A),list(B),'ratios f3i C/(label*F2_2[f2a])',[rr(A.get(k,0)*iv(B[k])%PP) for k in B],'extra',[k for k in A if k not in B],round(time.time()-t))
