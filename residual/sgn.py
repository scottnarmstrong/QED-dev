"""Sign conventions: (1) embedded two-loop family vs lowdens; (2) f3j C (one soft photon, two-loop interior) against F2_2[f2b] and the one-soft label: must be -4 as at two loops."""
from eik import *
from softC import means,ibp_reduce
from softC2 import ibp_reduce as red2
import sympy as sp, itertools
src_=open('low_m.py').read(); exec(src_[:src_.index('c,k=sys.argv')])
def full_(f,seed):
    al=f.eng([0]*9,seed)[3]; v,_,_=raw(f,(),[0]*9,seed,2,(1,)*9); return al,v
for c in 'ba':
    f=F2x(c,'p'); al,v=full_(f,3); t2=al[2]; q=lowdens(f'2{c}_all',tuple(f.nu[i] for i in (0,1,3,4,5)),[al[i] for i in (0,1,3,4,5)])
    print('embedded F2[f2'+c+'] / direct density:',v[0],rr(v[1][0]*t2%PP*t2%PP*iv(q)%PP),flush=True)
dv=987654321987; nu=(1,1,3,2,0); f=Fam('j',dv); e=els(f)['C']; print('C soft/eikonal u',e.u,'nu',f.nu); blk=(1,2,4,5)
T2=mg('2b','F2bV0p',SC2b); ex={l:(int(sum(int(c)*pow(dv,int(m[0]),PP) for m,c in sp.Poly(q,dS).terms()))*(-1)**(sum(l)%2))%PP for l,q in T2.items()}
unk=[l for l in itertools.product(range(-1,2),range(-1,2),range(-1,4),range(-1,3),range(-3,1)) if 2<=sum(l)<=6 and sum(min(0,x) for x in l)>=-3]
M,pr,pb,rest=table(f,e,blk,len(unk)+4,1,seed=5); print('outer',rest); e0=eik({3:2},{3:f.nu[3]},{3:(0,)},pr[0]); rows=[]
for (v,),p_ in zip(M,pb):
    E_,U=means('2b',nu,[p_[1],p_[2],p_[4],p_[5],0],dv); rows.append([E_(l)%PP for l in unk]+[v*U%PP*U%PP*iv(e0)%PP])
s,ok,r=lsolve(rows); s={unk[c]:x for c,x in s.items() if x}; A,_=red2('2b',s,dv); B,_=red2('2b',ex,dv); print('consistent',ok,'f3j C /(soft label * F2_2[f2b]) on each master:',[rr(A.get(k,0)*iv(B[k])%PP) for k in B])
