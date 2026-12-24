from fac import *
from softC2 import ibp_reduce as red2
from eik import rr
from two_k import merged as mg2,dS
import sympy as sp,time
t=time.time(); D_=setE('i'); T=[(tuple(l),c) for l,c in D_['T'] if l[0]==1 and l[3]==2]; V=geom(D_)[0]
print('labels',len(T),'extra numerators used',{l[7:] for l,c in T},'V7,V8',V[7:]); assert not [l for l,c in D_['T'] if l[0]==1 and l[3]>2]
T2=mg2('2a','F2aV0p',{})
# express D7,D8 at k=0 through the 2a denominators if present: V at k=0 -> (l1,l2,-p)
for dv in (987654321987,55555555557):
    s={}
    for l,c in T:
        base=(l[1],l[2],l[4],l[5],l[6]); co=sum(v*pow(dv,i,PP) for i,v in enumerate(c))*(-1)**(sum(l)%2); L={base:co}
        for q in (7,8):
            assert l[q]<=0
            for _ in range(-l[q]):
                v=V[q]; N={}
                if v==[0,1,1,0]: ex=[((1,1),0),((1,1),1)]
                for b,x in L.items():
                    # (l1+l2)^2 = D5 - D4 - D6 + D1 + D2 + ... with D4=l1^2-2l1p, D6=l2^2-2l2p, D5=(l1+l2)^2-2(l1+l2)p -> (l1+l2)^2 = D5-(D4-D1)-(D6-D2)
                    if v[1]==0 or v[2]==0:
                        i=0 if v[1] else 1; terms=[(i,1)]
                    else: terms=[(3,1),(2,-1),(0,1),(4,-1),(1,1)] 
                    for i,z in terms: y=list(b); y[i]-=1; N[tuple(y)]=(N.get(tuple(y),0)+x*z)%PP
                L=N
        for b,x in L.items(): s[b]=(s.get(b,0)+x)%PP
    ex={l:(int(sum(int(c)*pow(dv,int(m[0]),PP) for m,c in sp.Poly(q,dS).terms()))*(-1)**(sum(l)%2))%PP for l,q in T2.items()}
    A,_=red2('2a',{k:v for k,v in s.items() if v},dv); B,_=red2('2a',ex,dv); print('d',dv,'masters',list(B),'f3i C/(label(1,2)*F2_2[f2a]):',[rr(A.get(k,0)*iv(B[k])%PP) for k in B],'extra',[k for k in A if k not in B],round(time.time()-t),flush=True)
