"""Rational functions of u from those samples; dimension of the module."""
import pickle, glob, sys
from flint import nmod_poly,nmod_mat
import os
p=int(os.environ.get("PRIME",str((1<<61)-1)))
smp=[]
for f in sorted(glob.glob('tele3_1[0-9].pkl')):smp+=pickle.load(open(f,'rb'))
keys=sorted({k for u,r,C in smp for k in C},key=lambda k:(k[0],k[1]));print('samples',len(smp),'dim',len(keys),all(len(C)==len(keys) for _,_,C in smp))
us=[u for u,_,_ in smp];n=len(us)-6
Mx=nmod_poly([1],p)
for u in us[:n]:Mx=Mx*nmod_poly([-u%p,1],p)
dM=Mx.derivative();W=[pow(int(dM(u)),-1,p) for u in us[:n]];B=[Mx//nmod_poly([-u%p,1],p) for u in us[:n]]
def rec(vals):
    if not any(vals):return None
    f=nmod_poly([],p)
    for v,w,b in zip(vals[:n],W,B):
        if v:f=f+b*nmod_poly([v*w%p],p)
    a0,a1,t0,t1=Mx,f,nmod_poly([],p),nmod_poly([1],p);best=None
    while True:
        d=max(a1.degree(),0)+t1.degree()
        if best is None or d<best[0]:best=(d,a1,t1)
        if not a1 or a1.degree()<=0:break
        q=a0//a1;a0,a1=a1,a0-q*a1;t0,t1=t1,t0-q*t1
    d,N,D=best;g=N.gcd(D);N=N//g;D=D//g;lc=pow(int(D[D.degree()]),-1,p);N=N*nmod_poly([lc],p);D=D*nmod_poly([lc],p)
    ok=all(int(N(u))==v*int(D(u))%p for u,v in zip(us[n:],vals[n:]));return N,D,ok
r_={};C_={};bad=0;facs={};mxd=0
for a in keys:
    x=rec([r.get(a,0) for _,r,_ in smp])
    if x:r_[a]=x[:2];bad+=not x[2];mxd=max(mxd,x[0].degree()+x[1].degree())
    for b in keys:
        x=rec([C[a].get(b,0) for _,_,C in smp])
        if x:
            C_[a,b]=x[:2];bad+=not x[2];mxd=max(mxd,x[0].degree()+x[1].degree())
            for f,e in x[1].factor()[1]:
                k=tuple(int(c) if int(c)<p//2 else int(c)-p for c in f);facs[k]=max(facs.get(k,0),e)
print('entries',len(C_),'r',len(r_),'bad',bad,'max total degree',mxd);print('denominator factors (coefficients from u^0):',facs)
rf={}
for a in r_:
    for f,e in r_[a][1].factor()[1]:
        k=tuple(int(c) if int(c)<p//2 else int(c)-p for c in f);rf[k]=max(rf.get(k,0),e)
print('denominators of r',rf)
pickle.dump((keys,{k:([int(c) for c in v[0]],[int(c) for c in v[1]]) for k,v in r_.items()},{k:([int(c) for c in v[0]],[int(c) for c in v[1]]) for k,v in C_.items()}),open('tele4.pkl','wb'))
# cyclic module: series at u0
u0=123456789123;T=len(keys)+4
def ser(ND):
    N,D=ND;sh=nmod_poly([u0,1],p);N=N(sh);D=D(sh);inv=nmod_poly([pow(int(D[0]),-1,p)],p);m=1;xT=nmod_poly([0]*T+[1],p)
    while m<T:m*=2;inv=(inv*(nmod_poly([2],p)-D*inv%xT))%xT
    return N*inv%xT
xT=nmod_poly([0]*T+[1],p);Cs={k:ser(v) for k,v in C_.items()};Z=nmod_poly([],p);v={k:ser(x) for k,x in r_.items()};rows=[];ix={k:i for i,k in enumerate(keys)};last=0
# dv/du : d/ds must be turned into d/du : ds/du=-(1-u^2)/u^2
sh=nmod_poly([u0,1],p);jac=ser((nmod_poly([p-1,0,1],p),nmod_poly([0,0,1],p)))
for it in range(len(keys)+1):
    row=[0]*len(keys)
    for k,x in v.items():row[ix[k]]=int(x[0])
    rows.append(row);rk=nmod_mat(rows,p).rank()
    if rk==last:break
    last=rk;w={k:x.derivative() for k,x in v.items()}
    for (a,b),c in Cs.items():
        if a in v:w[b]=(w.get(b,Z)+v[a]*c%xT*jac)%xT
    v=w
print('dimension of the cyclic module',last)
