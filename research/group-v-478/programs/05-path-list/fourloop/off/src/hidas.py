"""hidas.py IN.b31 OUT.b31 FOUND.b31 : targets 900001..900006 written as relations 900000001..; test: no other labels, rank 6 modulo q-adic precision, and the relations found by the reduction itself (FOUND) lie in their span"""
import sys,numpy as np
q=65519; S=40; m64=2**64-1
def rd(fn):
    a=np.fromfile(fn,dtype=np.int64); nm,nt,w=map(int,a[:3]); ms=[(int(a[3+2*i]),int(a[4+2*i])) for i in range(nm)]; p=3+2*nm; T={}
    for _ in range(nt):
        i,n=int(a[p]),int(a[p+1]); e=p+2+n*(3+w); T[i]=a[p:e].copy(); p=e
    return a[:3+2*nm].copy(),ms,w,T
h,ms,w,T=rd(sys.argv[1]); keep=[]
for k in range(1,7): x=T[900000+k]; x[0]=900000000+k; keep.append(x)
h[1]=6; np.concatenate([h]+keep).tofile(sys.argv[2])
def dic(x,ms): 
    r={}
    for k in range(int(x[1])): b=x[2+k*(3+w):2+(k+1)*(3+w)]; r[ms[int(b[0])]]=(int(b[1]),int(b[2]),sum((int(y)&m64)<<64*j for j,y in enumerate(b[3:])))
    return r
_,ms2,_,T2=rd(sys.argv[3]); A=[dic(x,ms) for x in keep]; F=[dic(x,ms2) for x in T2.values()]; prec=min(v+r for D in A+F for v,r,u in D.values()); mod=q**(prec+S); num=lambda D:{c:u*q**(v+S)%mod for c,(v,r,u) in D.items()}
def val(x):
    v=0
    while x%q==0 and v<400: x//=q; v+=1
    return v
B=[]
def red(s):
    s=dict(s)
    for j,b in B:
        x=s.get(j)
        if x:
            for c,y in b.items(): s[c]=(s.get(c,0)-x*y)%mod
    return {c:x for c,x in s.items() if x}
for D in A:
    print('entries',len(D),'other labels',sum(c[0]<0 for c in D),'smallest order',min(v for v,r,u in D.values())); s=red(num(D)); j=min(s,key=lambda c:val(s[c])); v=val(s[j]); assert v<S+20,v; iv=pow(s[j]//q**v,-1,mod); B.append((j,{c:x//q**v*iv%mod for c,x in s.items()}))
print('rank',len(B),'digits up to order',prec); bad=0
for D in F: t=red(num(D)); o=min((val(x)-S for x in t.values()),default=999); print('found by the reduction: rest has order at least',o); bad+=o<30
assert not bad and not any(c[0]<0 for D in A for c in D)
