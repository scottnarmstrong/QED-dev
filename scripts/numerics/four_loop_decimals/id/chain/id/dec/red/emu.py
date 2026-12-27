"""Python copy of the Lean tests, used to choose the bounds."""
from data import *
import time
from flint import fmpz
class Cfg:
    def __init__(c,W,D,J): c.W,c.D,c.J=W,D,J; c.X=(fmpz(1)<<W)+1; c.Y=fmpz(1)<<(W*D); c.M=fmpz(1)<<(W*D*J); c.maxn=0;c.maxe=0;c.ops=0
def nS(r_):
    n=0
    for x in reversed(r_): n=abs(x)+2*n
    return n
def load(c,p):
    l=dense(p) if not isinstance(p,list) else p
    v=fmpz(0)
    for r_ in reversed(l):
        w=fmpz(0)
        for x in reversed(r_): w=w*c.X+x
        v=v*c.Y+w
    return (v%c.M,sum(nS(r_) for r_ in l),max([len(r_) for r_ in l]+[0]))
def mul(c,a,b): c.ops+=1; return (a[0]*b[0]%c.M,a[1]*b[1],a[2]+b[2])
def add(a,b): return (a[0]+b[0],a[1]+b[1],max(a[2],b[2]))
def neg(c,a): return (a[0]*(c.M-1)%c.M,a[1],a[2])
def itg(k): return (fmpz(k),k,0)
def mon(c,F,e):
    o=itg(1)
    for f,k in zip(F,e):
        for _ in range(k): o=mul(c,o,f)
    return o
def ok(c,a,J):
    c.maxn=max(c.maxn,a[1]); c.maxe=max(c.maxe,a[2]); return a[0]%(fmpz(1)<<(c.W*c.D*J))==0
import math
pad=lambda e:e+[0]*(len(FAC)-len(e))
def common(es):
    con=1; e=[0]*len(FAC)
    for n,k,x in es: con=con*k//math.gcd(con,k); e=[max(a,b) for a,b in zip(e,pad(x))]
    return con,e
def cofmul(c,F,con,e,E):
    n,k,x=E; assert con%k==0
    return mul(c,load(c,n),mul(c,itg(con//k),mon(c,F,[a-b for a,b in zip(e,pad(x))])))
dcon,dexp=common([x for v in dE for x in v.values()]); pcon,pexp=common([x for v in pE for x in v.values()]); pexp[0]=4
Z=(0,0,0)
def system(W,Dg):
    c=Cfg(W,Dg,8); F=[load(c,f) for f in FAC]
    delta=mul(c,itg(dcon),mon(c,F,dexp)); T=F[0]
    M=[{b:cofmul(c,F,dcon,dexp,x) for b,x in v.items()} for v in dE]
    qq=mon(c,F,[0]+qE[2][1:]); qp=itg(qE[1]); q_=mul(c,qp,qq)
    qpoly=q; dq=load(c,q.derivative(1))
    Uh=[{a:load(c,x) for a,x in u.items()} for u in U]; dU=[{a:load(c,x.derivative(1)) for a,x in u.items()} for u in U]
    dqd=mul(c,delta,q_); 
    good=True
    for i in range(29):
        con,e,num,l=aE[i]; ei=mul(c,itg(con),mon(c,F,e)); acc=[Z]*38
        ed=mul(c,ei,delta); c1=mul(c,ed,q_); c2=neg(c,mul(c,ed,dq)); c3=mul(c,ei,q_)
        for b in range(38):
            if b in U[i]: acc[b]=add(mul(c,c1,dU[i][b]),mul(c,c2,Uh[i][b]))
        for a,u in Uh[i].items():
            k=mul(c,c3,u)
            for b,m in M[a].items(): acc[b]=add(acc[b],mul(c,k,m))
        nd=neg(c,dqd)
        for j in range(29):
            a=load(c,num[j]) if j in num else Z
            if j==2 and l: a=add(a,mul(c,T,load(c,l)))
            if a[1]:
                k=mul(c,nd,a)
                for b,u in Uh[j].items(): acc[b]=add(acc[b],mul(c,k,u))
        for b in range(38):
            if not ok(c,(acc[b][0]%c.M,)+acc[b][1:],5 if b<36 else 8): good=False; print('bad',i,b)
    return good,c
def first(W,Dg):
    c=Cfg(W,Dg,10); F=[load(c,f) for f in FAC]; T=F[0]; t1=F[FAC.index(t+1)]
    t3=load(c,t+3)
    m=lambda *a:__import__('functools').reduce(lambda x,y:mul(c,x,y),a)
    chi=[m(itg(32),T,T,t1,t1),m(itg(16),T,t1,t3),m(itg(8),t3,t3),m(load(c,36-45*t),t1,t1)]
    q_=mul(c,itg(qE[1]),mon(c,F,[0]+qE[2][1:])); Pi0=mul(c,itg(pcon),mon(c,F,[0]+pexp[1:])); good=True
    for a in range(38):
        o=Z
        for w in range(4):
            if a in pE[w]: o=add(o,mul(c,chi[w],cofmul(c,F,pcon,pexp,pE[w][a])))
        o=mul(c,o,q_)
        if a in U[0]: o=add(o,neg(c,m(chi[0],Pi0,load(c,U[0][a]))))
        if not ok(c,(o[0]%c.M,)+o[1:],7 if a<36 else 10): good=False; print('bad E',a)
    return good,c
if __name__=='__main__':
    print('dcon',dcon,dexp,'pcon',pcon,pexp)
    for f,n in ((system,'system'),(first,'first')):
        g,c=f(1200,110); W=c.maxn.bit_length()+1; Dg=c.maxe+1
        t0=time.time(); g2,c2=f(W,Dg); print(n,g,g2,'W',W,'D',Dg,'modulus bits',W*Dg*c.J,'mults',c2.ops,'%.2fs'%(time.time()-t0))
