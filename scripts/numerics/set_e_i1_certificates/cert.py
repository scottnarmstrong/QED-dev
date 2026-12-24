"""OWN checker (a1audit). No import of astra2/a1e code. Python Fractions only.
I(w)=int_{0<y1<..<yn<1} om_{w1}(y1)..om_{wn}(yn); om_0=dy/y; om_a=dlog(1-eta_a y), eta_1=1,eta_-1=-1,eta_2=i,eta_-2=-i."""
import json,sys
from pathlib import Path
from fractions import Fraction as Fr
from functools import lru_cache
from collections import Counter
PW={1:0,2:1,-1:2,-2:3}; LT={v:k for k,v in PW.items()}   # eta = i^PW
def acc(o,w,c):
    c=o.get(w,0)+c
    if c: o[w]=c
    else: o.pop(w,None)
@lru_cache(None)
def shuffle(a,b):
    # recursion on the FIRST letter
    if not a or not b: return ((a+b,1),)
    o={}
    for w,c in shuffle(a[1:],b): acc(o,(a[0],)+w,c)
    for w,c in shuffle(a,b[1:]): acc(o,(b[0],)+w,c)
    return tuple(o.items())
def prod(A,B):
    o={}
    for a,x in A.items():
        for b,y in B.items():
            for w,c in shuffle(a,b): acc(o,w,x*y*c)
    return o
def subst(w,tab):
    o={():Fr(1)}
    for l in w:
        n={}
        for u,c in o.items():
            for m,k in tab[l]: acc(n,u+(m,),c*k)
        o=n
    return o
# y=(1-x)/(1+x): y->dlog(1-x)-dlog(1+x); 1-y=2x/(1+x); 1+y=2/(1+x); 1-iy=(1-i)(1+ix)/(1+x); 1+iy=(1+i)(1-ix)/(1+x)
PULLD={0:[(1,1),(-1,-1)],1:[(0,1),(-1,-1)],-1:[(-1,-1)],2:[(-2,1),(-1,-1)],-2:[(2,1),(-1,-1)]}
PULLS={0:[(0,2)],1:[(1,1),(-1,1)],-1:[(2,1),(-2,1)]}
def relD(u):
    o={}
    for w,c in subst(u,PULLD).items(): acc(o,w[::-1],c*(-1)**len(u))   # orientation reversal
    acc(o,u,-1); return o
def relS(u):
    o=dict(subst(u,PULLS)); acc(o,u,-1); return o
# nested sums: with outermost block last. I(a1 0^{k1-1} a2 0^{k2-1}...ar 0^{kr-1}) , om_a = -sum_{m>=1} eta^m y^{m-1} dy
#  = (-1)^r sum_{0<n1<..<nr} eta1^{n1} eta2^{n2-n1}..eta_r^{nr-n(r-1)} / (n1^k1..nr^kr)
#  = (-1)^r sum prod (z_j^{n_j}/n_j^{k_j}), z_j=eta_j/eta_{j+1}, z_r=eta_r
def to_sum(w):
    bl=[]
    for l in w:
        if l==0: bl[-1][0]+=1
        else: bl.append([1,PW[l]])
    r=len(bl); return tuple((bl[j][0],(bl[j][1]-(bl[j+1][1] if j+1<r else 0))%4) for j in range(r))
def from_sum(s):
    w=(); e=0
    for k,z in reversed(s):
        e=(e+z)%4; w=(LT[e],)+(0,)*(k-1)+w
    return w
@lru_cache(None)
def quasi(a,b):
    if not a or not b: return ((a+b,1),)
    o={}
    for w,c in quasi(a[:-1],b): acc(o,w+(a[-1],),c)
    for w,c in quasi(a,b[:-1]): acc(o,w+(b[-1],),c)
    m=(a[-1][0]+b[-1][0],(a[-1][1]+b[-1][1])%4)
    for w,c in quasi(a[:-1],b[:-1]): acc(o,w+(m,),c)
    return tuple(o.items())
def relP(u,v):
    a,b=to_sum(u),to_sum(v); o={}
    for s,c in quasi(a,b): acc(o,from_sum(s),c*(-1)**(len(a)+len(b)-len(s)))
    for w,c in shuffle(u,v): acc(o,w,-c)
    return o
conv=lambda w: not w or (w[0]!=0 and w[-1]!=1)
@lru_cache(None)
def reg_(w):
    """shuffle regularisation with I(0)=I(1)=0, own recursion on number of bad letters"""
    if conv(w): return ((w,Fr(1)),)
    if len(set(w))==1: return ()
    o={}
    if w[0]==0: sh=dict(shuffle((0,),w[1:]))
    else: sh=dict(shuffle((1,),w[:-1]))
    m=sh.pop(w)
    for u,c in sh.items():
        for x,d in reg_(u): acc(o,x,-Fr(c,m)*d)
    return tuple(o.items())
def reg(D):
    o={}
    for w,c in D.items():
        for x,d in reg_(w): acc(o,x,c*d)
    return o
cj=lambda w: tuple(-l if abs(l)==2 else l for l in w)
def re(D):
    o={}
    for w,c in D.items(): acc(o,min(w,cj(w)),c)
    return o
ZE=lambda n:{(1,)+(0,)*(n-1):Fr(-1)}
L2={(-1,):Fr(1)}
# Li_n(1/2), t=x/(1+x): dt/(1-t)=dlog(1+x), dt/t=dlog x-dlog(1+x)
def LI(n):
    o={(-1,):Fr(1)}
    for _ in range(n-1):
        p={}
        for w,c in o.items(): acc(p,w+(0,),c); acc(p,w+(-1,),-c)
        o=p
    return o
GEN=[ZE(2),ZE(3),ZE(5),L2,None,LI(4),LI(5)]
K={0:[(0,1)],1:[(1,1)],-1:[(-1,1)],'k':[(2,1),(-2,1)]}
def load(fn):
    o={}; n=0
    for l in open(fn):
        w,m,c=json.loads(l); n+=1; T=subst(tuple(w),K)
        for g,e in zip(GEN,m):
            for _ in range(e): T=prod(T,g)
        for x,d in T.items(): acc(o,x,d*Fr(c))
    return o,n
def certsum(fn):
    tot={}; ct=Counter()
    for l in open(fn):
        op,u,v,r,c=json.loads(l); u,v,r=map(tuple,(u,v,r)); ct[op]+=1
        assert conv(r)
        if op in 'DS': assert conv(u) and u and not v; R=relD(u) if op=='D' else relS(u); assert op=='D' or set(u)<={0,1,-1}
        elif op=='P': assert conv(u) and conv(v) and u and v; R=relP(u,v)
        elif op=='H': assert u==(1,) and conv(v) and v; R=relP(u,v)
        else: raise ValueError(op)
        assert all(conv(w) for w in R),(op,u,v)
        if r: R=prod(R,{r:Fr(1)})
        for w,d in re(R).items(): acc(tot,w,d*Fr(c))
    return tot,ct
if __name__=='__main__':
    snap=str(Path(__file__).resolve().parent)+'/'
    G,n=load(snap+'raw4.jsonl'); print('raw4 terms',n,'expanded',len(G))
    rhs={}
    for w,c in ZE(5).items(): acc(rhs,w,c*Fr(-63,4))
    for w,c in prod(ZE(2),ZE(3)).items(): acc(rhs,w,c*6)
    D=dict(G)
    for w,c in rhs.items(): acc(D,w,-c)
    D=re(reg(D)); assert all(isinstance(c,Fr) for c in D.values()); print('goal words by weight',Counter(len(w) for w in D))
    T,ct=certsum(snap+'raw_cert.jsonl'); assert all(isinstance(c,Fr) for c in T.values()); print('raw_cert',ct,sum(ct.values()),'words',len(T)); print('CERT == GOAL:',T==D)
    # planted errors
    bad=dict(D); k=next(iter(bad)); bad[k]+=1; print('planted goal error detected:',T!=bad)
