"""Three-loop momentum families: canonical forms, symmetries and relations between integrals."""
import numpy as np, itertools as it, functools as ft
import flint as fl
from collections import Counter,defaultdict
from math import prod
from fractions import Fraction
C=fl.fmpz_mpoly_ctx.get(('d','s'))
d,s=C.gens()
one=d**0
cache=ft.lru_cache(None)
def words(L):
    def rec(w):
        if len(w)==2*L: yield tuple(w);return
        for i in range(min(L,max(w)+2)):
            if w.count(i)<2:yield from rec(w+[i])
    yield from rec([0])
def route(w):
    L=len(w)//2
    P=[(0,(0,)*j+(1,)+(0,)*(L-j)) for j in range(1,L)]
    E=[];p=[1]+[0]*L
    for i in w:
        j=i or L
        p[j]=1-p[j]
        E.append((1,tuple(p)))
    return tuple(E+P)
def issimple(A):
    return tuple(map(tuple,A.tolist()))
@cache
def bases(L):
    return list(it.product((1,-1),repeat=L))
@cache
def canon0(edges,L):
    """Canonicalize via all signed (unimodular) bases. New p'=B p. Return p=M p'."""
    q=(0,)*L+(1,)
    vec=np.array([v for m,v in edges]+[q],dtype=int)
    comb=np.array(list(it.combinations(range(len(edges)),L)),dtype=int)
    if len(comb)==0:return None
    invs=vec[comb,:L]
    det=np.rint(np.linalg.det(invs)).astype(int)
    comb=comb[det!=0]
    if not len(comb):return None
    if any(m==0 and np.all(np.any(comb==i,axis=1)) for i,(m,v) in enumerate(edges)):return None
    assert max(abs(det))==1
    ms=np.array([m for m,v in edges])
    b=np.concatenate([comb[:,perm] for perm in it.permutations(range(L))])
    bm=ms[b]
    val=bm@(2**np.arange(L)[::-1])
    b=b[val==val.min()]
    B=vec[np.column_stack((b,np.full(len(b),len(edges))))]
    Ms=np.rint(np.linalg.inv(B)).astype(int)
    assert np.all(Ms@B==np.eye(L+1,dtype=int))
    signs=np.array([a+(1,) for a in bases(L)])
    Ms=(Ms[:,None,:,:]*signs[:,None,:]).reshape(-1,L+1,L+1)
    V=vec[:-1]@Ms
    V*=np.take_along_axis(V,(V!=0).argmax(-1)[...,None],-1)
    assert abs(V).max()<=1
    weights=3**np.arange(L+1)[::-1]
    codes=(V@weights)+3**(L+1)*ms
    mins=np.sort(codes)
    inds=np.arange(len(mins))
    for col in mins.T: inds=inds[col[inds]==col[inds].min()]
    i=inds[0]
    return tuple(sorted((int(ms[j]),tuple(map(int,V[i,j]))) for j in range(len(ms)))),tuple(issimple(Ms[k]) for k in inds)
@cache
def canon(edges,L):
    a=tuple(sorted(set(edges)))
    return canon0(a,L)
def signed(v):
    if next(x for x in v if x)!=1: return tuple(-x for x in v)
    return tuple(v)
def matvec(v,M):
    return tuple(sum(x*y for x,y in zip(v,w)) for w in zip(*M))
def sectors(L):
    sec=set()
    def sub(edges):
        ret=canon(edges,L)
        if ret is None:return
        a=ret[0]
        if a in sec:return
        sec.add(a)
        for i in range(len(a)):sub(a[:i]+a[i+1:])
    for w in words(L):sub(route(w))
    return sorted(sec,key=lambda a:(len(a),a))
def extend(L):
    return [(i,j) for j in range(L+1) for i in range(min(L,j+1))]
def dotrow(v,w):
    L=len(v)-1
    return [v[i]*w[j]+(i!=j)*v[j]*w[i] for i,j in extend(L)]
def combine(row,mat):
    return [sum(a*b for a,b in zip(row,col) if a and b) for col in zip(*mat)]
class Sector:
    def __init__(self,k,A,L):
        self.k,self.A,self.L=k,A,L
        self.N=N=len(extend(L))
        self.t=len(A);self.b=tuple(int(i<self.t) for i in range(N))
        self.I=issimple(np.eye(L+1,dtype=int))
        self.aux=[]
        D=[dotrow(v,v) for m,v in A]
        assert np.linalg.matrix_rank(D)==len(A)
        for j,r in enumerate(np.eye(N,dtype=int).tolist()):
            if np.linalg.matrix_rank(D+[r])>len(D):D.append(r);self.aux.append(extend(L)[j])
        M=np.rint(2*np.linalg.inv(D)).astype(int)
        assert np.all(D@M==2*np.eye(N,dtype=int))
        self.R=[list(map(int,r))+[-sum(int(r[i])*(m+v[-1]**2*s) for i,(m,v) in enumerate(A))] for r in M]
        self.aut=[issimple(np.rint(np.linalg.inv(m)@np.array(n)).astype(int)) for m in canon(A,L)[1][:1] for n in canon(A,L)[1]]
        assert all(sorted((m,signed(matvec(v,T))) for m,v in A)==list(A) for T in self.aut)
        self.moves=[]
        for i in range(L+1):
            for j,w in enumerate(self.I):
                shifts=[]
                for h,(m,v) in enumerate(A):
                    if v[i]:shifts.append((h,[(a,2*v[i]*b) for a,b in enumerate(self.dot(v,w)) if b]))
                for h,(u,v) in enumerate(self.aux,len(A)):
                    if i==u or i==v:shifts.append((h,[(a,2*b if u==v else b) for a,b in enumerate(self.dot(self.I[v if i==u else u],w)) if b]))
                self.moves.append((i,j,shifts))
    def dot(self,v,w):
        r=combine(dotrow(v,w),self.R)
        if v[-1]*w[-1]:r[-1]+=2*v[-1]*w[-1]*s
        return r
    def __repr__(self):
        return '%s:%s/%s'%(self.k,''.join(('e' if m else 'p')+''.join('0+-'[n] for n in v) for m,v in self.A),len(self.aut))
if __name__=='__main__':
    for L in (1,2,3):
        S=sectors(L)
        for i,A in enumerate(S):
            a=Sector(i,A,L)
            print(a,len(a.A),a.aux)
        print(Counter(len(a) for a in S))

def add(a,k,v):
    if v:
        t=a.get(k,0)+v
        if t:a[k]=t
        else:a.pop(k,None)
def acc(a,b,c=1):
    for k,v in b.items():add(a,k,c*v)
def basisrem(n,k):
    if n==0:
        if k==0:yield ()
    else:
        for u in range(k+1):
            for b in basisrem(n-1,k-u):yield (u,)+b
def times(a,l):
    b={}
    for e,x in a.items():
        v=list(e)
        for j,c in l:
            if j<len(v):v[j]-=1
            add(b,tuple(v),x*c)
            if j<len(v):v[j]+=1
    return b
def mul(a,b):
    return times(a,[(i,x) for i,x in enumerate(b) if x])
def halves(row):
    return [x//2 for x in row]
def mask(A):
    return tuple(i for i,n in enumerate(A) if n>0)
class Model:
    def __init__(self,L,vac=False):
        self.L=L;self.vac=vac
        self.S=[Sector(i,A,L) for i,A in enumerate(sectors(L))]
        self.ids={a.A:a.k for a in self.S}
        if vac:self.S=[a for a in self.S if all(v[-1]==0 for m,v in a.A)]
        self.sec={a.k:a for a in self.S}
    @cache
    def rep(self,k,inds,T=None):
        a=self.sec[k]
        if T is None:
            ret=canon(tuple(a.A[i] for i in inds),self.L)
            if ret is None:return None
            B,Ts=ret;T=Ts[0]
        else:B=a.A
        b=self.sec[self.ids[B]]
        dest={i:b.A.index((m,signed(matvec(v,T)))) for i,(m,v) in enumerate(a.A) if i in inds}
        repl={}
        for h,(m,v) in enumerate(a.A):
            if h not in dest:
                u=matvec(v,T)
                r=halves(b.dot(u,u));r[-1]+=m
                repl[h]=[(i,x) for i,x in enumerate(r) if x]
        for h,(i,j) in enumerate(a.aux,a.t):
            repl[h]=[(n,x) for n,x in enumerate(b.dot(T[i],T[j])) if x]
        return b,dest,repl
    @cache
    def change(self,k,e,T=None):
        a=self.sec[k]
        inds=mask(e[:a.t])
        if T is None and len(inds)==a.t:return {(k,e):one},1
        ret=self.rep(k,inds,T)
        if ret is None:return {},1
        b,dest,repl=ret
        v=[0]*b.N
        for i,j in dest.items():v[j]=e[i]
        poly={tuple(v):one}
        den=1
        for i,n in enumerate(e):
            for _ in range(-n):
                poly=times(poly,repl[i])
                if i>=a.t:den*=2
        return self.norm(b.k,poly,den)
    def norm(self,k,poly,den=1):
        a=self.sec[k]
        result={};D=1
        for e,c in poly.items():
            if all(n>0 for n in e[:a.t]):add(result,(k,e),D*c)
            else:
                r,h=self.change(k,e)
                if D<h:
                    result={l:v*(h//D) for l,v in result.items()}
                    D=h
                acc(result,r,c*(D//h))
        return result,D*den
    def ibp(self,k,e):
        a=self.sec[k]
        for i,j,shifts in a.moves:
            if self.vac and (i==self.L or j==self.L):continue
            if i==self.L and j!=self.L:continue
            r={(k,e):2*d} if i==j and i<self.L else {}
            D=1
            for h,l in shifts:
                if not e[h]:continue
                v=list(e);v[h]+=1
                for idx,c in l:
                    if idx<a.N:v[idx]-=1
                    f=tuple(v)
                    if idx<a.N:v[idx]+=1
                    t=-e[h]*c
                    if idx<a.t and f[idx]<=0:
                        p,H=self.change(k,f)
                        if D<H:
                            r={o:y*(H//D) for o,y in r.items()};D=H
                        acc(r,p,(D//H)*t)
                    else:add(r,(k,f),one*(D*t))
            yield r,2*D
    def eqs(self,k,D,U,aut=True):
        a=self.sec[k]
        for v in basisrem(a.t,D):
            naux=len(a.aux)-(self.L if self.vac else 0)
            for u in basisrem(naux,U):
                e=tuple(i+1 for i in v)+tuple(-i for i in u)+(0,)*(len(a.aux)-naux)
                if aut and D+U:
                    for T in a.aut[1:]:
                        r,h=self.change(k,e,T)
                        r=r.copy();add(r,(k,e),-one*h)
                        if r:yield r
                for r,h in list(self.ibp(k,e))[:self.L*(self.L+1)]:
                    if r:yield r
    def de(self,i):
        k,e=i
        return list(self.ibp(k,e))[-1]
