"""Exact soft expansions of the set (e) family integrands, mod p, at arbitrary photon functions.
Convention: Kira (mostly minus) p^2=1; photon l: factor g(l^2)*(l^2)^(1-t); electron D=q^2-1; S=(qslash+1)/D.
g(l^2)=1/(l^2-M^2) with a random M^2 for each hard photon: Laplace transform of fixed photon parameters, so an identity
for all M is the identity at every fixed photon parameter, after the electron integration."""
import sys,os,random,itertools
from collections import defaultdict
from functools import lru_cache
from math import comb
os.environ.setdefault('QED_ROOT','QED-he6/wt/verify')
P=2**61-1; iv=lambda a:pow(a%P,-1,P); H2=iv(2)
sys.path.insert(0,'QED-he6/plans/dcompB')
import common, loader
FAM='abcdefghij'
def family(x):
    """{label: coefficient list in d}, target + completion = exact d-dim trace"""
    T=common.D2(common.target(x)); C=loader.completion(x); r={k:list(v) for k,v in T.items()}
    for k,v in C.items():
        a=r.setdefault(k,[]); a+=[0]*(len(v)-len(a))
        for i,c in enumerate(v): a[i]+=c
    return {k:v for k,v in r.items() if any(v)}
ev=lambda c,d:sum(int(q)*pow(d,i,P) for i,q in enumerate(c))%P
# ---------- polynomials: dict exponent tuple -> int mod P
def padd(a,b,f=1):
    r=dict(a)
    for k,v in b.items():
        w=(r.get(k,0)+f*v)%P
        if w: r[k]=w
        else: r.pop(k,None)
    return r
def pmul(a,b):
    r=defaultdict(int)
    for k,v in a.items():
        for l,w in b.items(): r[tuple(x+y for x,y in zip(k,l))]+=v*w
    return {k:v%P for k,v in r.items() if v%P}
def binom(n,k):
    r=1
    for i in range(k): r=r*(n-i)%P*iv(i+1)%P
    return r%P
# ---------- one-loop on-shell integrals  int g(l^2) (l^2)^a E^{-n},  E=l^2-2 l.p
class One:
    def __init__(s,M2,d):
        s.M2,s.d=M2%P,d; s.rows={}
        wt=lambda k:(max(k[0],0)+max(k[1],0),(k[0]>0)+(k[1]>0),-min(k[0],0)-min(k[1],0),k)
        s.wt=wt; seeds=sorted(((a,n) for a in range(-5,3) for n in range(-5,9)),key=wt)
        for k in seeds:
            for w in (0,1): s.add(s.ibp(k,w))
    def ibp(s,k,w):
        """X=l^2-M^2 power a, E power n; l^2=X+M2, l.p=(X+M2-E)/2, p^2=1; d/dl.(w)"""
        a,n=k; r=defaultdict(int); M=s.M2
        L2=[((-1,0),1),((0,0),M)]; LP=[((-1,0),H2),((0,0),M*H2),((0,-1),-H2)]; PP=[((0,0),1)]
        dot={0:(L2,LP),1:(LP,PP)}[w]            # l.w , p.w
        if w==0: r[k]+=s.d
        for (e,c) in dot[0]: r[(a+1+e[0],n+e[1])]-=2*a*c; r[(a+e[0],n+1+e[1])]-=2*n*c
        for (e,c) in dot[1]: r[(a+e[0],n+1+e[1])]+=2*n*c
        return {q:v%P for q,v in r.items() if v%P and not(q[0]<=0 and q[1]<=0)}
    def red(s,eq):
        eq=dict(eq)
        while True:
            c=[k for k in eq if k in s.rows]
            if not c: return eq
            k=max(c,key=s.wt); f=eq.pop(k)
            for a,b in s.rows[k].items():
                v=(eq.get(a,0)+f*b)%P
                if v: eq[a]=v
                else: eq.pop(a,None)
    def add(s,eq):
        eq=s.red(eq)
        if not eq: return
        k=max(eq,key=s.wt); f=iv(-eq.pop(k)); s.rows[k]={a:b*f%P for a,b in eq.items()}
    @lru_cache(None)
    def J(s,a,n):
        eq=defaultdict(int)
        for i in range(a+1): eq[(1-i,n)]+=comb(a,i)*pow(s.M2,a-i,P)
        r=s.red({k:v%P for k,v in eq.items() if v%P and not(k[0]<=0 and k[1]<=0)})
        assert all(k in((1,1),(1,0),(0,1)) for k in r),(a,n,r)
        return tuple(r.get(k,0) for k in ((1,1),(1,0),(0,1)))
def dfact(m):
    r=1
    while m>1: r*=m; m-=2
    return r
