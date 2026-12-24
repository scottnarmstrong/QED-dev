"""Exact Gaussian means (Stein) of collected momentum polynomials, block by block.  Coefficient ring AT = Q[d, atoms].
stein(X, loops, mean, cov): X = {(6 z-exps,3 w-exps): AT}; k_a = sum_o mean[a][o] o + xi_a, <xi_a.xi_b> = d/2 cov[a,b]; o in other loops or 'p' (p^2=-1)."""
from mom import *
AN=['d']+['r00','r01','r02','r11','r12','r22','m0','m1','m2']+['x','q']+['s11','s12','s22']+['t11']+['r0','n0']+['e00','e01','e11','f0','f1']
AT=fmpq_mpoly_ctx.get(AN,Ordering.degrevlex); A=dict(zip(AN,AT.gens())); O=AT.constant(1); Z=AT.constant(0); half=fmpq(1,2)
VAR=[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(0,'p'),(1,'p'),(2,'p')]
def dot(u,v):
    if u=='p' and v=='p': return None
    if u=='p': u,v=v,u
    return 6+u if v=='p' else ix(u,v)
def toX(P):
    r={}
    for e,c in P.to_dict().items():
        k=tuple(int(t) for t in e[:9]); r[k]=r.get(k,Z)+AT.constant(c)*A['d']**int(e[9])
    return r
def stein(X,loops,mean,cov):
    memo={}
    def add(r,s,c):
        for k,v in s.items():
            t=r.get(k,Z)+v*c
            if t==0: r.pop(k,None)
            else: r[k]=t
    def inc(k,i,n=1): k=list(k); k[i]+=n; return tuple(k)
    def E(k):
        if k in memo: return memo[k]
        i=next((i for i in range(9) if k[i] and any(l in loops for l in VAR[i])),None)
        if i is None: memo[k]={k:O}; return memo[k]
        a,V=VAR[i]
        if a not in loops: a,V=V,a
        k1=inc(k,i,-1); r={}
        def withdot(u,v,kk,c):
            j=dot(u,v)
            if j is None: add(r,E(kk),-c)
            else: add(r,E(inc(kk,j)),c)
        for o,c in mean[a].items(): withdot(o,V,k1,c)
        for c in loops:
            cv=cov.get((min(a,c),max(a,c)))
            if cv is None: continue
            h=cv*half
            if V==c: add(r,E(k1),h*A['d'])
            for j in range(9):
                if k1[j] and c in VAR[j]:
                    p_,q_=VAR[j]; k2=inc(k1,j,-1); n=k1[j]
                    if p_==q_: withdot(V,c,k2,h*(2*n))
                    else: withdot(V,q_ if p_==c else p_,k2,h*n)
        memo[k]=r; return r
    out={}
    for k,c in X.items(): add(out,E(k),c)
    return out
def wdeg(k,W): return deg(k,W)
def sel(X,W,which):
    g={wdeg(k,W) for k in X}; m=which(g); return {k:v for k,v in X.items() if wdeg(k,W)==m},m
def atomdeg(P,names,which):
    """part of P (AT) of extreme total degree in the named atoms"""
    I=[AN.index(n) for n in names]; D={e:c for e,c in P.to_dict().items()}
    return D,I
def rmax(X,names):
    I=[AN.index(n) for n in names]; g=max(sum(e[i] for i in I) for P in X.values() for e in P.to_dict())
    r={}
    for k,P in X.items():
        Q=AT.from_dict({e:c for e,c in P.to_dict().items() if sum(e[i] for i in I)==g})
        if Q!=0: r[k]=Q
    return r,g
def scal(X):
    assert set(X)<={(0,)*9},list(X)[:3]; return X.get((0,)*9,Z)
a_=A
FULL=({0:{'p':-a_['m0']},1:{'p':-a_['m1']},2:{'p':-a_['m2']}},{(0,0):a_['r00'],(0,1):a_['r01'],(0,2):a_['r02'],(1,1):a_['r11'],(1,2):a_['r12'],(2,2):a_['r22']})
