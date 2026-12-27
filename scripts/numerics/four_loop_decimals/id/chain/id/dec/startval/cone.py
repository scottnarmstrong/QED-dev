"""Facet certificates of the vacuum integrals, printed (cone.out); input of vacuum.py."""
import itertools,sys
import numpy as np
from math import gcd
from scipy.spatial import ConvexHull
def dotZ(u,v): return sum(a*b for a,b in zip(u,v))
def coneCheck(N,Lp,G,U,S,cnt):
    sU=[[-1]*N+[Lp]]+[[int(i==j) for j in range(N)]+[0] for i in range(N)]; sV=[[0]*N+[1]]+[[Lp*int(i==j) for j in range(N)]+[1] for i in range(N)]
    if not(Lp>0 and all(u in U for u in sU+[s[0] for s in S]) and all(len(v)==N+1 and all(dotZ(u,v)>=0 for u in sU) for v in sV)): return False
    T=[list(g)+[1] for g in G]; Us,V=sU,sV
    mask=lambda v,U:[dotZ(u,v)==0 for u in U]
    for p,W in S:
        O=[v for v in V if dotZ(p,v)==0]+W; P=[mask(v,Us) for v in V if dotZ(p,v)>0]; M=[mask(v,Us) for v in V if dotZ(p,v)<0]; Z=[mask(v,Us) for v in O]
        if not all(len(w)==N+1 and dotZ(p,w)==0 and all(dotZ(u,w)>=0 for u in Us) for w in W): return False
        if not all(any(dotZ(u,w)>0 for u in Us) for w in O): return False
        cnt[0]+=len(P)*len(M)
        if not all(any(all(z[i] or not(a[i] and b[i]) for i in range(len(a))) for z in Z) for a in P for b in M): return False
        V=[v for v in V if dotZ(p,v)>=0]+W; Us=[p]+Us
    return all(v in T for v in V)
def prim(v):
    g=0
    for a in v:g=gcd(g,a)
    return [a//g for a in v]
def rows(P):
    h=ConvexHull(np.array(P,float),qhull_options='Qt');R=set()
    for q in np.unique(np.round(h.equations,9),axis=0):
        a=-q;n=np.abs(a[:-1]);a=a/n[n>1e-7].min()
        for k in range(1,13):
            if np.abs(a*k-np.round(a*k)).max()<1e-5:break
        else:raise ValueError
        R.add(tuple(prim([int(x) for x in np.round(a*k)])))
    return [list(r) for r in sorted(R)]
def cert(N,Lp,G,U,order):
    Us=[[-1]*N+[Lp]]+[[int(i==j) for j in range(N)]+[0] for i in range(N)]
    V=[[0]*N+[1]]+[[Lp*int(i==j) for j in range(N)]+[1] for i in range(N)];S=[]
    for p in order:
        if p in Us:continue
        z=lambda v:frozenset(i for i,u in enumerate(Us) if dotZ(u,v)==0)
        A=[z(v) for v in V];W=[]
        for i,a in enumerate(V):
            for j,b in enumerate(V):
                pa,pb=dotZ(p,a),dotZ(p,b)
                if pa>0>pb and not any(k not in(i,j) and A[i]&A[j]<=A[k] for k in range(len(V))):
                    w=prim([pa*y-pb*x for x,y in zip(a,b)])
                    if w not in W:W.append(w)
        S.append((p,W));V=[v for v in V if dotZ(p,v)>=0]+W;Us=[p]+Us
    return S
def facet(U,F,N,Lp):
    G=[k for k,_ in U+F];R=rows(G);best=None
    std=[[-1]*N+[Lp]]+[[int(i==j) for j in range(N)]+[0] for i in range(N)]
    rest=[r for r in R if r not in std];R=sorted(rest+std)
    for o in itertools.islice(itertools.permutations(rest),200):
        S=cert(N,Lp,G,R,o)
        if coneCheck(N,Lp,G,R,S,[0]):
            n=sum(len(w) for _,w in S)
            if best is None or n<best[0]:best=(n,S)
    for t in itertools.count(1):
        W=[w+(h,) for h in range(1,t+1) for w in itertools.product(range(1,t+1),repeat=N) if all(dotZ(r,w+(h,))>=1 for r in R)]
        if W:break
    w=min(W,key=sum)
    return R,best[1],list(w[:-1]),w[-1]
def mul(a,b):
    o={}
    for k,v in a:
        for l,w in b:
            m=tuple(x+y for x,y in zip(k,l));o[m]=o.get(m,0)+v*w
    return sorted((list(k),v) for k,v in o.items())
e3=sorted([[int(i!=j) for i in range(4)],1] for j in range(4));e3=[(k,v) for k,v in e3]
x=lambda i:([int(i==j) for j in range(4)],1)
import textwrap
lit=lambda x:'['+', '.join(map(str,x))+']'
def blk(h,it):
    s=', '.join(it);return h+' := [\n'+'\n'.join(textwrap.wrap(s,96,initial_indent='  ',subsequent_indent='  ',break_long_words=False))+']\n'
for q,doc,ms in(('vacTwo','two massless and two massive lines',[2,3]),('vacFour','four massive lines',[0,1,2,3])):
    F=mul(e3,[x(i) for i in ms]);R,S,w,h=facet(e3,F,4,4)
    print(f'/-- The second Symanzik polynomial of the vacuum integral with {doc}. -/')
    print(blk(f'def {q}Φ : NPoly',[f'({lit(k)}, {v})' for k,v in F]))
    print('/-- The rows of its facets. -/')
    print(blk(f'def {q}Rows : List (List ℤ)',[lit(r) for r in R]))
    c=f'!{lit(w)} {h} 4 ['+', '.join(f'({lit(p)}, [{", ".join(map(lit,W))}])' for p,W in S)+'] (by decide +kernel)'
    print(f'/-- **The facet family** of the vacuum integral with {doc}. -/\ndef {q}Facet : FacetFamily 4 := .ofCheck (vacU ++ {q}Φ) {q}Rows')
    print('\n'.join(textwrap.wrap(c,96,initial_indent='  ',subsequent_indent='    ')),'\n')
