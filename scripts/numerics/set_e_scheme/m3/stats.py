"""data for LEAN.md: classes vs cones (kappa, flat set), simplicial cones, sizes and orders of the (V) identities"""
from final import *
import collections
def rank(M):
    M=[list(map(Fr,r)) for r in M]; r=0
    for c in range(len(M[0]) if M else 0):
        q=next((i for i in range(r,len(M)) if M[i][c]),None)
        if q is None: continue
        M[r],M[q]=M[q],M[r]
        for i in range(r+1,len(M)):
            if M[i][c]: f=M[i][c]/M[r][c]; M[i]=[x-f*y for x,y in zip(M[i],M[r])]
        r+=1
    return r
def tri(I,RY,n,facets):      # pulling triangulation, global order of rays; facets(I)=list of facets of the cone (index lists)
    if len(I)==n: return [tuple(I)]
    a=min(I); r=[]
    for F_ in facets(I,n):
        if a not in F_: r+=[t+(a,) for t in tri(F_,RY,n-1,facets)]
    return r
for nf,k in (() if __name__!="__main__" else (("f2b","S"),("f2a","S"),("f2b","t"),("f2a","t"))):
    TS=globals()[nf](k); q=out[nf+'_'+k]; RY=[tuple(r) for r in q['rays']]; n=len(q['lines']); cones=q['cones']
    allc=[frozenset(c) for c in cones]
    def facets(I,m):         # faces of dimension m-1 as intersections with other cones / exact: maximal proper intersections of rank m-1
        s={frozenset(I)&c for c in allc}; s={x for x in s if x!=frozenset(I) and len(x)>=m-1 and rank([RY[i] for i in x])==m-1}; return [sorted(x) for x in s]
    T_=[tri(c,RY,n,facets) for c in cones]; ns=sum(map(len,T_)); badr=sum(rank([RY[i] for i in t])!=n for x in T_ for t in x)
    # data per term and ray
    dat={}
    for i,v in enumerate(RY):
        w=list(v)+[0]*(5-n)
        for z in TS:
            o=[wsplit(a,w)[0]-wsplit(b,w)[0] for a,b in z['E']]; dat[z['name'],i]=(sum(wsplit(U,w)[0] for U in z['Us']),min(o)<0,min(o),max(o))
    cl={}      # classes per ray: rerun ray() and read the classes
    viol=0; hist=collections.Counter(); size=[]; mixflat=0
    for i,v in enumerate(RY):
        w=list(v)+[0]*(5-n); L=[]
        for z in TS:
            if dat[z['name'],i][1]: continue
            lU=one; E0=Z
            for U in z['Us']: lU=lU*wsplit(U,w)[1][0]
            for a,b in z['E']:
                if wsplit(a,w)[0]==wsplit(b,w)[0]: E0=radd(E0,quo(a,b,w,1)[1][0])
            h=next((c for c in L if c[0]==lU and radd(c[1],sc(E0,-1)).n==0),None)
            if h is None: h=(lU,E0,[]); L.append(h)
            h[2].append(z['name'])
        cl[i]=[c[2] for c in L]
        for z in TS:
            b,info=ray([z],v)
            if isinstance(info[0][1],int) and info[0][1]<=0: hist[1-info[0][1]]+=1
            for _,o,s in b: size.append(s)
    flatcones=0
    for c in cones:
        key_=lambda X:(tuple(dat[X,i][0] for i in c),tuple(dat[X,i][1] for i in c)); names_=[z['name'] for z in TS]
        g=collections.defaultdict(set); [g[key_(X)].add(X) for X in names_]
        for i in c:
            for C_ in cl[i]:
                viol+=len({key_(X) for X in C_})!=1
        flatcones+=any(any(dat[X,i][1] for i in c) and not all(dat[X,i][1] for i in c) for X in names_)
    V1=max(sum(map(abs,v)) for v in RY)
    print(nf,k,'cones',len(cones),'simplicial cones',ns,'bad',badr,'| classes not inside one (kappa,flat) group:',viol,'| cones with a term flat on some faces only:',flatcones,'| max l1 norm of a ray',V1,'| (ray,term) pairs with naive order<=0 by number of orders K:',dict(hist),'| terms in cleared numerators of the critical coefficients: max',max(size),'total',sum(size),'| monomials of all polynomials',sum(len(p) for p in ps_(TS,n)) if 0 else sum(len(p) for p in polys(TS,q['lines'])),flush=True)
