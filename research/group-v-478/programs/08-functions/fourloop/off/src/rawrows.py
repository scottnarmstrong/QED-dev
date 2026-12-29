"""rawrows.py: relations and maps in the convention mass 1, p^2=-z, exact, from w/hosts.map and w/T.1388, w/T.2777 (maps printed by dumpc). Coefficients: lists [1, e, z] for ibp, dict {power of z: number} for maps"""
import collections
from fractions import Fraction as Fr
t=open('w/hosts.map').read().split(); NF,L,N,n0=map(int,t[:4]); i=4; ix={}; k=0
for a in range(L):
    for b in range(a,L): ix[a,b]=ix[b,a]=k; k+=1
for a in range(L): ix[a,L]=ix[L,a]=k; k+=1
F=[]
for f in range(NF): D=[[int(x) for x in t[i+N*a:i+N*a+N]] for a in range(N)]; i+=N*N; c=[tuple(map(int,x.split(':'))) for x in t[i:i+n0]]+[(0,0)]*3; i+=n0; F.append((D,c))
def inv(D):
    n=len(D); M=[[Fr(x) for x in D[r]]+[Fr(int(r==c)) for c in range(n)] for r in range(n)]
    for c in range(n):
        p=next(r for r in range(c,n) if M[r][c]); M[c],M[p]=M[p],M[c]; q=M[c][c]; M[c]=[x/q for x in M[c]]
        for r in range(n):
            if r!=c and M[r][c]: g=M[r][c]; M[r]=[x-g*y for x,y in zip(M[r],M[c])]
    return [r[n:] for r in M]
INV={}
def ibp(f,nu,i,j):
    """sum over labels: d*[i=j] - sum_a nu_a (q_j . d/dk_i D_a) / D_a ; q_j = k_j or p"""
    D,c=F[f]; I=INV.setdefault(f,inv(D)); R=collections.defaultdict(lambda:[Fr(0),Fr(0),Fr(0)]) # 1,e,z
    if i==j: R[nu][0]+=4; R[nu][1]+=1
    for a in range(N):
        if nu[a]==0: continue
        sp=[Fr(0)]*N; pp=Fr(0)      # q_j . d_i D_a = sum sp[pq] (k_p.k_q) + pp p^2
        for q in range(L+1):
            co=D[a][ix[i,q]]*(2 if q==i else 1)     # d_i of k_i.k_q (k_i^2 gives 2 k_i)
            if not co: continue
            if q==L and j==L: pp+=co
            else: sp[ix[q,j]]+=co
        b=list(nu); b[a]+=1; con=[Fr(0),-pp]        # p^2 = -z
        for s in range(N):
            if not sp[s]: continue
            for l in range(N):                      # scalar product s = sum_l I[s][l] (D_l - m_l - pp_l p^2)
                y=I[s][l]
                if not y: continue
                b2=list(b); b2[l]-=1; R[tuple(b2)][0]-=nu[a]*sp[s]*y; con[0]-=sp[s]*y*c[l][0]; con[1]+=sp[s]*y*c[l][1]
        R[tuple(b)][0]-=nu[a]*con[0]; R[tuple(b)][2]-=nu[a]*con[1]
    return {k:v for k,v in R.items() if any(v)}

PP=2**61-1
def _rat(x):
    r0,r1,t0,t1=PP,x%PP,0,1
    while r1>2**29: q=r0//r1; r0,r1,t0,t1=r1,r0-q*r1,t1,t0-q*t1
    return Fr(r1,t1)
LIVE=set(); REP={}; MAP={}
def _load():
    A,B=[ [l.split() for l in open('w/T.%d'%m)] for m in (1388,2777)]
    for a,b in zip(A,B):
        s,r,j=int(a[0]),int(a[1]),int(a[2]); REP[s]=r; LIVE.add(s)
        if j<0: continue
        T=[]
        for x in range(N):
            row={}
            for m in range(N+1):
                u,v=int(a[3+x*(N+1)+m]),int(b[3+x*(N+1)+m])
                if m<N:
                    assert u==v
                    if u: row[m]={0:_rat(u)}
                elif u or v: c1=_rat((v-u)*pow(1389,PP-2,PP)); c0=_rat((u-1388*c1.numerator*pow(c1.denominator,PP-2,PP))%PP); row[N]={k:c for k,c in ((0,c1),(1,c0)) if c}   # M -> 1, constant -> z
            T.append(row)
        MAP[s,j]=T
_load()
mask=lambda q:sum(1<<a for a in range(n0) if q[a]>0)
def image(T,q):
    g=[0]*N
    for a in range(n0):
        if q[a]>0: (b,c),=T[a].items(); assert c=={0:1} and b<N; g[b]=q[a]
    v={tuple(g):{0:Fr(1)}}
    for a in range(N):
        for _ in range(max(0,-q[a])):
            w={}
            for x,p in v.items():
                for m,c in T[a].items():
                    y=x if m==N else x[:m]+(x[m]-1,)+x[m+1:]; t=w.setdefault(y,{})
                    for i,s in p.items():
                        for k,r in c.items(): t[i+k]=t.get(i+k,0)+s*r
            v=w
    return {x:p for x,p in ((x,{k:c for k,c in p.items() if c}) for x,p in v.items()) if p}
_memo={}
def canon(f,q):
    """label (host, powers) -> {(host, powers): {power of z: coefficient}}, labels in representative sectors; zero sectors dropped"""
    if (f,q) in _memo: return _memo[f,q]
    s=f<<12|mask(q); o={}
    if s in LIVE:
        if REP[s]==s: o={(f,q):{0:Fr(1)}}
        else:
            h=REP[s]>>12
            for x,p in image(MAP[s,0],q).items():
                for y,r in canon(h,x).items():
                    t=o.setdefault(y,{})
                    for i,a in p.items():
                        for k,b in r.items(): t[i+k]=t.get(i+k,0)+a*b
    o={y:t for y,t in ((y,{k:c for k,c in t.items() if c}) for y,t in o.items()) if t}; _memo[f,q]=o; return o
def raw(f,code,nu):
    """raw relation: {(host,powers): {(e power, z power): coefficient}}"""
    if code<100: return {(f,q):{k:x for k,x in zip(((0,0),(1,0),(0,1)),v) if x} for q,v in ibp(f,nu,code//5,code%5).items()}
    r={(f,nu):{(0,0):Fr(1)}}
    for x,p in image(MAP[f<<12|mask(nu),code-99],nu).items():
        t=r.setdefault((f,x),{})
        for k,c in p.items(): t[0,k]=t.get((0,k),0)-c
    return {x:t for x,t in ((x,{k:c for k,c in t.items() if c}) for x,t in r.items()) if t}
def used(r):
    """insert the maps for all labels outside representative sectors"""
    o={}
    for (f,q),t in r.items():
        for y,p in canon(f,q).items():
            w=o.setdefault(y,{})
            for (a,b),c in t.items():
                for k,d in p.items(): w[a,b+k]=w.get((a,b+k),0)+c*d
    return {y:t for y,t in ((y,{k:c for k,c in t.items() if c}) for y,t in o.items()) if t}
