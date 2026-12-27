"""Operators, vanishing sectors and target of a pair (family, massive photon).

usage: relations.py FAMILY PHOTON     writes ibp/TAG.in and the graph polynomials ibp/TAG.uf
"""
import pickle, sys
import paths
from fractions import Fraction as F
import sympy as sp
f=sys.argv[1]; ph=int(sys.argv[2]); tag=f+str(ph)
mom,ms,T,comp=paths.families()[f]
# D_i = l_i^2 - m_i (Kira), photon ph: l^2 - T.   constants: '1' and 'T'
N=9
pairs=[(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,2),(2,3)]
rows=[]; const1=[]; constT=[]
for i in range(N):
    l=mom[i]; r=[]
    for a,b in pairs: r.append(l[a]*l[b]*(1 if a==b else 2))
    rows.append(r); const1.append(l[3]**2-ms[i]); constT.append(-1 if i==ph else 0)
A=sp.Matrix(rows); Ai=A.inv()
# sp_k = sum Ai (D - c1 - cT*T)
SP={}
for k,(a,b) in enumerate(pairs):
    co=[F(int(Ai[k,i].p),int(Ai[k,i].q)) for i in range(N)]
    c1=-sum(co[i]*const1[i] for i in range(N)); cT=-sum(co[i]*constT[i] for i in range(N))
    SP[(a,b)]=SP[(b,a)]=co+[c1,cT]
SP[(3,3)]=[F(0)]*N+[F(1),F(0)]
ops=[]
for i in range(3):
    for v in range(4):
        terms=[]
        if v==i: terms.append(((0,)*N,-1,1,0))   # d * I
        for j in range(N):
            if mom[j][i]==0: continue
            e=[F(0)]*(N+2)
            for b in range(4):
                if mom[j][b]:
                    s=SP[(v,b)]
                    e=[x+mom[j][b]*y for x,y in zip(e,s)]
            for q in range(N+2):
                if e[q]==0: continue
                sh=[0]*N; sh[j]+=1; lab=0
                if q<N: sh[q]-=1
                elif q==N+1: lab=1
                c=-2*mom[j][i]*e[q]; assert c.denominator==1,(c)
                terms.append((tuple(sh),j,int(c),lab))
        ops.append(terms)
# zero sectors by the scaling criterion
x=sp.symbols('x0:9')
def UF(sub):
    M=sp.zeros(3,3); Q=sp.zeros(3,1); J=0
    for i in sub:
        l=mom[i]
        for a in range(3):
            for b in range(3): M[a,b]+=x[i]*l[a]*l[b]
            Q[a]+=x[i]*l[a]*l[3]
        J+=x[i]*(l[3]**2-ms[i]-(sp.Symbol('T') if i==ph else 0))
    U=sp.expand(M.det())
    if U==0: return None
    Fp=sp.expand((Q.T*M.adjugate()*Q)[0]-U*J)
    return U,Fp
zero=[]; info={}
for idm in range(1<<N):
    sub=[i for i in range(N) if idm>>i&1]
    if len(sub)<3: zero.append(1); continue
    r=UF(sub)
    if r is None: zero.append(1); continue
    U,Fp=r; ex=set()
    for P in (U,Fp):
        if P!=0:
            for m,_ in sp.Poly(P,*[x[i] for i in sub],domain='ZZ[T]' if ph>=0 else 'ZZ').terms(): ex.add(m)
    ex=list(ex); MM=sp.Matrix(ex); 
    # solvable k.e=1 ?
    import numpy as np
    E=np.array(ex,float); k,res,rk,_=np.linalg.lstsq(E,np.ones(len(ex)),rcond=None)
    z=np.abs(E@k-1).max()<1e-9
    zero.append(1 if z else 0)
    if not z: info[idm]=(str(U),str(Fp))
pickle.dump(info,open(paths.IBP/(tag+'.uf'),'wb'))
# targets
tot={}
for nu,c in list(T.items())+[(tuple(n),c) for n,c in comp['completion']]:
    nu=list(nu); a=1-nu[ph] if ph>=0 else 0
    assert a>=0
    for k in range(a+1):
        m=nu[:]
        if ph>=0: m[ph]=1-k
        b=sp.binomial(a,k) if ph>=0 else 1     # (D+T)^a = sum C(a,k) D^k T^(a-k)
        for dd,cc in enumerate(c):
            if cc: key=(tuple(m),dd,a-k if ph>=0 else 0); tot[key]=tot.get(key,0)+int(cc)*int(b)
tot={k:v for k,v in tot.items() if v and not zero[sum(1<<i for i in range(N) if k[0][i]>0)]}
with open(paths.IBP/(tag+'.in'),'w') as g:
    g.write(f"{len(ops)}\n")
    for t in ops:
        g.write(f"{len(t)}\n")
        for sh,j,c,lab in t: g.write(' '.join(map(str,sh))+f" {j} {c} {lab}\n")
    g.write(' '.join(map(str,zero))+'\n')
    g.write(f"{len(tot)}\n")
    for (n,e,t),c in tot.items(): g.write(' '.join(map(str,n))+f" {e} {t} {c}\n")
import collections
st=collections.Counter()
labs={k[0] for k in tot}
for n in labs:
    t=sum(a>0 for a in n); st[(t,sum(a-1 for a in n if a>0),sum(-a for a in n if a<0))]+=1
mx={}
for (t,r,s) in st: mx.setdefault(t,[0,0]); mx[t]=[max(mx[t][0],r),max(mx[t][1],s)]
print(tag,'nonzero sectors',zero.count(0),'target labels',len(labs),'max (dots,num) by t',mx)
