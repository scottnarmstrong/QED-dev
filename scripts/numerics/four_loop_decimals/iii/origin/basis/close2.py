from lat import *
import sys
T0=1234567;m=8;K=5
fin=pickle.load(open('fin.pkl','rb'));N=len(G)
def loadF(k):
    F={}
    for t in ('a0','a1','c0','c1'):
        if False: pass
        else:
            L=[l for l in open('f'+t+'.tu') if l.startswith(('W','TARGET'))]; n=[i for i,l in enumerate(L) if l.startswith('TARGET')]+[None]; L=L[n[k]:n[k+1]]
        for l in L:
            if l.startswith('W'):
                w,d=parse(l); F[t,tuple(map(int,w[1:].split(',')))]=d
    return F
AS=[];CS=[];VS=[];lab=[(r,l,z) for (r,m0),(z,L) in fin.items() for l in L]
for k in range(K):
    T=T0+k*q**m; D=load('.tu',k); A,c=globalize(D,T); AS.append(A);CS.append(c);F=loadF(k)
    VS.append([{g:e*X(1,z,INF) for g,e in lin_global(globalize.conv,r,F[r,l]).items()} for r,l,z in lab])
print('low',len(LOW))
# derivative weights at the nodes
from fractions import Fraction as Q
def dw(j):
    out=[]
    for i in range(K):
        if i!=j:
            p=Q(1)
            for a in range(K):
                if a not in(i,j): p*=Q(j-a,i-a)
            out.append(p/(i-j))
        else: out.append(sum((Q(1,j-a) for a in range(K) if a!=j),Q(0)))
    return [I(x.numerator)*I(x.denominator).inv()*X(1,-m,INF) for x in out]
W=[dw(j) for j in range(K)]
AR=[]
for A in AS:
    r=collections.defaultdict(list)
    for (i,j),e in A.items(): r[i].append((j,e))
    AR.append(r)
def deriv(v):   # v: list over the nodes of vectors
    o=[]
    for j in range(K):
        d={}
        for g in set().union(*[set(x) for x in v]):
            s=Z
            for i in range(K):
                if g in v[i]: s=s+W[j][i]*v[i][g]
            s=X(s.u*q**0,s.v,min(s.a,m*(K-1)-2)) if s.a>m*(K-1)-2 else s
            d[g]=s
        for g,e in v[j].items():
            for h,x in AR[j].get(g,()): d[h]=d[h]+e*x if h in d else e*x
        o.append({g:e for g,e in d.items()})
    return o
if __name__=='__main__':
    gens=[[VS[k][i] for k in range(K)] for i in range(len(lab))]
    B=hermite([g[0] for g in gens],N); print('index',sum(p[i].v for i,p in B),len(B),flush=True)
    new=gens; allg=list(gens)
    w=dict(zip('abcdghij',(1,2,1,2,1,1,1,1)))
    for step in range(1,7):
        new=[deriv(v) for v in new]; new=[v for v in new if v[0]]
        out=0;keep=[]
        for v in new:
            x=coords(v[0],B); mn=min([e.v for e in x if e.u],default=0); pr=min(e.a for e in v[0].values())
            if mn<0: out+=1
        allg+=new
        B=hermite([g[0] for g in allg],N); print('step',step,'outside',out,'index',sum(p[i].v for i,p in B),'precision',min(e.a for v in new for e in v[0].values()),flush=True)
        tot={}
        for t in TAGS:
            for i,e in CS[0][t].items():
                e=e*I(w[t[0]]); tot[i]=tot[i]+e if i in tot else e
        x=coords(tot,B); print('total',sorted(collections.Counter(e.v for e in x if e.u).items()),flush=True)
        if not out: break
