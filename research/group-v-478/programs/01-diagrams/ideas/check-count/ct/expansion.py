#!/usr/bin/env python3
"""Own expansion of a = F2(x,y,z; M_in, M_out)/(1+F1(x,y,z; M_in, M_out)), M_in = 1+h(x), M_out = 1+h(y), h(t) = -Sigma_shell(t; 1+h(t)).
x counts photons before the external vertex, y behind, z across.  Fnlrc,ab: coefficient of x^l y^r z^c and of (mass shift in)^a (mass shift out)^b.
S n b: n-photon self-energy on the shell with b mass insertions.  Compared with fourloop/w/prod.tsv (names and integers only)."""
import csv,itertools
from collections import defaultdict
N=4
def mul(A,B):
    R=defaultdict(int)
    for (oa,ta),ca in A.items():
        for (ob,tb),cb in B.items():
            o=tuple(i+j for i,j in zip(oa,ob))
            if sum(o)<=N: R[o,tuple(sorted(ta+tb))]+=ca*cb
    return {k:v for k,v in R.items() if v}
def add(A,B,s=1):
    R=defaultdict(int,A)
    for k,v in B.items(): R[k]+=s*v
    return {k:v for k,v in R.items() if v}
ONE={((0,0,0),()):1}
def shift(side): # h as a series in x (side 0) or y (side 1), by iteration
    u=lambda n:(n,0,0) if side==0 else (0,n,0); h={}
    for _ in range(N):
        new={}; p=ONE
        for b in range(N):
            S={(u(n),('S%s%d%d'%('LR'[side],n,b),)):1 for n in range(1,N+1)}
            new=add(new,mul(S,p),-1); p=mul(p,h)
        h=new
    return h
hx,hy=shift(0),shift(1); px=[ONE]; py=[ONE]
for _ in range(N): px.append(mul(px[-1],hx)); py.append(mul(py[-1],hy))
def form(name):
    R={}
    for l,r,c in itertools.product(range(N+1),repeat=3):
        if c<1 or l+r+c>N: continue       # every vertex graph has a photon across; one photon on the outer leg alone is not proper
        for a in range(N-l-r-c+1):
            for b in range(N-l-r-c-a+1):
                R=add(R,mul(mul({((l,r,c),('%s%d%d%d%d%d'%(name,l,r,c,a,b),)):1},px[a]),py[b]))
    return R
F2,F1=form('P'),form('C'); a=F2; t=F2
for _ in range(3): t={k:-v for k,v in mul(t,F1).items()}; a=add(a,t)
cls={}
for (o,f),c in a.items():
    if sum(o)==N: cls.setdefault({(3,1):'1',(2,2):'2'}.get((max(o[:2]),o[2])) if min(o[:2])==0 and o[2] in(1,2) and max(o[:2])>=2 else {1:'3',2:'4',3:'5',4:'6'}[o[2]],{})[o,f]=c
mine={}
for s,d in cls.items():
    for (o,f),c in d.items():
        if len(f)>1: mine[(s,o,f)]=c
print('products in my expansion',len(mine),{s:sum(1 for k in mine if k[0]==s) for s in '123456'},'bare classes',sum(1 for d in cls.values() for (o,f) in d if len(f)==1))
th={}
for r in csv.DictReader(open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/fourloop/w/prod.tsv')),delimiter='\t'):
    th[(r['set'],tuple(map(int,r['L,R,X'].split(','))),tuple(sorted(r['factors'].split())))]=(int(r['integer']),int(r['number']))
print('products in prod.tsv',len(th)); m={k:v for k,v in mine.items()}
for s in '123456':
    A={k:v for k,v in m.items() if k[0]==s}; B={k:v[0] for k,v in th.items() if k[0]==s}
    print('set',s,'mine',len(A),'theirs',len(B),'equal lists and integers',A==B, '' if A==B else ('only mine',[k for k in A if k not in B][:4],'only theirs',[k for k in B if k not in A][:4],'integer differs',[(k,A[k],B[k]) for k in A if k in B and A[k]!=B[k]][:4]))
import sys
with open('expansion.txt','w') as g:
    for k,v in sorted(m.items(),key=lambda x:th.get(x[0],(0,0))[1]):
        P=[f for f in k[2] if f[0]=='P'][0]; SL=[f for f in k[2] if f[:2]=='SL']; SR=[f for f in k[2] if f[:2]=='SR']
        print(th[k][1],v,*P[1:],len(SL),*(c for f in SL for c in f[2:]),len(SR),*(c for f in SR for c in f[2:]),file=g)
with open('expansion_all.txt','w') as g:
    for k,v in sorted(m.items(),key=lambda x:th.get(x[0],(0,0))[1]): print(th[k][1],v,*[('S'+f[1]+f[2:]) if f[0]=='S' else f for f in k[2]],file=g)
