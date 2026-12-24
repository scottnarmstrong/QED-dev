"""normalization of own Graph traces against dcompB full labels (target+completion), random points mod P"""
import random,sys
from core import *
from lower import Graph
G={'h':([(0,),(0,1),(0,),(0,2),(0,)],[0,1,1,2,2,0]),'b':([(0,),(0,1),(1,),(1,2),(1,)],[0,1,0,2,2,1]),'e':([(0,),(0,1),(0,),(0,2),(2,)],[0,1,1,2,0,2])}
def own_val(N,g,s,d):
    tot=0
    for key,pol in N.items():
        v=0
        for e,c in pol.to_dict().items():
            m=int(c.p)*iv(int(c.q))*pow(d,int(e[0]),P)
            for nm,x in zip(g.R.names()[1:],e[1:]): m=m*pow(s[nm],int(x),P)
            v+=m
        den=1
        for q in key:
            dq=(1-2*sum(s['s%dp'%i] for i in q)+sum(s['s%d%d'%(min(i,j),max(i,j))] for i in q for j in q))-1
            den=den*dq%P
        tot+=v*iv(den)
    for i in range(3): tot=tot*iv(s['s%d%d'%(i,i)])
    return tot%P
def lab_val(x,s,d):
    _,_,C,M=common.kin(FAM.index(x)); L=family(x); Dv=[]
    for i in range(9):
        c=C[i]; v=0
        for a in range(4):
            for b in range(4):
                if c[a]*c[b]:
                    if a==3 and b==3: v+=c[a]*c[b]
                    elif a==3: v+=c[a]*c[b]*s['s%dp'%b]
                    elif b==3: v+=c[a]*c[b]*s['s%dp'%a]
                    else: v+=c[a]*c[b]*s['s%d%d'%(min(a,b),max(a,b))]
        Dv.append((v-M[i])%P)
    tot=0
    for l,cf in L.items():
        m=ev(cf,d)
        for D_,n in zip(Dv,l): m=m*pow(D_,-n,P) if n>0 else m*pow(D_,-n,P)
        tot+=m
    return tot%P
for x in sys.argv[1:]:
    seg,vert=G[x]; g=Graph(3,seg,vert); N=g.run('p')
    for t in range(2):
        s={nm:random.randrange(P) for nm in g.R.names()[1:]}; d=random.randrange(P)
        a,b=own_val(N,g,s,d),lab_val(x,s,d); r=a*iv(b)%P; print(x,'own/labels',r if r<10**6 else r-P, 'or 1/',iv(r) if iv(r)<10**6 else iv(r)-P)
