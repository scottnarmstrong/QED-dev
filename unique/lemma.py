# random integer weights: (i) one basis B optimal for v,v+,v-; (ii) v polar => v+,v- polar; (iii) every v>=0 polar; (iv) base point b in D(kappa) with s=kappa b+eps: s.v>kappa*min(h,f)
import random
from ana import *
rg=random.Random(4)
for x in PH:
    n,L,U,F,_=fam(x); Ul=list(U);Fl=list(F); c=[0]*5; tot=0
    b=[Fr(sum(e[i] for e in Ul),len(Ul)) for i in range(n)]
    for t in range(6000):
        v=[rg.choice((-4,-3,-2,-1,-1,0,0,1,1,2,3)) for _ in range(n)]
        if t%2:   # aim at polar mixed weights: soft photon with its lines + small others
            l=rg.randrange(L); v=[min(q,1) if q>0 else 0 for q in v]; v[l]=-2*rg.randint(1,2)
            for e in range(L,n):
                if rg.random()<.5: v[e]=v[l]//2 if rg.random()<.7 else 0
        p=[max(q,0) for q in v]; m=[min(q,0) for q in v]; h=lambda w:mn(Ul,w); f=lambda w:mn(Fl,w)
        c[0]+=not any(dot(B,v)==h(v) and dot(B,p)==h(p) and dot(B,m)==h(m) for B in Ul); c[2]+=f(p)<h(p)
        if f(v)>=h(v) and any(p) and any(m): tot+=1; c[1]+=f(m)<h(m)
        if any(m) and not h(m)<0: c[3]+=1
        if len(set(v))>1: c[4]+=not dot(b,v)>h(v)
    print(x,'mixed polar weights',tot,'failures (i,ii,iii,h(v-)<0,b strict)',c,flush=True)
