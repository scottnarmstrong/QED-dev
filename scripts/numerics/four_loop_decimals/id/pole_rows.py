"""The tables of the orders for each label, from the rows of Num/Rel/Exist*.lean."""
import re,glob
from functools import lru_cache
import pole_orders as O
src=''.join(open(f).read() for f in sorted(glob.glob(O.W+'Rel/Exist*.lean')))
def get(nm,k):
    i=src.index('def %s%d :'%(nm,k)); i=src.index(':=',i)+2; j=src.index('\n\n',i); return eval(src[i:j].replace('⟨','(').replace('⟩',')').replace('\n',' '))
def data(k):
    U=get('rows',k); u,f=get('tab',k); return U,[tuple(p[0]) for p in u]+[tuple(p[0]) for p in f],u,f
def table(k,nu,Lp=4):
    U,E,_,_=data(k); N=len(nu); row=lambda u,a:sum(x*y for x,y in zip(u,a))+u[N]; D=[all(x==-1 for x in u[:N]) and u[N]==Lp for u in U]
    best={}
    def nxt(v,a): return tuple(min(1,e+row(u,a)) for u,e in zip(U,v))
    P={}
    def go(v):
        if v in P: return P[v]
        if all(d or e>=1 for d,e in zip(D,v)): P[v]=(0,0); return P[v]
        b=None
        for q,(u,e) in sorted(enumerate(zip(U,v)),key=lambda t:(0 if D[t[0]] else 1 if t[1][1]<0 else 2)):
            if e>0 or (not D[q] and e==0 and u[N]==0): continue
            c=1 if (not D[q] and e==0) else 0
            w=c+max([go(nxt(v,a))[0] for a in E if row(u,a)!=0],default=0)
            if b is None or w<b[0]: b=(w,q)
            if b[0]==0: break
        P[v]=b; return b
    v0=tuple(min(1,sum(x*y for x,y in zip(u,nu))+2*u[N]) for u in U); r=go(v0)
    seen={}; st=[v0]
    while st:
        v=st.pop()
        if v in seen: continue
        p,q=seen[v]=P[v]
        if all(d or e>=1 for d,e in zip(D,v)): continue
        st+= [nxt(v,a) for a in E if row(U[q],a)!=0]
    return r[0],seen,v0,D
