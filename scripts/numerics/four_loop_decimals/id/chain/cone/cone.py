"""Cone decomposition certificates."""
import math
def dot(u,v):return sum(a*b for a,b in zip(u,v))
def cert(n,Lp,ex,U):
    """ex: exponents, U: rows (mu,-m). Returns the rows with the start rows added, and the steps."""
    e=lambda j,k=1:tuple(k if i==j else 0 for i in range(n))
    u0=[tuple([-1]*n+[Lp])]+[e(i)+(0,) for i in range(n)];V=[tuple([0]*n+[1])]+[e(i,Lp)+(1,) for i in range(n)]
    US=list(u0);steps=[];rest=[u for u in U if u not in u0]
    Z={v:frozenset(k for k,u in enumerate(US) if dot(u,v)==0) for v in V}
    while rest:
        best=min(rest,key=lambda p:sum(dot(p,v)>0 for v in V)*sum(dot(p,v)<0 for v in V));rest.remove(best);p=best;k=len(US);W=[]
        P=[v for v in V if dot(p,v)>0];M=[v for v in V if dot(p,v)<0]
        for a in P:
            for b in M:
                c=Z[a]&Z[b]
                if len(c)<n-1 or any(v!=a and v!=b and c<=Z[v] for v in V):continue
                x,y=dot(p,a),-dot(p,b);w=[y*s+x*t for s,t in zip(a,b)];g=math.gcd(*w);W.append(tuple(t//g for t in w))
        W=sorted(set(W));US.append(p);steps.append((p,W));V=[v for v in V if dot(p,v)>=0]+W
        Z={v:frozenset(k for k,u in enumerate(US) if dot(u,v)==0) for v in V}
    T={tuple(a)+(1,) for a in ex}
    assert set(V)<=T,(len(set(V)-T),list(set(V)-T)[:3]);return u0,steps,V
