"""The values of the vector field on the edges of the triangle (modulo a prime)."""
from bridge_interpolation import *
import time,pickle
def mval(m,a,d,q,K,L):
    c,(i,j,k,den)=m
    t=a*d%p*q%p
    f=pow(a,i,p)*pow(d,j,p)%p*pow(q,k,p)%p
    if den==1: f=f*inv((L+K*t*t)%p)%p
    return f
def edgept(K,L):
    while 1:
        a=random.randrange(1,p);d=(1-a)%p
        G=a*d%p
        D=(1+G*(K+L))%p; r=sqrtp((D*D-4*K*L%p*G%p*G)%p)
        if r is None: continue
        return a,d,(D-r)*inv(2*K*G%p*G%p)%p,G
def system(mons,K,L,N,Ne=40):
    # unknown: mons, c1,c2,c3
    n=len(mons);rows=[];rhs=[]
    for _ in range(N):
        a,d,q=point(K,L)
        A0,B0,M1,M2,der=wtot(a,d,q,K,L,1)
        rows.append(basis_eval(a,d,q,K,L,der,mons)+[0,0,0]); rhs.append((A0+B0+M1+M2)%p)
    iL=inv(L)
    for _ in range(Ne):
        d=random.randrange(1,p); q=L*inv(1+d*(1-d)*K)%p
        rows.append([mval(m,0,d,q,K,L) if m[0]==0 else 0 for m in mons]+[1,0,0]); rhs.append(48*q*iL%p)
        a=random.randrange(1,p); q=L*inv(1+a*(1-a)*L)%p
        rows.append([mval(m,a,0,q,K,L) if m[0]==1 else 0 for m in mons]+[0,1,0]); rhs.append(48*q*iL%p)
        a,d,q,G=edgept(K,L)
        rows.append([mval(m,a,d,q,K,L) for m in mons]+[0,0,p-1]); rhs.append(-8*(1-4*G)*(K*G*q*q-(K+L)*q)%p*iL%p)
    return rows,rhs
def solord(rows,rhs,order):
    s,rk=solve([[r[i] for i in order] for r in rows],rhs)
    if s is None: return None,rk
    o=[0]*len(order)
    for i,v in zip(order,s): o[i]=v
    return o,rk
