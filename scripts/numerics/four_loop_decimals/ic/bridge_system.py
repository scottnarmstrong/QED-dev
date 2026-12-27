"""The linear system for the coefficients of the vector field, with the edge conditions."""
from bridge_edges import *
# faster basis evaluation
def pows(x,n):
    r=[1]
    for _ in range(n): r.append(r[-1]*x%p)
    return r
def beval(a,d,q,K,L,der,mons):
    qa,qd,im,ip=der
    t=a*d%p*q%p; ta=(d*q+a*d%p*qa)%p; td=(a*q+a*d%p*qd)%p
    A=pows(a,12);B=pows(d,12);Q=pows(q,6); ia=inv(a);id_=inv(d);iq=inv(q)
    la=qa*iq%p;ld=qd*iq%p;pa=2*K*t%p*ta%p*ip%p;pd=2*K*t%p*td%p*ip%p
    out=[]
    for c,(i,j,k,den) in mons:
        f=A[i]*B[j]%p*Q[k]%p
        lg=i*ia+k*la if c==0 else j*id_+k*ld
        if den: f=f*ip%p; lg-= pa if c==0 else pd
        out.append(f*lg%p)
    return out
SL=[(e,i,k,den) for e in (0,1,2) for i in range(6) for k in range(5) for den in ((0,1) if e==2 else (0,)) if i+k>0]
def slk(e,i,k,den,x,q,qp,K,L):
    r=0
    if i: r+=i*pow(x,i-1,p)*pow(q,k,p)
    if k: r+=pow(x,i,p)*k*pow(q,k-1,p)*qp
    if den:
        G=x*(1-x);t=G*q%p;tp=((1-2*x)*q+G*qp)%p;ip=inv((L+K*t*t)%p)
        r=(r-pow(x,i,p)*pow(q,k,p)%p*2*K*t%p*tp%p*ip)%p*ip
    return r%p
def system(mons,K,L,N,Ne):
    n=len(mons);rows=[];rhs=[];z=[0]*(3+len(SL));iL=inv(L);S=K+L
    for _ in range(N):
        a,d,q=point(K,L)
        A0,B0,M1,M2,der=wtot(a,d,q,K,L,1)
        rows.append(beval(a,d,q,K,L,der,mons)+z); rhs.append((A0+B0+M1+M2)%p)
    def sl(e,x,q,qp):
        return [ (slk(*s,x,q,qp,K,L)+slk(*s,(1-x)%p,q,-qp,K,L))%p if s[0]==e else 0 for s in SL]
    er=[[],[],[]]
    for _ in range(Ne):
        d=random.randrange(1,p); q=L*inv(1+d*(1-d)*K)%p
        er[0].append(([(mval(m,0,d,q,K,L)+mval(m,0,1-d,q,K,L))%p if m[0]==0 else 0 for m in mons]+[2,0,0]+sl(0,d,q,-q*q*(1-2*d)*K%p*iL%p),96*q*iL%p))
        a=random.randrange(1,p); q=L*inv(1+a*(1-a)*L)%p
        er[1].append(([(mval(m,a,0,q,K,L)+mval(m,1-a,0,q,K,L))%p if m[0]==1 else 0 for m in mons]+[0,2,0]+sl(1,a,q,-q*q*(1-2*a)%p),96*q*iL%p))
        a,d,q,G=edgept(K,L); g=1-2*a
        qp=(S*g*q-2*K*G*g%p*q*q)%p*inv((2*K*G*G*q-1-G*S)%p)%p
        er[2].append(([(mval(m,a,d,q,K,L)+mval(m,d,a,q,K,L))%p for m in mons]+[0,0,p-2]+sl(2,a,q,qp),-16*(1-4*G)*(K*G*q*q-S*q)%p*iL%p))
    return rows,rhs,er
