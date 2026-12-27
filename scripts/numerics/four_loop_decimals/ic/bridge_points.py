"""The two sides of the divergence identity at random points modulo a large prime."""
import random, itertools, sys
from flint import nmod_mat, nmod
p=(1<<61)-1
random.seed(1)
def inv(x): return pow(x,p-2,p)
def sqrtp(x):
    y=pow(x,(p+1)//4,p)
    return y if y*y%p==x%p else None
def point(K,L):
    while 1:
        a=random.randrange(1,p); d=random.randrange(1,p)
        D=(1+d*(1-d)*K+a*(1-a)*L)%p
        disc=(D*D-4*K*L%p*a%p*a%p*d%p*d)%p
        r=sqrtp(disc)
        if r is None: continue
        q=(D-r)*inv(2*K%p*a%p*a%p*d%p*d%p)%p
        return a,d,q
def wtot(a,d,q,K,L,x,parts=(1,1,1,1)):
    I=inv
    t=a*d%p*q%p; e=1-a-d
    m=(L-K*t*t)%p; pl=(L+K*t*t)%p; im=I(m); ip=I(pl)
    qa=q*q%p*(2*K*a*d%p*d%p*q-(1-2*a)*L)%p*im%p
    qd=q*q%p*(2*K*a%p*a%p*d%p*q-(1-2*d)*K)%p*im%p
    ta=(d*q+a*d%p*qa)%p; td=(a*q+a*d%p*qd)%p
    F=d*(1-d);G=a*(1-a)
    i2=I(2);i3=I(3)
    th=(1-t*t%p*i3)*(2*L*ip-1)%p
    Dinv=q*ip%p
    B=(-(1-2*F)*t+(1-2*d)*(2*a-1)%p*t%p*t%p*i2+(1+2*G)*t%p*t%p*t%p*i3-(F-G)*(L*t-K*t%p*t%p*t%p*i3)%p*i2)%p*Dinv%p
    B=4*(B-(x*e*th%p*ta+(1-x)*e*th%p*td))%p
    sg=(d+a*t)%p
    E=16*(1-sg)*d%p*(4*a*q+(1-G*q)*(3+sg*sg%p*K))%p
    A1=e*E%p*q%p*q%p*im%p
    # int_0^q (1-Gy)d(1+a^2y)(4d(1+a^2y)-3)dy
    c=a*a%p
    # (1-Gy)(4d(1+cy)^2-3(1+cy)) = poly
    p0=4*d-3; p1=8*d*c-3*c; p2=4*d*c%p*c
    P=[p0,p1-G*p0,p2-G*p1,-G*p2]
    H=sum(P[i]*pow(q,i+1,p)%p*I(i+1) for i in range(4))*d%p
    A=(A1-16*e*H)*I(8)%p
    S=K+L
    M1=q*I(2*L%p)%p*(64*(S-2)+64*(4-S*S)%p*t%p*ip-32*K*t)%p
    M2=32*(2-K)*(2-L)%p*e%p*q%p*q%p*I(2*L%p)%p*im%p
    return 48*K%p*I(L)%p*A%p, 48*K%p*I(L)%p*B%p, M1, M2, (qa,qd,im,ip)
def basis_eval(a,d,q,K,L,der,mons):
    # returns list of values of d_a(mon), d_d(mon)
    qa,qd,im,ip=der
    t=a*d%p*q%p
    out=[]
    ta=(d*q+a*d%p*qa)%p; td=(a*q+a*d%p*qd)%p
    for comp,(i,j,k,den) in mons:
        ai=pow(a,i,p) if i>=0 else inv(pow(a,-i,p)); dj=pow(d,j,p) if j>=0 else inv(pow(d,-j,p)); qk=pow(q,k,p)
        f=ai*dj%p*qk%p
        if comp==0:
            lg=(i*inv(a)+k*qa*inv(q))%p; tt=ta
        else:
            lg=(j*inv(d)+k*qd*inv(q))%p; tt=td
        if den==1:
            f=f*ip%p; lg=(lg-2*K*t%p*tt%p*ip)%p
        if den==2:
            f=f*im%p; lg=(lg+2*K*t%p*tt%p*im)%p
        out.append(f*lg%p)
    return out
def solve(rows,rhs):
    n=len(rows[0])
    M=nmod_mat(len(rows),n+1,[v for r,b in zip(rows,rhs) for v in (r+[b])],p)
    R,rk=M.rref()
    piv=[];r=0
    for i in range(rk):
        j=next(j for j in range(n+1) if int(R[i,j])!=0); piv.append(j)
    if piv and piv[-1]==n: return None,rk
    sol=[0]*n
    for i,j in enumerate(piv): sol[j]=int(R[i,n])
    return sol,rk
