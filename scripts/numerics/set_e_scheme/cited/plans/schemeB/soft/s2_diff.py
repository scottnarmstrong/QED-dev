"""int int 8(B-J1J2-2J1U2-2U1J2) da1 da2 at d=4, against 8-2 pi^2 (ASSEMBLY 3.2: S2 - S1^2/2 in DR)."""
import numpy as np, sys
n,m,Lm=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]); X,W=np.polynomial.legendre.leggauss(n); t=(X+1)/2; Y,Q=np.polynomial.legendre.leggauss(m)
def ax(s): return s*t/(1-t),W/2*s/(1-t)**2
G=lambda k:[1,1,1,2][k]
def lab(i,j,k,a1,a2):
    s1,s2,s3=min(a1,a1**.5),min(a2,a2**.5),min(min(a1,a2),min(a1,a2)**.5); A=[]
    for q,s in ((i,s1),(j,s2),(k,s3)):
        if q: u,w=ax(s); A.append((u,w*u**(q-1)/G(q)))
        else: A.append((np.zeros(1),np.ones(1)))
    r,s_,z=A[0][0][:,None,None],A[1][0][None,:,None],A[2][0][None,None,:]; det=a1*a2+a1*(s_+z)+a2*(r+z)+r*s_+r*z+s_*z
    a,c=a1+r+z,a2+s_+z; u,v=r+z,s_+z; Ph=(c*u*u-2*z*u*v+a*v*v)/det
    return np.einsum('i,j,k,ijk->',A[0][1],A[1][1],A[2][1],np.exp(-Ph)/det**2)
def JU(a):
    u,w=ax(min(a,a**.5)); e=np.exp(-u*u/(a+u)); return np.sum(w*u*e/(a+u)**2),np.sum(w*u*u*e/(a+u)**3)
g=np.exp(Y*Lm); tot=0
ju=[JU(a) for a in g]
for p in range(m):
    for q in range(p+1):
        a1,a2=g[p],g[q]; f=lambda i,j,k:lab(i,j,k,a1,a2); (J1,U1),(J2,U2)=ju[p],ju[q]
        B=2*(f(2,1,1)+f(1,1,2)+f(1,2,1))+2*(f(3,0,1)-f(3,1,0))+2*(f(0,3,1)-f(1,3,0))+f(2,0,2)+f(0,2,2)
        tot+=(1 if p==q else 2)*Q[p]*Q[q]*Lm*Lm*a1*a2*8*(B-J1*J2-2*J1*U2-2*U1*J2)
print('nodes',n,m,'range e^+-%g'%Lm,tot,' 8-2pi^2 =',8-2*np.pi**2)
