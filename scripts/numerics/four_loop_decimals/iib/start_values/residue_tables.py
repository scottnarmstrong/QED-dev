"""Residue tables of the system used for the expansion at infinity. Writes sys10.pkl."""
import pickle, sympy as sp
from fuchs_matrix import build,S,U,al
iq=sp.symbols('iq')   # 1/sqrt(s(s+4))
M9=build();n=10;ix=[0,2,3,4,5,6,7,8,9]
M=sp.zeros(n,n)
for i in range(9):
    for j in range(9):M[ix[i],ix[j]]=M9[i,j]
M[1,1]=-1/U
# double pole at t=0 in column 0 -> tau/t
for i in range(n):
    e=M[i,0]
    if e==0:continue
    r=sp.cancel(sp.together(e*U**2)).subs(U,0)
    if r!=0:M[i,1]+=sp.factor(r)/U;M[i,0]=sp.factor(sp.cancel(sp.together(e-r/U**2)))
lam=S**2-2*S*U+8*S+U**2+8*U+16
P={'0':U,'4':U+4,'q':U+S+4,'s':U-S}
R={};tot_=sp.zeros(n,n)
for k,f in P.items():
    at=sp.solve(f,U)[0];R[k]=(M*f).applyfunc(lambda e:sp.factor(sp.cancel(sp.together(e)).subs(U,at)));tot_+=R[k]/f
rest=(M-tot_).applyfunc(lambda e:sp.cancel(sp.together(e)))
C=sp.zeros(n,n);L0=sp.zeros(n,n);L1=sp.zeros(n,n)
for i in range(n):
    for j in range(n):
        e=rest[i,j]
        if e==0:continue
        if sp.degree(sp.denom(e),U)==0:
            assert sp.degree(sp.numer(e),U)==0,(i,j,e);C[i,j]=sp.factor(e)
        else:
            N=sp.Poly(sp.cancel(sp.together(e*lam)),U);assert N.degree()<=1,(i,j,e);L0[i,j]=sp.factor(N.nth(0));L1[i,j]=sp.factor(N.nth(1))
for k in R:print(k,'rank',R[k].rank(),{(i,j):R[k][i,j] for i in range(n) for j in range(n) if R[k][i,j]!=0})
print('C',{(i,j):C[i,j] for i in range(n) for j in range(n) if C[i,j]!=0})
print('L0',{(i,j):L0[i,j] for i in range(n) for j in range(n) if L0[i,j]!=0});print('L1',{(i,j):L1[i,j] for i in range(n) for j in range(n) if L1[i,j]!=0})
# rho
tot=pickle.load(open('../angular/tot.pkl','rb'))
F={(0,0,1):4,(0,0,2):5,(0,-1,1):6,(1,0,1):7,(0,1,1):8,(1,1,1):9};c=[sp.Integer(0)]*n;h=sp.Rational(1,2)
for m,e in tot.items():
    if m in F:c[F[m]]+=e
    elif m==(-1,0,1):c[6]+=e;c[0]+=e*(S-U)/U
    elif m==(0,0,0):c[0]+=e
    elif m==(1,0,0):c[0]+=al*e
    else:
        f=al if m==(1,1,0) else 1
        c[2]+=f*e*h;c[0]-=f*e*h
def loc(x,a1,a2,a3):return [2*x*(2*x+5)/3*a2-2*(4*x+3)/3*a1+sp.Rational(4,3), -(x-2)*(x+2)*a2+2*(x-1)*a1-1,(x-2)*a1-1,-8*x*(2*x+5)/3*a3+20*x/3*a2-4*a1/3]
g=sp.symbols('g');ls=loc(S,al,al*iq,iq**3);lt=loc(U,(g-1)/2,(1-g*U/(U+4))/(2*U),g/(U*(U+4)**2))
L=sp.expand(ls[0]*lt[1]+ls[1]*lt[0]+ls[3]*lt[2]+ls[2]*lt[3]);c[2]-=L.coeff(g,1)/4;c[0]-=L.coeff(g,0)/4
D=S*(S+4)**2*U*(U+4)**2*(S+U+4)*(S-U)
rho=[]
for i in range(n):
    e=sp.cancel(sp.together(c[i]*S*U));nu,de=sp.fraction(e)
    # denominators as factor lists
    rho.append((sp.Poly(sp.expand(nu),U),sp.factor(de)));print('rho',i,sp.factor(de),'deg',sp.degree(nu,U))
pickle.dump(dict(R=R,C=C,L0=L0,L1=L1,rho=rho,M=M),open('sys10.pkl','wb'))
