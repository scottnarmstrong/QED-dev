"""Values of the 54 functions near an end, used by end_start_vector.py (executed as text)."""
import sys,pickle;AT=int(sys.argv[1]);import os
_here=os.getcwd();os.chdir('../start_values');sys.path.insert(0,os.getcwd());_argv=sys.argv
exec(open('transport54.py').read().split("u0=arb(1)/3;P,G0")[0])
os.chdir(_here);sys.argv=_argv
from flint import arb_mat
from fractions import Fraction as Fr
import numpy as np
n=54;ctx.prec=1500;d=pickle.load(open('S_exact_%d.pkl'%AT,'rb'));F=lambda z:(lambda q:arb(q.numerator)/q.denominator)(Fr(z));mat=lambda L:arb_mat(n,n,[F(z) for z in L])
Sk=[mat(m) for m in d['Sk']];ev=[Fr(z) for z in d['ev']];Lam=mat(d['Lam']);S=d['S'];Qp=float(Fr(d['Q']));mu0={0:lambda N:N-6,1:lambda N:Fr(2*N-31,2)}[AT]
e_nil=lambda t:(lambda r:r)(sum_exp(t))
def sum_exp(t):
    c=arb_mat(n,n,[int(i==j) for i in range(n) for j in range(n)]);r=c
    for m in range(1,8):c=Lam*c*(t/m);r=r+c
    return r
dg=lambda x,s:arb_mat(n,n,[(x.log()*F(s*ev[i])).exp() if i==j else 0 for i in range(n) for j in range(n)])
fl=lambda M:np.array([[float(abs(M[i,j])) for j in range(M.ncols())] for i in range(M.nrows())])
R0=None
def Amat(x):
    u=x if AT==0 else 1-x;j_=-(1-u*u)/(u*u)*(1 if AT==0 else -1);A=arb_mat(n,n)
    for i,j,a,b in Mf:A[i,j]=arb_poly(a)(u)/arb_poly(b)(u)*j_*x
    s=(1-u)**2/u;sg=(1-u*u)/u;L=-u.log();R=(-arb(5)/9+4/(3*s)+(1-2/s)*sg*L/s/3)/s
    r=arb_mat(1,n)
    for j,a,b in Gf:r[0,j]=arb_poly(a)(u)/arb_poly(b)(u)*R*j_
    return A,r
def data(x,N):
    A,r=Amat(x);Sx=arb_mat(n,n);D=arb_mat(n,n)
    for k in range(N):t=Sk[k]*x**(k-S);Sx=Sx+t;D=D+t*(k-S)
    Xp=dg(x,1)*sum_exp(x.log());Xm=sum_exp(-x.log())*dg(x,-1);Si=Sx.inv()
    # c=Xm S Z, x d/dx Xm = -Xm*(resonant Lam(x)) which equals: x Xm' computed from Lam and ev
    E=arb_mat(n,n,[F(ev[i]) if i==j else 0 for i in range(n) for j in range(n)]);xXm=(Lam*Xm+sum_exp(-x.log())*E*dg(x,-1))*(-1)
    H=(xXm*Sx+Xm*(D+Sx*A))*Si*Xp;return H,r*Si*Xp,Si,Xm*Sx
