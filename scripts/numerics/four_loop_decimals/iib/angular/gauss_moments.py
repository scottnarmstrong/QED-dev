"""Gaussian moments of the loop momenta, used by the numerators."""
import sys; sys.dont_write_bytecode=True
from flint import fmpq_mpoly_ctx, Ordering, fmpq
import pickle
from fractions import Fraction as F
cg=fmpq_mpoly_ctx.get(('p','q','g','m1','m2','u'),Ordering.lex); p,q,g,m1,m2,u=cg.gens(); one=cg.constant(1)
def d(P,i): return P.derivative(i)
def Dp(P): return d(P,0)-q*u*m1*d(P,3)+g*u*m1*d(P,4)-q*u*u*d(P,5)
def Dq(P): return d(P,1)+g*u*m2*d(P,3)-p*u*m2*d(P,4)-p*u*u*d(P,5)
def Dg(P): return d(P,2)-(q*m2-g*m1)*u*d(P,3)-(p*m1-g*m2)*u*d(P,4)+2*g*u*u*d(P,5)
def D1(P): return q*u*d(P,3)-g*u*d(P,4)
def D2(P): return -g*u*d(P,3)+p*u*d(P,4)
op=[lambda P:-Dp(P)+(2*q*u-m1*m1)*P, lambda P:-Dq(P)+(2*p*u-m2*m2)*P, lambda P:-Dg(P)-(4*g*u+2*m1*m2)*P,
    lambda P:-D1(P)+2*m1*P, lambda P:-D2(P)+2*m2*P]
from functools import lru_cache
@lru_cache(None)
def mom(e):
    for i in range(5):
        if e[i]: f=list(e); f[i]-=1; return op[i](mom(tuple(f)))
    return one
def moment(poly): # {(es,et,ec,eX,eY):coef} -> polynomial in p,q,g,m1,m2,u
    r=cg.constant(0)
    for e,c in poly.items(): r+=mom(e)*fmpq(c.numerator,c.denominator)
    return r
# split by scaling weight k: deg_u*2-deg(p,q,g) = k  (each contraction lowers by one)
def split(P):
    o={}
    for e,c in P.terms():
        k=2*e[5]-e[0]-e[1]-e[2]; o.setdefault(k,{})[e]=c
    return {k:cg.from_dict(v) for k,v in o.items()}
from math import factorial as f
ca=fmpq_mpoly_ctx.get(('al','be','ga','a','b'),Ordering.lex); al,be,ga,a,b=ca.gens()
Us=(a+al)*(b+be)+ga*(a+al+b+be)
pp,qq,gg=a+al+ga,b+be+ga,ga; v1,v2=al+ga,be+ga
M1=qq*v1-gg*v2; M2=pp*v2-gg*v1   # m = M/U
def param(g_):  # g_: {(i,j,k):poly}; returns {power w: (numerator, e)} meaning numerator/U^e * Gamma-form: term contributes N*Gamma(w)/U^e/V^w
    res={}
    for (i,j,k),P in g_.items():
        w0=i+j+k-3+4-4+1          # Gamma(deg+1): measure lambda^4, electrons lambda^{i+j+k-3}, Gaussian lambda^{-4}
        pre=al**(i-1)*be**(j-1)*ga**(k-1)*fmpq(1,f(i-1)*f(j-1)*f(k-1)) if min(i,j,k)>0 else None
        zero=[n for n,x in enumerate((i,j,k)) if x==0]
        if zero: pre=ca.constant(1); 
        if zero:
            for x,y in ((al,i),(be,j),(ga,k)):
                if y>1: pre*=x**(y-1)*fmpq(1,f(y-1))
            w0+=len(zero)     # delta(x) for a missing line: one dimension less, w0 = sum(n)-4 with n1=n2=1
            w0=i+j+k+2-4
        for kk,Q in split(moment(P)).items():
            w=w0-kk; r=res.setdefault(w,{})
            for e,c in Q.terms():
                eu=e[5]+e[3]+e[4]+2
                n=pre*pp**e[0]*qq**e[1]*gg**e[2]*M1**e[3]*M2**e[4]*c
                r[eu]=r.get(eu,ca.constant(0))+n
    out={}
    for w,r in res.items():
        em=max(r); N=ca.constant(0)
        for e,n in r.items(): N+=n*Us**(em-e)
        # cancel U
        while N!=0:
            qn,rm=divmod(N,Us)
            if rm!=0: break
            N=qn; em-=1
        if N!=0: out[w]=(N,em)
    return out
En=qq*v1**2-2*gg*v1*v2+pp*v2**2
if __name__=='__main__':
    G=pickle.load(open('graphs.pkl','rb'))
    for n,x in G.items():
        r=param(x); print(n,{w:(len(N),e,N.total_degree()) for w,(N,e) in r.items()})
