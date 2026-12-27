"""Checks the certificate as a polynomial identity and computes the cofactor; writes bridge_quotient.pkl."""
import pickle,sys
from fractions import Fraction
from flint import fmpq_mpoly_ctx, Ordering, fmpq
ctx=fmpq_mpoly_ctx.get(['a','d','q','K','L','im','ip'],Ordering.lex)
a,d,q,K,L,im,ip=ctx.gens()
cert=pickle.load(open('bridge_certificate.pkl','rb'))
F=d*(1-d);G=a*(1-a);D=1+F*K+G*L;t=a*d*q;e=1-a-d
# im = 1/m, m=L-K t^2 ; ip = 1/p, p = D q ; everything multiplied by K L^? (polynomial after *K*L)
def co(c): # times K*L
    r=0*a
    for (i,j),v in c.items(): r+=fmpq(v.numerator,v.denominator)*K**(i+1)*L**(j+1)
    return r
qa_=q**2*(2*K*a*d**2*q-(1-2*a)*L); qd_=q**2*(2*K*a**2*d*q-(1-2*d)*K)   # times 1/m
m=L-K*t**2; pp=L+K*t**2
def frac(n,ma,pb): return (n,ma,pb)
S=0*a # numerator over m^1 p^2, times K L
def add(n,ma,pb,s=1):
    global S
    S+=s*n*m**(1-ma)*pp**(2-pb)
for key,c in cert.items():
    if isinstance(key,str): continue
    comp,(i,j,k,den)=key; C=co(c)
    f=C*a**i*d**j*q**k
    if comp==0:
        if i: add(C*i*a**(i-1)*d**j*q**k,0,den)
        if k: add(C*a**i*d**j*k*q**(k-1)*qa_,1,den)
        if den:
            # p = L+K t^2 ; dp = 2 K t (d q + a d qa)
            add(f*2*K*t*d*q,0,2,-1); add(f*2*K*t*a*d*qa_,1,2,-1)
    else:
        if j: add(C*j*a**i*d**(j-1)*q**k,0,den)
        if k: add(C*a**i*d**j*k*q**(k-1)*qd_,1,den)
        if den:
            add(f*2*K*t*a*q,0,2,-1); add(f*2*K*t*a*d*qd_,1,2,-1)
divPQ=S
S=0*a
# W : 48 K/L -> times K L : 48 K^2
A=a; 
numA=16*d*(1-d*(1+a**2*q))*(4*a*q+(1-G*q)*(3+(d*(1+a**2*q))**2*K))
c48=48*K**2
add(c48*e*numA*q**2/8,1,0)
y=q
prim=-16*e*d*((4*d-3)*y+((8*d-3)*a**2-(4*d-3)*G)*y**2/2+(4*d*a**4-(8*d-3)*a**2*G)*y**3/3-4*d*a**4*G*y**4/4)
add(c48*prim/8,0,0)
def cp(a,d,t): return 16*(t**3/3+t**2/2-t+2*(d*(1-d)*t-(d*(1-a)+a*(1-d))*t**2/2+a*(1-a)*t**3/3))+8*((a-d)*(1-a-d))*(L*t-K*t**3/3)
vt=cp(a,1-d,t)-cp(a,d,-t)-cp(1-a,1-d,-t)+cp(1-a,d,t)
add(c48*vt/16*q,0,1)
# e/4 * angleSlope * t_a, angleSlope = 16 (t^2/3-1) m/p ; t_a = d q + a d qa/m
add(c48*e*4*(t**2/3-1)*m*(d*q),0,1); add(c48*e*4*(t**2/3-1)*a*d*qa_,0,1)
Sg=K+L
add(K*q/2*(64*(Sg-2)-32*K*t),0,0); add(K*q/2*64*(4-Sg**2)*t,0,1)
add(16*K*(2-K)*(2-L)*e*q**2,1,0)
W=S
N=W-divPQ
rel=K*t**2-D*q+L
quo,rem=divmod(N,rel)
print('terms',len(N.to_dict()),'rem',len(rem.to_dict()),'quo',len(quo.to_dict()),N.degrees())
pickle.dump({'q':str(quo)},open('bridge_quotient.pkl','wb'))
S0=0*a
print(max(sum(k) for k in quo.to_dict()))
# split of the quotient and the parts
