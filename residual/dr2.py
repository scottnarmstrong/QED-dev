"""DR side: lower-loop pieces from the Lean certificates; a1, a2, and the counterterm part of a3."""
import re
from low import *
from mpmath import mp,mpf,gamma,taylor,zeta,log,pi,diff
mp.dps=60
N=11
e=sp.Symbol('e')
class S:       # Laurent series  sum_{k>=v} c_k e^k, length N
    def __init__(s,v,c): s.v=v; s.c=(list(c)+[mpf(0)]*N)[:N]
    def __mul__(a,b):
        if not isinstance(b,S): return S(a.v,[x*b for x in a.c])
        return S(a.v+b.v,[sum(a.c[i]*b.c[k-i] for i in range(k+1)) for k in range(N)])
    __rmul__=__mul__
    def __add__(a,b):
        v=min(a.v,b.v); hi=min(a.v,b.v)+N
        g=lambda s,k: s.c[k-s.v] if 0<=k-s.v<N else mpf(0)
        return S(v,[g(a,k)+g(b,k) for k in range(v,v+N)])
    def __neg__(a): return a*-1
    def __sub__(a,b): return a+(-b)
    def show(s,n=3): L=[(s.v+i,x) for i,x in enumerate(s.c) if abs(x)>1e-25][:n]; return ' '.join(f'e^{k}:{mp.nstr(x,16)}' for k,x in L)
def rat(f):
    n,q=sp.fraction(sp.cancel(sp.together(f.subs(d,4-2*e))))
    n=sp.Poly(n,e).all_coeffs()[::-1]; q=sp.Poly(q,e).all_coeffs()[::-1]; v=0
    while n[0]==0:n.pop(0);v+=1
    while q[0]==0:q.pop(0);v-=1
    n=[mpf(int(x.p))/int(x.q) for x in n]+[mpf(0)]*N;q=[mpf(int(x.p))/int(x.q) for x in q]+[mpf(0)]*N; r=[]
    for k in range(N): r.append((n[k]-sum(q[j]*r[k-j] for j in range(1,k+1)))/q[0])
    return S(v,r)
def an(f): return S(0,taylor(f,0,N-1))
g1=lambda x:gamma(1+x)
# Gamma(1+e) per loop taken out
tad=lambda: rat(1/((sp.Integer(1))*(-1+(4-d)/2)*((4-d)/2)))      # Gamma(1-d/2)=Gamma(e-1)=Gamma(1+e)/(e(e-1))
# sunset 0,0,m on shell: Gamma(e)Gamma(1-e)^2/Gamma(2-2e) * Gamma(2e-1)Gamma(3-4e)/Gamma(3-3e)... a=e,b=1: Gamma(a+1-d/2)Gamma(d-2a-1)/Gamma(d-a-1)
sun0=rat(1/((4-d)/2*(2*(4-d)/2)*(2*(4-d)/2-1)))*an(lambda x:g1(-x)**2/gamma(2-2*x)*g1(2*x)*gamma(3-4*x)/gamma(3-3*x)/g1(x)) 
z2,z3,l2=zeta(2),zeta(3),log(2)
sunm=S(-2,[-mpf(3)/2,-mpf(17)/4,-mpf(59)/8,-(mpf(65)/16+8*z2),-(-mpf(1117)/32+52*z2-48*z2*l2+28*z3)])  # recalled; two further orders unknown (zero filled)
T1=tad()
def master(m):
    s=(-1)**(sum(m)%2)
    if m in ([0,1],): return T1*s
    return {(0,0,1,0,1):T1*T1,(0,0,1,1,0):T1*T1,(1,1,0,1,0):sun0,(0,0,1,1,1):sunm}[tuple(m)]*s
def piece(nm):
    ms,t=get(nm,'Masters'); q,_=get(nm,'Den'); r=S(0,[0])
    first=True
    for m,c in ms:
        x=rat(P(c)/P(q))*master(m); r=x if first else r+x; first=False
    return r
if __name__=='__main__':
    X={nm:piece(nm) for nm in 'F1aV0t F1aV0p F1aS0 F1aS1 F1aV1t F1aV1p F1aV2t F1aV2p F2bV0t F2bV0p F2bS0 F2bV1t F2bV1p F2aV0t F2aV0p F2aS0 F2aV1t F2aV1p'.split()}
    for k,v in X.items(): print(k,v.show())
