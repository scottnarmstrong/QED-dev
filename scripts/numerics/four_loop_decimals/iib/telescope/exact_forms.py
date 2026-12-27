"""Exact polynomial forms of the graphs, used to check and to print certificates."""
import sys; sys.dont_write_bytecode=True
import pickle, sympy as sp
from flint import fmpz_mpoly_ctx, Ordering
from fractions import Fraction
L_='../angular/'
cx=fmpz_mpoly_ctx.get(('u','t'),Ordering.lex);u_,t_=cx.gens();ONE=cx.constant(1);ZERO=cx.constant(0)
class Fr:
    __slots__=('n','d')
    def __init__(a,n,d=ONE,red=True):
        if isinstance(n,int):n=cx.constant(n)
        if isinstance(d,int):d=cx.constant(d)
        if red:
            if not n:d=ONE
            else:
                g=n.gcd(d)
                if g!=ONE:n=n//g;d=d//g
                if d.leading_coefficient()<0:n,d=-n,-d
        a.n,a.d=n,d
    def __add__(a,b):
        b=fr(b)
        return Fr(a.n+b.n,a.d) if a.d==b.d else Fr(a.n*b.d+b.n*a.d,a.d*b.d)
    __radd__=__add__
    def __neg__(a):return Fr(-a.n,a.d,False)
    def __sub__(a,b):return a+(-fr(b))
    def __rsub__(a,b):return fr(b)-a
    def __mul__(a,b):b=fr(b);return Fr(a.n*b.n,a.d*b.d)
    __rmul__=__mul__
    def inv(a):return Fr(a.d,a.n)
    def __truediv__(a,b):return a*fr(b).inv()
    def __rtruediv__(a,b):return fr(b)*a.inv()
    def __pow__(a,k):
        if k<0:return a.inv()**(-k)
        return Fr(a.n**k,a.d**k,False)
    def __bool__(a):return bool(a.n)
    def __eq__(a,b):return not (a-b)
    def diff(a,v):return Fr(a.n.derivative(v)*a.d-a.n*a.d.derivative(v),a.d*a.d)
def fr(x):
    if isinstance(x,Fr):return x
    if isinstance(x,int):return Fr(x)
    return Fr(int(x.numerator),int(x.denominator))
u,t=Fr(u_),Fr(t_);s=(1-u)**2/u;sg=(1-u*u)/u;dus=-(u*u)/(1-u*u)      # du/ds
al=(sg-s)/(2*s);h=Fr(1,2);lam=(s-t)**2+8*(s+t)+16
def ds(f):
    """derivative in s at fixed t"""
    return f.diff('u')*dus
FACT={'0':t,'4':t+4,'q':t+s+4,'l':lam,'s':t-s}
def mon(k):
    kd,n,e=k
    return t**n if kd=='oo' else (t if e else Fr(1))/FACT[kd]**n
S,U=sp.symbols('s t')
def conv(e,a=s,b=t):
    n,d=sp.fraction(sp.together(sp.sympify(e)))
    def ev(P):
        r=Fr(0)
        for (i,j),q in sp.Poly(P,S,U).terms():q=sp.Rational(q);r=r+Fr(int(q.p),int(q.q))*a**i*b**j
        return r
    return ev(n)/ev(d)
F=[(0,0,1),(0,0,2),(0,-1,1),(1,0,1),(0,1,1),(1,1,1)]
flow={n:co for n,(_,_,co) in pickle.load(open(L_+'flow.pkl','rb')).items()}       # verified over Q, proved in Lean
def lift16(rowsF,base):
    """rows of the six averages -> 16x16; base: dict of the first four rows"""
    A=[{} for _ in range(16)]
    def add(i,j,r):
        r=A[i][j]+r if j in A[i] else r
        if r:A[i][j]=r
        else:A[i].pop(j,None)
    for (i,j),r in base.items():add(i,j,r)
    for i,row in enumerate(rowsF):
        for m,r in row.items():
            if m in F:o=[(4+F.index(m),r)]
            elif m==(-1,0,1):o=[(6,r),(0,r*(s-t)/t)]
            elif m==(0,0,0):o=[(0,r)]
            elif m==(1,0,0):o=[(0,r*al)]
            else:f=al if m==(1,1,0) else Fr(1);o=[(1,r*f*h/t),(0,-r*f*h)]
            for j,v in o:
                add(4+i,j,v)
                if j==0:add(10+i,3,v)
                elif j==1:add(10+i,2,v*t*(t+4))
                else:add(10+i,j+6,v)
    return A
q_=(t+2)/(t*(t+4))
A=lift16([{m:conv(e)/t for m,e in flow[n].items()} for n in F],{(1,1):q_,(2,1):1/(t*(t+4)),(3,3):q_,(3,0):Fr(1)})
def _ad(A):
    for i in range(6):
        A[10+i][10+i]=A[10+i].get(10+i,Fr(0))+q_;A[10+i][4+i]=A[10+i].get(4+i,Fr(0))+1
_ad(A)
sw=lambda m:(m[1],m[0],m[2])
B=lift16([{sw(m):conv(e,t,s)/s for m,e in flow[sw(n)].items()} for n in F],{})
def integrand():
    tot=pickle.load(open(L_+'tot.pkl','rb'));rho=[Fr(0)]*16
    for m,e in tot.items():
        r=conv(e)
        if m in F:o=[(4+F.index(m),r)]
        elif m==(-1,0,1):o=[(6,r),(0,r*(s-t)/t)]
        elif m==(0,0,0):o=[(0,r)]
        elif m==(1,0,0):o=[(0,r*al)]
        else:f=al if m==(1,1,0) else Fr(1);o=[(1,r*f*h/t),(0,-r*f*h)]
        for j,v in o:rho[j]=rho[j]+v
    def loc(x,a1,a2,a3):
        # pairs (coefficient of 1, of sig(t)); locF, locX, locM, locN of TwinSpaceBase
        l=lambda c0,*z:(sum((c*v[0] for c,v in z),fr(c0)),sum((c*v[1] for c,v in z),Fr(0)))
        return (l(Fr(4,3),(2*x*(2*x+5)/3,a2),(-2*(4*x+3)/3,a1)),l(-1,(-(x-2)*(x+2),a2),(2*(x-1),a1)),l(-1,(x-2,a1)),l(0,(-(8*x*(2*x+5)/3),a3),(20*x/3,a2),(Fr(-4,3),a1)))
    Z=Fr(0);Q=t*(t+4)
    ls=loc(s,(al,Z),(al/sg,Z),(1/sg**3,Z));lt=loc(t,(-h,h/t),(h/t,-h/Q),(Z,1/(Q*Q)))
    for a,b in ((0,1),(1,0),(3,2),(2,3)):
        for j in (0,1):rho[j]=rho[j]-ls[a][0]*lt[b][j]*Fr(1,4)
    a0=(Fr(-5,9)+Fr(4)/(3*t))/t;b0=(1-2/t)/(3*t)/t;om=[Fr(0)]*16
    for j,r in enumerate(rho[:10]):
        r=r*s*t;om[j]=om[j]+r*a0;w=r*b0
        if j==0:om[3]=om[3]+w
        elif j==1:om[2]=om[2]+w*Q
        else:om[j+6]=om[j+6]+w
    return om
