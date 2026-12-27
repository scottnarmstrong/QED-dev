"""Reading of closed29.json as polynomials."""
import json,flint as fl
J=json.load(open('@W@/id/dec/closed29.json'))
X=fl.fmpz_mpoly_ctx.get(('t','s')); t,s=X.gens(); one=t**0
_pw=[one]
for _ in range(60): _pw.append(_pw[-1]*(t+4))
def pol(p):
    by={}
    for a,b,c in p: by.setdefault(a,{})[(0,b)]=c
    o=0*one
    for a,q in by.items(): o+=X.from_dict(q)*_pw[a]
    return o
class R:
    __slots__=('n','m')
    def __init__(z,n,m=None):
        m=one if m is None else m
        if not n: z.n,z.m=0*one,one; return
        g=n.gcd(m); n//=g; m//=g
        if int(m.leading_coefficient())<0: n,m=-n,-m
        z.n,z.m=n,m
    def __add__(a,b): return R(a.n*b.m+b.n*a.m,a.m*b.m)
    def __sub__(a,b): return R(a.n*b.m-b.n*a.m,a.m*b.m)
    def __mul__(a,b): return R(a.n*b.n,a.m*b.m)
    def ds(x): return R(x.n.derivative(1)*x.m-x.n*x.m.derivative(1),x.m*x.m)
def r(x): return R(pol(x[0]),pol(x[1]))
def lcm(a,b): return a*b//a.gcd(b)
def tval(p):
    k=0
    while p and p//t*t==p: p=p//t;k+=1
    return k
def val(x): return tval(x.n)-tval(x.m)
def mat(k): return [{a:r(x) for a,*x in v} for v in J[k]]
deg=lambda p:tuple(p.degrees())
bits=lambda p:max([int(c).bit_length() for c in p.to_dict().values()]+[0])
