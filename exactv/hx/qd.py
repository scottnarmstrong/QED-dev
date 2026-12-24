"""Q(d): exact rational functions in one variable d (flint fmpq_poly), normalised: denominator monic, gcd 1."""
from flint import fmpq_poly,fmpq
X=fmpq_poly([0,1])
def _p(a):
    if isinstance(a,Q): return a
    if isinstance(a,fmpq_poly): return Q(a)
    return Q(fmpq_poly([fmpq(int(a.numerator),int(a.denominator))]) if hasattr(a,'denominator') else fmpq_poly([a]))
class Q:
    __slots__=('n','m')
    def __init__(s,a=0,b=1):
        if isinstance(a,Q): n,m=a.n,a.m
        elif isinstance(a,fmpq_poly): n,m=a,fmpq_poly([1])
        else: n,m=fmpq_poly([fmpq(a)]),fmpq_poly([1])
        if not (isinstance(b,int) and b==1):
            b=b if isinstance(b,Q) else Q(b); n,m=n*b.m,m*b.n
        if n==0: s.n=fmpq_poly([]); s.m=fmpq_poly([1]); return
        g=n.gcd(m)
        if g.degree()>0: n=n//g; m=m//g      # exact division
        lc=m[m.degree()]; s.n=n/lc; s.m=m/lc
    def __add__(s,o): o=_p(o); return Q(s.n*o.m+o.n*s.m,Q(s.m*o.m)) if s.m!=o.m else Q(s.n+o.n,Q(s.m))
    __radd__=__add__
    def __neg__(s): r=Q.__new__(Q); r.n=-s.n; r.m=s.m; return r
    def __sub__(s,o): return s+(-_p(o))
    def __rsub__(s,o): return _p(o)+(-s)
    def __mul__(s,o): o=_p(o); return Q(s.n*o.n,Q(s.m*o.m))
    __rmul__=__mul__
    def __truediv__(s,o): o=_p(o); return Q(s.n*o.m,Q(s.m*o.n))
    def __rtruediv__(s,o): return _p(o)/s
    def __bool__(s): return s.n!=0
    def __eq__(s,o):
        if isinstance(o,dict): return False
        o=_p(o); return s.n*o.m==o.n*s.m
    def __hash__(s): return hash((str(s.n),str(s.m)))
    def __repr__(s): return f'({s.n})' if s.m==1 else f'({s.n})/({s.m})'
D=Q(X)
