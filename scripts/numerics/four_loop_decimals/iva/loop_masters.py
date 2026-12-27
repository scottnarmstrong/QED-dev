"""The twelve loop functions, each reduced to the five basic integrals. Writes no Lean file."""
import sympy as sp
import electron_forms as forms
from triangle_reduction import *
x,y,D,s1,s2,s3=sp.symbols('x y D s1 s2 s3')
def tables():
    """loopStd_i = sum_n P_{i,n}(x,y; s)/D^n ; returns list of {n: {(a,b): lambda(s)}}"""
    out=[]
    for e in forms.loopStd(s1,s2,s3,x,y,D):
        q=sp.Poly(sp.expand(e*D**3*s1**2*s2),D,x,y); t={}
        for (k,a,b),c in q.terms(): t.setdefault(3-k,{})[a,b]=sp.lambdify((s1,s2,s3),sp.factor(c/(s1**2*s2)),'math')
        out.append(t)
    return out
TB=tables()
def loops(a,b,c,one=Fr(1)):
    R=Red(a,b,c,one); res=[]
    for t in TB:
        v=R.zero()
        for n,P in t.items(): v=R.add(v,R.J(R.shift({k:f(a,b,c)*one for k,f in P.items()}),n))
        res.append(v)
    return res
