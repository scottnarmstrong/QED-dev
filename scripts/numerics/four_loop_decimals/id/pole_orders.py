"""The 38 labels of which the orders of the poles at d = 4 are needed: sectors, powers, and the
Symanzik polynomials. Read from Num/RedMatrix.lean, Num/RedSystem.lean and Num/Rel/Sectors.lean."""
import re
from functools import lru_cache
import sympy as sp
from paths import SRC
W=SRC+'Num/'
ints=lambda f,nm:[int(x) for x in re.search(r'def %s : List ℕ :=\s*\[(.*?)\]'%nm,open(W+f).read(),re.S).group(1).replace('\n',' ').split(',')]
keys=ints('RedMatrix.lean','masterKeys'); sc=ints('RedSystem.lean','scale')
t=open(W+'Rel/Sectors.lean').read(); i=t.index('def sectors : List Sector :='); t=t[i+len('def sectors : List Sector :='):]; t=t[:re.search(r'\]⟩\]',t).end()]
SEC=eval(t.replace('⟨','(').replace('⟩',')').replace('\n',' ')); S_=sp.Symbol('s',positive=True)
def decode(k):
    q,r=divmod(k,16**9); L,ln,ds=SEC[q]; dg=[(r>>(4*i))&15 for i in range(9)]
    return q,[dg[i]-6 for i in range(len(ln))],[6-dg[len(ln)+j] for j in range(len(ds))]
def poly(q,rest):
    L,ln,ds=SEC[q]; n=len(ln); x=sp.symbols('x0:%d'%n); M=sp.zeros(L,L); Q=sp.zeros(L,1); J=0; s=0 if rest else S_
    for i,(m,v) in enumerate(ln):
        for a in range(L):
            for b in range(L): M[a,b]+=x[i]*v[a]*v[b]
            Q[a]+=x[i]*v[a]*v[L]
        J+=x[i]*(v[L]**2*s+m)
    U=sp.expand(M.det(method='berkowitz')); F=sp.expand(U*J-s*(Q.T*M.adjugate()*Q)[0])
    return {m:c for m,c in sp.Poly(U,*x).terms()},{m:sp.factor(c) for m,c in sp.Poly(F,*x).terms() if c!=0}
