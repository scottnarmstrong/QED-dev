"""Momentum-space labels of the rest functions of the f2b A face at d=4 (parent nu=(1,3) on photon 0, electron 2)."""
import sympy as sp
from two_k import load,lead,SC2b,SC1p,merged,dS
b=load('2b','F2bV0p',SC2b); q=lead(b.N,[{1:1,3:1}]); a0,a1,a2,a3,X=sp.symbols('a0 a1 a2 a3 X')
N=sum(sp.Rational(int(c.numerator),int(c.denominator))*4**e[0]*a0**e[1]*a1**e[2]*a2**e[3]*a3**e[4] for e,c in q.items())
print('nu',b.nu,'mm',b.mm); N=sp.factor(N); full=sp.factor(N/((a0+a2)*(a1+a3))**(b.mm+2)); print(full)
# block functions: V=a1+a3, x=a3/V
V=sp.symbols('V'); f=sp.factor(sp.expand(full.subs({a1:V*(1-X),a3:V*X}))); nm=sp.Poly(sp.expand(sp.numer(sp.together(sp.simplify(f*V**3)))),X); print('block V^-3 polynomial degree in x:',nm.degree())
W=sp.symbols('W'); 
def mean(k0,k2):  # (-d0)^k0(-d2)^k2 of W^-2 e^{-F}, W=a0+a2, F=a2^2/W
    g=(a0+a2)**-2*sp.exp(-a2**2/(a0+a2))
    for _ in range(k0): g=-sp.diff(g,a0)
    for _ in range(k2): g=-sp.diff(g,a2)
    return sp.simplify(g*sp.exp(a2**2/(a0+a2)))
labs=[(l0,l2) for l0 in (1,0,-1) for l2 in (3,2,1,0,-1)]; ms={l:mean(1-l[0],3-l[1]) for l in labs}
cs=sp.symbols('c0:%d'%len(labs))
def fit(expr):
    e=sp.numer(sp.together(expr-sum(c*ms[l] for c,l in zip(cs,labs)))); s=sp.solve(sp.Poly(sp.expand(e),a0,a2).coeffs(),cs,dict=True)
    return {l:s[0].get(c,c) for c,l in zip(cs,labs) if s[0].get(c,c)!=0} if s else None
g=sp.expand(sp.simplify(f*V**3)); p0=sp.simplify(g.subs(X,0)); p1=sp.simplify(sp.diff(g,X).subs(X,0))
# g = m(1+3x)+w(3x-2)
w=sp.simplify((p1-3*p0)/9); m=sp.simplify(p0+2*w); print('structure m(1+3x)+w(3x-2):',sp.simplify(g-m*(1+3*X)-w*(3*X-2))==0)
S=lambda l:(-1)**(sum(l)%2)
for n,r in (('m',m),('w',w)): print(n,'labels (Euclid):',fit(r))
for nm,sc in (('F1aV0p',SC1p),('F1aV1p',{})): print(nm,{l:sp.sympify(v).subs(dS,4)*S(l) for l,v in merged('1a',nm,sc).items()})
