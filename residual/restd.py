"""Generic d: f2b A face = Gamma(eps) * sum_k g_k(d) Beta_k * R_k ; decompose the integrated rest on labels, then on F2_1(d), F2_1m(d) and the contact function."""
import sympy as sp
from two_k import load,lead,SC2b,SC1p,merged,dS as d
b=load('2b','F2bV0p',SC2b); q=lead(b.N,[{1:1,3:1}]); a0,a2,X=sp.symbols('a0 a2 X'); W=a0+a2
R={}
for e,c in q.items(): R.setdefault((e[2],e[4]),0); R[(e[2],e[4])]+=sp.Rational(int(c.numerator),int(c.denominator))*d**e[0]*a0**e[1]*a2**e[3]
degs={i+j for i,j in R}; print('block degrees',degs,'mm',b.mm)
labs=[(l0,l2) for l0 in (1,0,-1) for l2 in (3,2,1,0,-1)]
def mean(k0,k2):
    g=sp.Integer(1); 
    P=lambda g,v:sp.together(-sp.diff(g,v)+g*(d/2/W+sp.diff(a2**2/W,v)))
    for _ in range(k0): g=P(g,a0)
    for _ in range(k2): g=P(g,a2)
    return sp.cancel(g)
ms={l:mean(1-l[0],3-l[1]) for l in labs}; cs=sp.symbols('c0:%d'%len(labs))
def fit(expr):
    e=sp.numer(sp.together(expr-sum(c*ms[l] for c,l in zip(cs,labs)))); s=sp.solve(sp.Poly(sp.expand(e),a0,a2).coeffs(),cs,dict=True)
    return {l:sp.factor(s[0].get(c,0)) for c,l in zip(cs,labs) if s[0].get(c,0)!=0} if s else None
S=lambda l:(-1)**(sum(l)%2)
A={l:sp.sympify(v)*S(l) for l,v in merged('1a','F1aV0p',SC1p).items()}; B={l:sp.sympify(v)*S(l) for l,v in merged('1a','F1aV1p',{}).items()}
D=max(degs); eps=2-d/2
# common factor: (V)^(-d/2-mm+...)  ; monomial a1^i a3^j -> (1-x)^i x^j V^(i+j);  scaling exponent s=i+j+1+1+... 
tot={}
for (i,j),r in R.items():
    i_=i+b.nu[1]-1; j_=j+b.nu[3]-1; s=i_+j_+2-b.mm-d/2
    f=fit(sp.cancel(r/W**b.mm)); 
    for l,c in f.items(): tot.setdefault(l,[]).append((c,i_,j_,s))
print({k:len(v) for k,v in tot.items()},'s values',{sp.simplify(x[3]-eps) for v in tot.values() for x in v})
beta=lambda i,j:sp.beta(i+1,j+1-2*eps)   # s=eps
C={l:sp.factor(sp.simplify(sp.gammasimp(sum(c*sp.gamma(i+1)*sp.gamma(j+1-2*eps)/sp.gamma(i+j+2-2*eps) for c,i,j,s in v)))) for l,v in tot.items()}
print('A face / Gamma(eps):',C)
x,y,z=sp.symbols('x y z'); print('A(d)',A,'B(d)',B)
y_=sp.solve([C.get((0,3),0)-y*B.get((0,3),0)],[y])[y]; r={l:sp.factor(sp.simplify(C.get(l,0)-y_*B.get(l,0))) for l in set(C)|set(B)}
x_=sp.factor(sp.simplify(r[(0,1)]/A[(0,1)])); r={l:sp.factor(sp.simplify(r.get(l,0)-x_*A.get(l,0))) for l in set(r)|set(A)}
print('coefficient of F2_1m:',y_,' at 4:',y_.subs(d,4),' coefficient of F2_1:',x_,' at 4:',x_.subs(d,4)); print('contact remainder/Gamma(eps):',{l:v for l,v in r.items() if v!=0})
for l,v in r.items():
    if v!=0: print(l,'Gamma(eps)*coef -> ',sp.limit(v/eps,d,4))
# model value of the contact coefficient: block weight x(3x-2)*w-labels(-384,192,-192): ln[(1-x)L^2/x^2]
xx=sp.symbols('xx',positive=True); I=sp.integrate(xx*(3*xx-2)*(sp.log(1-xx)-2*sp.log(xx)),(xx,0,1)); print('model, Lambda->oo: C_w =',sp.simplify(I),'-> contact labels (1,2),(1,1),(0,2):',[sp.simplify(I*k) for k in (-384,192,-192)])
