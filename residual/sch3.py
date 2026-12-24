import pickle, sympy as sp
from two_k import SC1p,merged,dS as d
a0,a2=sp.symbols('a0 a2'); W=a0+a2
def mean(k0,k2):
    g=sp.Integer(1); P=lambda g,v:sp.together(-sp.diff(g,v)+g*(d/2/W+sp.diff(a2**2/W,v)))
    for _ in range(k0): g=P(g,a0)
    for _ in range(k2): g=P(g,a2)
    return sp.cancel(g)
labs=[(l0,l2) for l0 in (1,0,-1,-2) for l2 in (2,1,0,-1,-2)]
ms={l:mean(1-l[0],2-l[1]) for l in labs}; cs=sp.symbols('c0:%d'%len(labs))
S=lambda l:(-1)**(sum(l)%2); A={l:sp.sympify(v)*S(l) for l,v in merged('1a','F1aV0p',SC1p).items()}
print('F2_1 labels',A)
for f,blk,rest in (('lead2a_3.pkl',(1,3,4),(0,2)),('lead2a_2.pkl',(0,2,3),(1,4))):
    q,mm,g,nu,L=pickle.load(open(f,'rb')); N={}
    for k,(a,b) in q[0].items():
        bm=tuple(k[1+i] for i in blk); rm=tuple(k[1+i] for i in rest); N.setdefault(bm,{}); N[bm][rm]=N[bm].get(rm,0)+sp.Rational(a,b)*d**k[0]
    bm0=next(iter(N)); R0=sum(c*a0**r[0]*a2**r[1] for r,c in N[bm0].items())
    for p in range(0,6):
        e=sp.numer(sp.together(R0/W**p-sum(c*ms[l] for c,l in zip(cs,labs)))); s=sp.solve(sp.Poly(sp.expand(e),a0,a2).coeffs(),cs,dict=True)
        if s: break
    sol={l:sp.factor(s[0].get(c,0)) for c,l in zip(cs,labs) if s[0].get(c,0)!=0}; print(f,'U power',p,'labels',sol)
    k=[sp.factor(sol.get(l,0)/A[l]) for l in A]; print('   ratio to F2_1 labels:',set(k),' extra labels',[l for l in sol if l not in A])
