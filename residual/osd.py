import sympy as sp
from dens import Den, merged
from res2 import SC1S
from low import d
V,x=sp.symbols('V x',positive=True)
for nm,T in (('label (1,1) parent (1,2)',{(1,1):sp.Integer(1),(1,2):sp.Integer(0)}),('S0/2 (on-shell mass, all labels)',{l:f/2 for l,f in merged('1a','F1aS0',SC1S).items()})):
    D_=Den('1a',T); a0,a1=sp.symbols('a0 a1'); e=D_.N.as_expr().subs({sp.Symbol('a0'):V*(1-x),sp.Symbol('a1'):V*x}); U=D_.U.as_expr().subs({sp.Symbol('a0'):V*(1-x),sp.Symbol('a1'):V*x}); F=D_.F.as_expr().subs({sp.Symbol('a0'):V*(1-x),sp.Symbol('a1'):V*x})
    print(nm,'nu',D_.nu,'U',sp.factor(U),'F/U',sp.factor(F/U),'mm',D_.mm)
    q=sp.expand(sp.cancel(e/U**D_.mm)); print('   Num/U^mm =',sp.collect(sp.factor_terms(q),V))
    print('   by V power:',{k:sp.factor(v) for k,v in sp.collect(q,V,evaluate=False).items()})
print('S0 labels at d:',{l:sp.factor(f) for l,f in merged('1a','F1aS0',SC1S).items()})
T={l:f/2 for l,f in merged('1a','F1aS0',SC1S).items()}; T[(1,2)]=sp.Integer(0); D_=Den('1a',T)
sub={sp.Symbol('a0'):V*(1-x),sp.Symbol('a1'):V*x}; U=D_.U.as_expr().subs(sub); q=sp.expand(sp.cancel(D_.N.as_expr().subs(sub)/U**D_.mm))
print('S0/2 lifted to parent (1,2): density a1 * V^(-d/2) * [',{k:sp.factor(v) for k,v in sp.collect(q,V,evaluate=False).items()},'] e^{-V x^2}')
