"""F1 two-soft coefficients at symbolic d from target labels; eikonal relation D_mid = D_a + D_b tested as rational functions."""
import tr, sympy as sp
from tr import geom
d=sp.Symbol('d'); a,b=sp.symbols('a b')
for c,exp in (('b',None),('a',None)):
    V,m2,z,nl=geom('2'+c); T=[(tuple(l),q) for l,q in tr.tgt(f'F2{c}V0t')]; el=[i for i in range(5) if V[i][nl]!=0]; ph=[i for i in range(5) if V[i][nl]==0]; print('V',V,'m2',m2)
    deg={}
    for l,q in T: deg.setdefault(2*sum(l[i] for i in ph)+sum(l[i] for i in el),[]).append((l,sp.Poly(sum(v*d**k for k,v in enumerate(q)),d).as_expr()*(-1)**(sum(l)%2)))
    print('f2'+c,'top degrees',{k:len(v) for k,v in deg.items()})
    f=0
    for l,q in deg[8]:
        assert all(l[i] in((1,) if i<2 else (0,)) for i in ph),l
        t=sp.factor(q)/8
        for i in el: t*=(a if (V[i][0] and not V[i][1]) else b if (V[i][1] and not V[i][0]) else a+b)**(-l[i])
        f+=t
    print('  F1 two-soft function:',sp.factor(sp.simplify(f)))
