"""f3jcoef's X_K - X_f2b recomputed with the new self-energy shape s_d=(d+2)x-4, M=((d+2)c0+4c1)/((d+2)(d-1)); old: (6c0+4c1)/(d^2+2)."""
import sys,os
sys.path.insert(0,'QED-he6/plans/f3jcoef')
import rows as R
sp=R.sp; D,U,X,V,Y=R.D,R.U,R.X,R.V,R.Y
def cc(E):
    q=sp.Poly(E,U,X); return q.coeff_monomial(U),q.coeff_monomial(U*X)
out={}
for nm,E in (('K',R.KC/8),('f2b',R.NF)):
    c0,c1=cc(E)
    Mo=sp.expand(6*c0+4*c1)/(D**2+2); Mn=sp.expand((D+2)*c0+4*c1)/((D+2)*(D-1))
    Xo=sp.factor(-R.integ(sp.expand(Mo*(D**2+2)))/(D**2+2)/4) if False else sp.factor(-R.integ(Mo)/4)
    Xn=sp.factor(-R.integ(Mn)/4); out[nm]=(Xo,Xn)
    print(nm,' X_old',Xo,' ->',sp.limit(Xo,D,4)); print('    X_new',Xn,' ->',sp.limit(Xn,D,4))
    print('    pointwise Mnew-Mold at d=4:',sp.simplify((Mn-Mo).subs(D,4)))
do=sp.factor(out['K'][0]-out['f2b'][0]); dn=sp.factor(out['K'][1]-out['f2b'][1])
print('X_K-X_f2b old',do,sp.limit(do,D,4)); print('X_K-X_f2b new',dn,sp.limit(dn,D,4))
