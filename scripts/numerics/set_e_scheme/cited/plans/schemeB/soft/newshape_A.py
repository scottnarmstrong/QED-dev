"""Full A row (mass + contact) of K=-KC/8 against f2b, with the new shape s_d=(d+2)x-4 (cf. f3jcoef/cmpA.py, old shape 3x-2)."""
import sys
sys.path.insert(0,'QED-he6/plans/f3jcoef')
import rows as R
sp=R.sp; D,U,X,V,Y,e=R.D,R.U,R.X,R.V,R.Y,R.e
inner=lambda q,s:sum(c/(m[0]+s+1) for m,c in sp.Poly(sp.expand(q),X).terms())
I=lambda h1,h0: sp.factor(inner(h1,D-3)/(2-D/2)+inner(h0,D-5))
fd=2+(D**2-4)*X/2; rho=X*(2-X)*(2+(D-2)*X); sd=(D+2)*X-4
m1=I(fd/2,rho/2); con=I(sd,0); print('m1',m1,' contact',con)
def cc(E):
    q=sp.Poly(E,U,X); return q.coeff_monomial(U),q.coeff_monomial(U*X)
out={}
for nm,E in (('K',-R.KC/8),('f2b',R.NF)):
    c0,c1=cc(E); M=sp.expand(((D+2)*c0+4*c1)/((D+2)*(D-1))); kap=sp.expand((M-c0)/4)
    assert sp.simplify(M*fd/2+kap*sd-(c0+c1*X))==0
    IM,IK=R.integ(M),R.integ(kap); out[nm]=(M,kap,IM,IK,sp.factor(IM*m1+IK*con))
    print(nm,' int M',sp.factor(IM),' int kap',sp.factor(IK),' A total',out[nm][4])
a,b=out['K'],out['f2b']
print('pointwise dM',sp.factor(a[0]-b[0]),'\npointwise dkap',sp.factor(a[1]-b[1]))
print('int dM',sp.factor(a[2]-b[2]),' int dkap',sp.factor(a[3]-b[3]),'\nA total diff',sp.factor(a[4]-b[4]))
