"""Two orders for A on the h joint letter. Symbolic exponents and weight,
then direct electron quadrature of the difference. Uses only local audit
code, SymPy and mpmath.
"""
import sympy as sp
from mpmath import mp
from check_pairs import joint,P
mp.dps=48
for bare,row in [('abbHmHa','avHmHa'),('aHmHbba','aHmHva')]:
    g=joint(bare,True)[3,0,1,0]
    r=joint(row,True)[3,1,0,0]
    assert g and (g+r)%P==0
    print(bare,row,'hard coefficients of Dl and DI agree at seed 812743')
x,w,h,X=sp.symbols('x w h X')
f=1+(h*h-1)*x
rho=x*(2-x)*(1+(h-1)*x)
DL=X*((1-x)**2*X+h*w+2*x-x*x)
DI=X
sharp=sp.expand(DL).coeff(w)*w-f*w*DI
mass=(f*w+rho)*DI
for name,expr in [('sharp',sharp),('mass',mass)]:
    exp=sp.Poly(expr,w,x,X)
    assert all(e==1 for i,j,e in exp.monoms())
    assert all(2*i+j>=1 for i,j,e in exp.monoms())
    print(name,'C_outer unchanged, C_inner zero. Coefficient:',sp.factor(expr))
I0=1/(h*(h-1))
val=sp.simplify((h-1-(h*h-1)*2/(h+1))*I0)
print('integral of sharp / (X exp(-b) b^(1-h)) =',val)
assert val==-1/h
print('b    d=4: sharp     mass minus J11       difference of row integrals')
for b in map(mp.mpf,[1,2,10,100]):
    def q(t,mode):
        V=b+t
        u=t/V
        E=mp.exp(-t*u)
        if mode==0: return t*V**-3*(1-3*u)*mp.exp(-b)
        if mode==1: return (t*((1+3*u)/V+u*(2-u)*(1+u))-1)*V**-2*E
        if mode==2: return u*V**-2*E
    a,c,k=[mp.quad(lambda t:q(t,n),[0,1,5,20,mp.inf]) for n in range(3)]
    assert abs(a+mp.exp(-b)/(2*b))<1e-35 and abs(c-k)<1e-35
    print(b, *(mp.nstr(z,16) for z in (a,c,a+c)))
