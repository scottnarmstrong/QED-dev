"""Lemma V on the lower charge graphs. All orders are four-dimensional.
Use the exact two-loop quadratic form, then the one-loop Ward derivative
for the contracted mass row. No project data or scan-engine imports.
"""
from itertools import product
import sympy as sp

# Crossed parent in slots [0,1,3,4,5]. z^2 is the parameter scaling variable.
z = sp.Symbol('z',positive=True)
coeff = sp.symbols('a b r s t',positive=True)
nu = (1,1,2,2,2)
uv = ((1,0,1,1,0),(0,1,0,1,1))
one_soft = ((0,0,0,0,0),(-2,0,-1,0,0),(0,-2,0,0,-1))
both_soft = (-2,-2,-1,-1,-1)

def order(poly):
    return min(m.as_powers_dict().get(z,0) for m in sp.Add.make_args(sp.expand(poly)))

def support(vertex,cut):
    weights = tuple(sum(v) for v in zip(vertex,cut,both_soft))
    a,b,r,s,t = (y*z**(2*n) for y,n in zip(coeff,weights))
    A = sp.Matrix([[a+r+s,s],[s,b+s+t]])
    h = sp.Matrix([r+s,t+s])
    scales = sp.diag(z**(-weights[0]),z**(-weights[1]))
    # The scaled inverse is regular and every normalized Gaussian moment
    # is bounded for generic positive parameters, also for symbolic d.
    assert all(order(x)>=0 for x in scales*A*scales)
    assert all(order(x)>=0 for x in scales*h)
    assert order((scales*A*scales).det())==0
    assert all(n<=0 for n in weights[:2])
    det_order = order(A.det())
    measure_order = 2*sum(n*v for n,v in zip(nu,weights))
    return weights, (measure_order-2*det_order)/2

for i,j in product(range(2),range(3)):
    w,o=support(uv[i],one_soft[j])
    print('crossed vertex',i,'cut',('D','DC0','DC1')[j],w,'degree',o)
    assert o==1
for j in range(3):
    w,o=support((0,0,0,0,0),one_soft[j])
    print('control without the vertex',j,w,'prefactor degree',o)
    assert o<=0

# Contract the inner self-energy of the rainbow to one unit.
# Differentiate the radially varied outer self-energy r*p (p^2=1).
# The normalized charge spin trace of gamma_nu N gamma^nu is
# A=(2-d)(r-p.k)+d, with N=1+slash(r p-k).
d,l,k2,r,X,x,w = sp.symbols('d l k2 r X x w')
D=r**2-2*r*l+k2-1
A=(2-d)*(r-l)+d
def ward_parent(obj):
    num=sp.cancel(-D**3*sp.diff(obj,r)).subs(r,1)
    return sp.expand(num.subs(l,(k2-X)/2))

unit=ward_parent(2*A/D**2+d/D)
kinetic=ward_parent(A/D)
assert unit.subs({X:0,k2:0})==16
assert kinetic.subs({X:0,k2:0})==0
print('rainbow outer X^(-3) coefficients: unit',unit.subs({X:0,k2:0}),
      'kinetic',kinetic.subs({X:0,k2:0}))

# Independent selection on the original product of the block and the outer
# numerator. The outer parent (1,3) has degree -1, inner (1,2) degree 0.
def cut(expr,tag):
    out=0
    for (i,j,m,n),c in sp.Poly(expr,w,x,k2,X).terms():
        inner=2*i+j
        outer=2*m+n-1
        if {'D':inner+outer,'in':inner,'out':outer}[tag]<=0:
            out+=c*w**i*x**j*k2**m*X**n
    return sp.expand(out)

f=2+(d**2-4)*x/2
rho=x*(2-x)*(2+(d-2)*x)
for name,expr in [('leading and sharp compensation',w*f*unit),
                  ('kinetic',w*((d+2)*x-4)*kinetic),
                  ('true mass',(w*f+rho)*unit)]:
    val=cut(expr,'D')
    print(name,'D =',val,'DC_inner =',cut(val,'in'),'DC_outer =',cut(val,'out'))
    assert cut(val,'in')==0 and cut(val,'out')==val
    assert val==(64*x if name=='true mass' else 0)
# If A follows D, the extra A mode is independent of X in the parent
# of power 3. The inner degree is positive, outer degree -1.
for mode in [w*(d/2-f/2),(w*f+rho)/2]:
    assert cut(mode,'in')==0 and cut(mode,'out')==sp.expand(mode)
print('post-D rainbow row: unchanged by outer C, zero under inner C')
