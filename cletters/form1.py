# formula (1) of OBLIGATIONS-EXACT: is alpha V^{-d/2} e^{-V x^2} * [u q (2-(d/2+1)x) - x^2(2-x) q/2] a total alpha-derivative of alpha^2 V^{-d/2} e^{-Vx^2} u q ?
import sympy as sp
a,al,d,q=sp.symbols('a alpha d q',positive=True); V=a+al; x=al/V; u=1/(2*V)
G=al**2*V**(-d/2)*sp.exp(-V*x**2)*u*q
rhs=al*V**(-d/2)*sp.exp(-V*x**2)*(u*q*(2-(d/2+1)*x)-sp.Rational(1,2)*x**2*(2-x)*q)
print('d/dalpha G - rhs =',sp.simplify(sp.diff(G,al)-rhs))
print('boundary: alpha->0',sp.limit(G.subs({d:4,a:1,q:1}),al,0),' alpha->oo',sp.limit(G.subs({d:4,a:1,q:1}),al,sp.oo))
