from hC2 import *
import sympy as sp
K1=sorted({(k[0],k[1],k[6]) for k in CC}|{(k[2],k[3],k[7]) for k in CC}); Mx=sp.zeros(len(K1))
for k,v in CC.items(): Mx[K1.index((k[0],k[1],k[6])),K1.index((k[2],k[3],k[7]))]+=sp.Rational(v.numerator,v.denominator)
print('basis (w,x,delta)',K1); sp.pprint(Mx); print('symmetric',Mx==Mx.T,'rank',Mx.rank())
f=sp.zeros(len(K1),1); f[K1.index((0,1,0))]=2; f[K1.index((0,3,0))]=-1
# M = f g^T + g f^T : solve linear
gs=sp.symbols(f'g0:{len(K1)}'); g=sp.Matrix(gs); so=sp.solve(list(Mx-f*g.T-g*f.T),gs,dict=True); print('M=f g+g f with f=x(2-x^2):',so)
