"""Exact face identities, general d (sympy, rational functions of d)."""
from polys_b import *
import sympy as sp, pickle
D=sp.Symbol('d'); p=D/2; r,y=sp.symbols('r y'); se=lambda P:sum(c.as_expr()*r**k*y**l for (k,l),c in P.items())
T=table2b(); H=defaultdict(dict)
for k,c in T.items(): H[k[:2]][k[2:]]=c
P={k:se(ry(t)) for k,t in H.items()}; Ins=se(ry(table1(['a0',3,'m',3,'a0'],(1,3)))); F=se(ry(table1(['a0',3,'a0'],(1,2)))); N=8*(D-1)*(D-2)
# total derivative d/df[f^3 r^p e^{-fy} K] = f^2 r^p e^{-fy} DK
def DK(K): return sp.expand(3*K-p*y*K-(2*y-y**2)*sp.expand(K/r)*y - y*r*sp.diff(K,r)+ y*(1-y)*sp.diff(K,y))   # f r=y ; dr/df=-r^2 ; dy/df=(1-y) r
def solve(target,name,kmax=2,lmax=5):
    cs=[];K=0
    for k in range(1,kmax+1):
        for l in range(lmax+1): c=sp.Symbol(f'c{k}{l}'); cs.append(c); K+=c*r**k*y**l
    eq=sp.Poly(sp.expand(DK(K)-target),r,y).coeffs(); s=sp.solve(eq,cs,dict=True); assert s,name+': no solution'
    K=sp.factor(K.subs(s[0]).subs({c:0 for c in cs})); assert sp.simplify(sp.expand(DK(K)-target))==0; print(name,'OK, K =',K)
I0=4/(D*(D-2)); I1=16/(D*(D-2)*(D+2))
S=P[1,0]*I0+P[1,1]*I1-Ins*(2*I0+(D**2-4)/2*I1)
Fr2=r*sp.expand(sp.cancel(F/N/y))          # f * F-density = f^2 r F/y /N
solve(sp.expand(sp.cancel(S/N/2))+2*(D-2)/D*Fr2,'face A of f2b: sharp part - Ins*fw = -Vsharp F')
# D: outer label  f^2/2 <D3> = f (by parts)
D3=se(ry({(0,1):Rd(1)})); solve(sp.expand(D3/2-r/y*1) if False else sp.expand(D3/2)*1 - 0*r,'x') if False else None
# d/df[f^2 r^p e^{-fy}]/2 = f r^p e^{-fy} - f^2/2 r^p e^{-fy} D3  : check
f=sp.Symbol('f'); chk=sp.simplify(sp.expand((-p*r-2*y+y**2)+D3)); print('label D: d/df log(r^p e^{-fy}) = -<D3>:',chk==0)
w,x,e=sp.symbols('w x e'); cD={k:t.get((0,1),Rd(0)).as_expr() for k,t in H.items()}
print('cD/N',{k:sp.factor(c/N) for k,c in cD.items() if c!=0})
lhs=sum(c/N*w**k[0]*x**k[1] for k,c in cD.items()); rhs=-4*(4*x-2*(D-2)*x**2)
der=lambda q:(2*w-q*x*w-2*x**2+x**3)     # d/de(e^2 w^(q-?)...) with e^2 w^(p+1): e w^p * [2w-(p+1)xw-2x^2+x^3]
print('D face: inner = S1*F + total derivative:',sp.simplify(sp.expand(lhs-rhs-(D-2)*4*der(p+1)))==0)
print('DA face: int = ',sp.simplify(cD[1,0]*I0+cD[1,1]*I1))
print('f2a A face const:',sp.simplify(sp.nsimplify(4*(D-2)**3*(D-1)*(D+2)*(D+4))/N/((p+2)*(p+1)*p*(p-1))*1/4), 'vs V#/F norm 2(d-2)/d *(1)')
rh=4*x+(2*D-6)*x**2-(D-2)*x**3+2*w+(D**2-4)/2*w*x
# OS density integrates to m1; S kind one loop
Sg=se(ry(table1(['a0',3,'a0'],(1,2),'S'))); print('S-kind poly/4:',sp.factor(Sg/4))
G=pickle.load(open('G2a.pkl','rb')); print('mirror symmetry of G2a:',all(G[k]==G[(k[2],k[1],k[0],k[4],k[3])] for k in G))
c1,c2=[Rd(G[0,0,3,l,0]).as_expr() for l in (1,2)]; print('A coeff ratio',sp.factor(c2/c1))
