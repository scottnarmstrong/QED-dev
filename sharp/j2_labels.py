"""F1 numerators: labels grouped by two-soft degree 2l0+2l1+(l3+l4+l5); log degree = 8. Exact in d."""
from objs import *; import sympy as sp; d=sp.Symbol('d')
pol=lambda c:sp.factor(sum(z*d**i for i,z in enumerate(c)))
for x in ('1','2b','2a'):
    V,m2=geo(x); N=numer('t',tokens(x),V,m2); L=[i for i in range(9) if any(l[i]>0 for l,_ in N)]; mx=[max(l[i] for l,_ in N) for i in range(9)]
    deg=lambda l:sum((2 if i<3 else 1)*l[i] for i in range(9)); top=max(deg(l) for l,_ in N); print(x,'lines',L,'nu',mx,'labels',len(N),'max degree',top,'other lines used',{i for l,_ in N for i in range(9) if l[i] and i not in L})
    for l,c in sorted(N,key=lambda z:-deg(z[0])):
        if deg(l)>=top-(1 if x=='1' else 0): print('   ',[l[i] for i in L],'deg',deg(l),'sum',sum(l),pol(c))
