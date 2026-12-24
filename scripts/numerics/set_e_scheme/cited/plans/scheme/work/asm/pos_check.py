"""Do U and F (F/U = Phi) of the ten families, on-shell, m_gamma=0, have nonnegative coefficients? Also of every line subset used as a block (full graph only here)."""
from dens4 import *
from data import setE
from drv import geom, UF
for x in 'abcdefghij':
    F=setE(x); V,m2=geom(F); from collections import Counter
    L=[i for i in range(9) if any(l[i]>0 for l,c in F['T'])]
    U,Fp=UF(V,m2,tuple(L),[l for l in L if l<3]); print(x,'lines',L,'U terms',len(U),'min',min(U.values()),'| F terms',len(Fp),'min coeff',min(Fp.values()))
