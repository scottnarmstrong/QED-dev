"""Tree value of the F1 projector used in tr.py (kind t): sum_mu tr(H g_mu H g^mu), H=1+g0, traces normalised to tr 1 = 4."""
import numpy as np
from tr import gam,mm,p,inv
for n in (4,5,6,7):
    g,dim=gam(n); met=[1]+[-1]*(n-1); E=np.eye(dim,dtype=np.int64); H=(E+g[0])%p
    assert all(((mm(g[a],g[b])+mm(g[b],g[a])-2*(met[a] if a==b else 0)*E)%p==0).all() for a in range(n) for b in range(n))
    v=sum(int(np.trace(mm(H,met[m]*g[m]%p,H,g[m]))%p)*4*inv(dim) for m in range(n))%p
    print('n',n,'tree of kind t:',(v+p//2)%p-p//2)
