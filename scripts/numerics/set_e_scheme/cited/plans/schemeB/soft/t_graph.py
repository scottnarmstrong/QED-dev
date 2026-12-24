import time,sys
sys.path.insert(0,'QED-he6/plans/f3jcoef')
from lower import Graph
import trace2b as T2
t=time.time(); g=Graph(2,[(0,),(0,1),(0,)],[0,1,1,0]); N=g.run('p'); print('f2b own',len(N),'%.1fs'%(time.time()-t))
R=T2.rainbow(); print('trace2b labels',len(R))
# compare: convert own to labels D1=k1^2 D2=k2^2 D3=(p-k1)^2-1 D4=(p-k1-k2)^2-1 D5=(k1+k2)^2 ; s00=D1,s11=D2,s0p=(D1-D3)/2, s1p: (p-k2)... not in family; skip if s1p present
print({k:len(v.to_dict()) for k,v in N.items()})
t=time.time(); g=Graph(3,[(1,),(0,1),(1,),(1,2),(1,)],[1,0,1,2,2,0]); 
