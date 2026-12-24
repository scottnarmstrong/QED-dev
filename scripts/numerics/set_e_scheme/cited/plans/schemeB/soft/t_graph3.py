import time
from lower import Graph
for nm,seg,vert in (('h',[(0,),(0,1),(0,),(0,2),(0,)],[0,1,1,2,2,0]),('b',[(0,),(0,1),(1,),(1,2),(1,)],[0,1,0,2,2,1])):
    t=time.time(); g=Graph(3,seg,vert); N=g.run('p'); print(nm,len(N),sum(len(v.to_dict()) for v in N.values()),'%.1fs'%(time.time()-t),flush=True)
