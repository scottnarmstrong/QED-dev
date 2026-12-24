import random,time
from lap2 import *
random.seed(1); d,M1,M2=(random.randrange(P) for _ in range(3))
t=time.time(); L=Lap(d,M1,M2); n=L.build(3,2); print('seeds',n,'rows',len(L.rows),'%.0fs'%(time.time()-t))
for k in [(1,1,1,1,1),(1,1,2,1,1),(1,1,1,1,-1),(2,1,1,1,1),(1,1,1,0,1),(1,1,2,0,1),(1,1,1,-1,1)]:
    print(k,'->',sorted(L.red({k:1}).keys()))
