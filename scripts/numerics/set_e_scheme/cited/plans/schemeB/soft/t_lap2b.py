import random,time,sys
from lap2 import *
random.seed(1); d,M1,M2=(random.randrange(P) for _ in range(3))
R,S=int(sys.argv[1]),int(sys.argv[2])
t=time.time(); L=Lap(d,M1,M2); n=L.build(R,S); print('R,S',R,S,'seeds',n,'rows',len(L.rows),'%.0fs'%(time.time()-t),flush=True)
ms=set()
for k in itertools.product(range(-1,3),repeat=5):
    if zero(k): continue
    if sum(x-1 for x in k if x>0)<=R-2 and sum(-x for x in k if x<0)<=S-1: ms|=set(L.red({k:1}))
print(len(ms),sorted(ms))
