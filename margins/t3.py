import sys
from drv import *
for x in sys.argv[1]:
    F=setE(x); L,W=normrays(F); ws=[full(L,w) for _,w in W]; r=run(prep(F,4),ws,4)
    r2=run(prep(F,4),ws,4,seed=77); assert [a[:4] for a in r]==[a[:4] for a in r2]
    nr=sum(k=='ray' for k,_ in W)
    from collections import Counter
    print(F['name'],'lines',L,'fan rays',nr,'faces',2**len(L)-2,'hist',dict(Counter(a[3] for a in r)))
    for (k,w),a in zip(W,r):
        if a[3]<=0: print('  ',k,w,'naive',a[2],'margin',a[3])
