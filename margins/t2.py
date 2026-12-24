import sys,time
from drv import *
for x in sys.argv[1]:
    F=setD() if x=='D' else setE(x); L,W=normrays(F); ws=[full(L,w) for _,w in W]
    for d in (4,123456789123):
        t=time.time(); pr=prep(F,d); r=run(pr,ws,d); assert len(r)==len(ws),(len(r),len(ws))
        assert all(a[0]==0 or W[i][0]=='scale' for i,a in enumerate(r))
        print(F['name'],'d=',d,'n',len(ws),'min margin rays',min(a[3] for a,q in zip(r,W) if q[0]!='face'),'faces',min(a[3] for a,q in zip(r,W) if q[0]=='face'),'scale',r[0][2:4],'naive min',min(a[2] for a in r),'warn',sum(a[4] for a in r),round(time.time()-t,1))
        for (k,w),a in zip(W,r):
            if a[3]<=0: print('   ',k,dict(zip(L,w)),'naive',a[2],'margin',a[3])
