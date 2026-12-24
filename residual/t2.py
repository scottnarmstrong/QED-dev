from tr import *
import time,sys
nm=sys.argv[1]; out={}
for n in map(int,sys.argv[2:]):
    t=time.time(); ok,S,N,r=fit(nm,'p',0,n,'F'+nm+'V0p',pad=0); print(nm,n,ok,len(S),N,r,round(time.time()-t,1),flush=True)
    if not ok:
        ok,S,N,r=fit(nm,'p',0,n,'F'+nm+'V0p',pad=1); print('  pad1',nm,n,ok,len(S),N,r,round(time.time()-t,1),flush=True)
    json.dump([[list(k),v] for k,v in S.items()] if ok else None,open(f'sc_{nm}_{n}.json','w'))
