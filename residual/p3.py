import pieces; from pieces import *
import time
for nn,nm,ext,ins,hi,lo,a,b in (('2b','2b_all',[0,1,2],None,(1,1,3,2,0),(-1,-1,-1,-1,-2),1,6),('2b','2b_mall',[0,1,2],3,(1,1,3,3,0),(-1,-1,-1,-1,-2),2,7),('2b','2b_mout',[0,1,2],2,(1,1,4,2,0),(-1,-1,-1,-1,-2),2,7),('2a','2a_all',[0,1,2],None,(1,1,2,2,2),(-1,-1,-1,-1,-1),1,6)):
    t=time.time(); unk=grid(hi,lo,a,b); ok,uq,S=solve(nn,ext,ins,unk); print(nm,lo,'unknown',len(unk),'ok',ok,'unique',uq,'nonzero',len(S),round(time.time()-t,1),flush=True)
    if ok: json.dump([[list(k),v] for k,v in S.items()],open(f'pc_{nm}.json','w'))
