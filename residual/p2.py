import pieces; from pieces import *
import time
for nm,ext,ins,hi,sm in (('2b_o',[0,2],None,(1,1,3,1,0),6),('2b_mo',[0,2],3,(1,1,3,2,0),7)):
    for lo in ((-1,-1,-1,-1,-3),(-2,-2,-1,-1,-3),(-2,-2,-2,-2,-3)):
        t=time.time(); unk=grid(hi,lo,sm-5,sm); ok,uq,S=solve('2b',ext,ins,unk); print(nm,lo,'unknown',len(unk),'ok',ok,'unique',uq,'nonzero',len(S),round(time.time()-t,1),flush=True)
        if ok: json.dump([[list(k),v] for k,v in S.items()],open(f'pc_{nm}.json','w')); break
