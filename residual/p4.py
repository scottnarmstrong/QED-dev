import pieces; from pieces import *
import time
for nn,nm,ext,ins,hi,lo,a,b in (('2a','2a_e',[1],None,(1,1,1,3,1),(-1,-1,-1,-1,-1),1,6),('2a','2a_m',[0,1,2],3,(1,1,2,3,2),(-1,-1,-1,-1,-1),2,7),('2a','2a_n',[0,1,2],4,(1,1,2,2,3),(-1,-1,-1,-1,-1),2,7)):
    for lo2 in (lo,(-2,-2,-1,-1,-1)):
        t=time.time(); unk=grid(hi,lo2,a,b)
        if nm!='2a_e': unk=[l for l in unk if sum(max(0,x-1) for x in l[2:])<=3]
        ok,uq,S=solve(nn,ext,ins,unk); print(nm,lo2,'unknown',len(unk),'ok',ok,'unique',uq,'nonzero',len(S),round(time.time()-t,1),flush=True)
        if ok: json.dump([[list(k),v] for k,v in S.items()],open(f'pc_{nm}.json','w')); break
