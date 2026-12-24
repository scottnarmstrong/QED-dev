from build_g import *
from van import *
import time; t0=time.time()
low,fails,stat,groups,tabs=run(P,AT_,TERMS,NU,RAYS,order,pmul,padd,psc)
print('monomials',{t[0]:len(t[3]) for t in TERMS}); print('orders <0:',len(low),low[:3]); print(dict(stat),'rays with a critical class',len(groups))
for w,g in groups.items(): print(w,g)
for f in fails[:30]: print('FAIL',f[0],f[1],'unmatched monomials',f[2],list(f[4].items())[:2])
print(round(time.time()-t0),'s')
