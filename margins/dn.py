from drv import *
F=setD(); L,W=normrays(F); ws=[full(L,w) for _,w in W]; r=run(prep(F,4),ws,4,cut=8)
for k in ('ray','face'): 
    q=[(a[3]/(max(w)-min(w)),a[3],w) for (t,w),a in zip(W,r) if (t==k or (k=='face' and set(w)<={0,1,-1} and t!='scale'))]
    print(k,len(q),min(q))
