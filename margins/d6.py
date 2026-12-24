import json,sys
from drv import *
from compl_util import isz
x=sys.argv[1]; n=int(sys.argv[2]); F=setE(x); G=dict(F); S=json.load(open(f'S_{x}_{n}.json'))
G['T']=[t for t in F['T'] if not isz(F,t[0])]; L,W=normrays(F); ws=[full(L,w) for _,w in W]
G['S']=[(l,[v]) for l,v in S]; r4=run(prep(F,4),ws,4)
# prep merges T(d)+S const; evaluate at d=n
V,m2,nu,T=prep(G,n); assert nu==prep(F,4)[2]
r=run((V,m2,nu,T),ws,n); print(F['name'],'n',n,'nu',nu,'min margin',min(a[3] for a in r),'d=4:',min(a[3] for a in r4),'scale',r[0][3])
for (k,w),a,b in zip(W,r,r4):
    if min(a[3],3)!=min(b[3],3) and min(a[3],b[3])<2: print('  differs',k,w,'d=n',a[3],'d=4',b[3])
