import sys,time
from data import *; from fan import *
for x in sys.argv[1]:
    F=setD() if x=='D' else setE(x)
    V,m2=geom(F); M=merged(F); nu=[max(0,max(l[i] for l in M)) for i in range(9)]
    L=[i for i in range(9) if nu[i]>0]
    U,Fp=UF(V,m2,L); t=time.time()
    print(F['name'],L,'U',len(U),'F',len(Fp),'minF',min(Fp.values()),flush=True)
    R,r=rays([U,Fp],len(L)); print('  rays',len(R),'dim',r,'max entry',max(map(max,R)),round(time.time()-t,1),'s')
