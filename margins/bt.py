from drv import *; from math import comb
for x in 'abcdefghij':
    F=setE(x); L,W=normrays(F); ws=[full(L,w) for _,w in W]; r=run(prep(F,4),ws,4); nu=prep(F,4)[2]
    o=max(sum(a) for a,_ in prep(F,4)[3]); n=len(L)
    U,Fp=UF(*geom(F),L)
    print(F['name'],'nu',nu,'|nu|',sum(nu),'order',o,'terms U,F',len(U),len(Fp),'scale',r[0][2:4],'nonpos naive',sum(a[2]<=0 for a in r),'merged',sum(a[3]<=0 for a in r),'min',min(a[2] for a in r),min(a[3] for a in r),'deg bound',3*o,'monomials<=',comb(3*o+n-1,n-1),'labels d=4',len(prep(F,4)[3]))
