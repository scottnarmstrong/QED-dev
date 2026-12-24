from pointwise import *
r=np.random.default_rng(77); ks=r.normal(size=(2,60,4)); q=lambda k:-dot(k,k); p=P0
for sk,nm in (('a','F2a'),('b','F2b')):
    D=[q(ks[0]),q(ks[1]),q(p-ks[0])+1,q(p-ks[0]-ks[1])+1,(q(p-ks[1])+1 if sk=='a' else q(ks[0]+ks[1]))]
    for n,ins in ((0,()),(1,('1',))):
        i,T,rem=target(nm+'V%d'%n); a=(ev(T,D)+ev(rem,D))/48*D[0]*D[1]; b=mine(sk,ins,ks); print(nm,n,'terms',len(T)+len(rem),'max|ratio-1| over 60 points %.1e'%abs(a/b-1).max())
