import random
from face import *
from two_soft_test import reduce_soft,F21
random.seed(7); d=random.randrange(P); M=random.randrange(P); fc=Face(d,{'h1':M})
tot=defaultdict(lambda:defaultdict(int))
vadd(tot,fc.graph([(0,),(0,1),(0,)],[0,1,1,0],{0:'s',1:'h1'}))
c={k:(P-v)%P for k,v in fc.sigma1(M).items()}; vadd(tot,scale(fc.graph([(0,),(0,)],[0,'I',0],{0:'s'}),c))
F=F21(fc,M)
for k,v in sorted(tot.items()):
    v={l:x for l,x in v.items() if x}
    if not v: continue
    k0=next(iter(F)); r=v.get(k0,0)*iv(F[k0])%P; prop=all(v.get(l,0)==r*F.get(l,0)%P for l in set(v)|set(F))
    for q in range(1,10**5):
        z=r*q%P; z=z-P if z>P//2 else z
        if abs(z)<10**8: break
    print('structure (omega,a,n)=',k,' prop to F2_1(M):',prop,' ratio %d/%d'%(z,q), ' rho=',rho(k[1],k[2],d) if True else '')
