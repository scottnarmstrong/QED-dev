"""Sign/normalization reference: my F1 faces against sigma x F1_1(M) (one-loop F1, same trace normalization), and the tree F1 trace."""
import random
from face import *
from two_soft_test import reduce_soft,F21
for seed in (5,6):
    random.seed(seed); d=random.randrange(P); M=random.randrange(P); fc=Face(d,{'h1':M})
    Ca=reduce_soft(fc.graph([(0,),(0,1),(1,)],[0,1,0,1],{0:'s',1:'h1'},'t'),d)
    c=fc.sigma1(M); c={k:(P-v)%P for k,v in c.items()}
    C2=defaultdict(lambda:defaultdict(int)); vadd(C2,fc.graph([(0,),(0,1),(0,)],[0,1,1,0],{0:'s',1:'h1'},'t')); vadd(C2,scale(fc.graph([(0,),(0,)],[0,'I',0],{0:'s'},'t'),c)); C2=reduce_soft(C2,d)
    F1=F21(fc,M,'t'); F2=F21(fc,M,'p')
    def ratio(T,F):
        k0=next(iter(F)); r=T.get(k0,0)*iv(F[k0])%P; ok=all(T.get(k,0)==r*F.get(k,0)%P for k in set(T)|set(F))
        for q in range(1,10**5):
            z=r*q%P; z=z-P if z>P//2 else z
            if abs(z)<10**7: return '%d/%d'%(z,q),ok
    print('seed',seed,' C F1[f2a] / (sigma F1_1):',ratio(Ca,F1),'  C2 F1[f2b]+mass / (sigma F1_1):',ratio(C2,F1))
g=Graph(0+1,[(0,)],[0,0])  # dummy to get trace engine
from lower import Graph as G_
from flint import fmpq
t=G_(1,[(0,)],[0,0]); E={():fmpq(1)}; Hh={():fmpq(1),('p',):fmpq(1)}; mu={(100,):fmpq(1)}
print('tree F1 trace tr((p+1)g^mu(p+1)g_mu) =',t.T(t.m(Hh,mu,Hh,mu)))
