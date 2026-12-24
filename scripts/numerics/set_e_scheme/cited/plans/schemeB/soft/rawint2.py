"""Is the two-loop identity f2b C2 (log face) = 4 sigma F2_1 an integrand identity in the hard loop (no IBP)?"""
import random
from face import *
random.seed(8); d=random.randrange(P); M=random.randrange(P); fc=Face(d,{'h1':M}); fc.raw=True
B=fc.graph([(0,),(0,1),(0,)],[0,1,1,0],{0:'s',1:'h1'})
lf={k:v for k,v in B.get((0,0,2),{}).items() if v}
# F2_1 integrand in the same raw form: keys (M,(Lpow,Epow))
g=Graph(1,[(0,)],[0,0]); N=g.run('p'); F=defaultdict(int)
for key,pol in N.items():
    n=len(key)
    for e,c in pol.to_dict().items():
        v=int(c.p)*iv(int(c.q))%P*pow(d,int(e[0]),P)%P; poly={(int(e[1]),0):1}
        for _ in range(int(e[2])):
            q=defaultdict(int)
            for (x,y),cc in poly.items(): q[(x+1,y)]+=cc*H; q[(x,y+1)]+=cc*(P-H)
            poly=q
        for (x,y),cc in poly.items(): F[((M,(x,n-y)),)]=(F[((M,(x,n-y)),)]+v*cc)%P
F={k:v for k,v in F.items() if v}
diff={k:(lf.get(k,0)-4*F.get(k,0))%P for k in set(lf)|set(F)}; diff={k:v for k,v in diff.items() if v}
print('raw structures of bare f2b:',sorted(k for k,v in B.items() if any(v.values())))
print('integrand terms: face',len(lf),' 4F2_1',len(F),' difference nonzero terms:',len(diff)); print(sorted(diff)[:12])
