from data_g import *
import collections
bad=collections.defaultdict(list); one=set()
for w in RAYS:
    oP={k:order(p,w) for k,p in P.items()}; oA={k:order(N_,w)-oP[u] for k,(N_,u) in AT_.items()}; base=sum(a*b for a,b in zip(NU,w))
    for nm,U,ex,N_,s in TERMS:
        if any(oP[a]-oP[b]<0 for a,b in ex): continue
        o=[base-2*oP[U]+sum(k*oA[a] for a,k in m) for m in N_]
        if min(o)<0: bad[nm].append((min(o),sum(z<0 for z in o),w))
for nm,U,ex,N_,s in TERMS: print(nm,'monomials',len(N_),'rays with a monomial of order<0:',len(bad[nm]),'worst',min(bad[nm],default=None),[b[2] for b in sorted(bad[nm])[:4]])
