# Lemma check at 2 and 3 loops, all irreducible words: if h_A(v)<=h_U(v), then v+ and v- satisfy it too and h_U(v)=h_U(v+)+h_U(v-).
import itertools,numpy as np
from rays import polys
def words(n):
    out=set()
    for p in itertools.permutations([i for i in range(n)]*2):
        seen=[];q=[]
        for c in p:
            if c not in seen: seen.append(c)
            q.append(seen.index(c))
        q=tuple(q)
        if all(set(q[:k])&set(q[k:]) for k in range(1,2*n)): out.add(q)
    return sorted(out)
rng=np.random.default_rng(1)
for n in (2,3):
    for w in words(n):
        _,E,U,A=polys(w)
        tot=mixn=bad=0; z=0; zbad=0; ctrl=0; cn=0
        for _ in range(20):
            V=rng.integers(-3,4,size=(20000,E))
            V[:10000,:n]*=2      # favour soft scaling
            V[:5000]*=(rng.random((5000,E))<.6)
            h=lambda P,X:(X@P.T).max(1)
            hu,ha=h(U,V),h(A,V); ok=ha<=hu
            X=V[ok]; P=np.maximum(X,0);M=np.minimum(X,0)
            b=(h(U,P)+h(U,M)!=hu[ok])|(h(A,P)>h(U,P))|(h(A,M)>h(U,M))
            tot+=ok.sum(); mixn+=((X[:,:n].min(1)<0)&(X[:,:n].max(1)>0)).sum(); bad+=b.sum()
            # one-signed, zero U weight
            pos=(X.min(1)>=0)&(X.max(1)>0); neg=(X.max(1)<=0)&(X.min(1)<0); hx=hu[ok]
            zbad+=(pos&(hx<=0)).sum(); z+=(neg&(hx==0)).sum()
            # control: A alone (no comparison with U) is NOT additive
            c=h(A,np.maximum(V,0))+h(A,np.minimum(V,0))!=ha; ctrl+=c.sum()
        print(''.join(map(str,w)),"in cone",tot,"mixed photon signs",mixn,"violations",bad,"| v>=0 with hU<=0:",zbad,"| v<=0 with hU=0:",z,"| control(A alone) violations",ctrl,flush=True)
