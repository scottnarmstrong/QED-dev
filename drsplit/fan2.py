# independent fan, electrons with equal photon content merged; affine fan of U,(U+A), optionally cut by photon hyperplanes
import sys,numpy as np
from collections import defaultdict
from scipy.spatial import ConvexHull
from rays import polys,verts
from wordlist import words
def merged(w):
    n,E,U,A=polys(w); op=set(); sets=[]
    for c in w[:-1]:
        op^={c}; sets.append(tuple(sorted(op)))
    keys=sorted(set(sets)); m=n+len(keys)
    M=np.zeros((E,m),int)
    for i in range(n): M[i,i]=1
    for k,s in enumerate(sets): M[n+k,n+keys.index(s)]=1
    return n,m,np.unique(U@M,axis=0),np.unique(A@M,axis=0)   # A positive, no cancellation
def hullrays(S):
    H=ConvexHull(S); R=set()
    for q in H.equations:
        v=q[:-1]; v=v/np.abs(v)[np.abs(v)>1e-6].min()
        for k in range(1,25):
            if np.abs(v*k-np.rint(v*k)).max()<1e-4: break
        else: raise Exception(v)
        x=np.rint(v*k).astype(int); R.add(tuple(int(t) for t in x//np.gcd.reduce(x)))
    return R
for w in words(3):
    n,m,U,A=merged(w)
    if m>int(sys.argv[1]): continue
    S=verts((verts(U)[:,None]+verts(np.vstack([U,A]))[None]).reshape(-1,m))
    for cut in (0,1):
        if cut:
            if m>int(sys.argv[2]): continue
            for i in range(n):
                e=np.zeros(m,int);e[i]=1;S=verts(np.vstack([S,S+e]))
        C=[v for v in hullrays(S) if (A@np.array(v)).max()<=(U@np.array(v)).max()]
        h={v:(U@np.array(v)).max() for v in C}
        mix=[v for v in C if min(v)<0<max(v)]; z=[v for v in C if h[v]==0]
        strict=[v for v in C if (A@np.array(v)).max()<h[v]]
        zz=[v for v in z if sum(map(abs,v))!=1]
        print(''.join(map(str,w)),"dim",m,"cut" if cut else "uncut","rays in C",len(C),"mixed",len(mix),"h=0",len(z),"of which not one-line",len(zz),"with F<U",strict,"h set",sorted(set(map(int,h.values()))),flush=True)
