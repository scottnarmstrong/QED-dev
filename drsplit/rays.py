# facets (rays) of Newt(U)+Newt(U+A)+photon cube for the on-shell electron self-energy words.
import itertools,sys,numpy as np
from collections import Counter
from scipy.spatial import ConvexHull
def polys(w):
    n=len(w)//2; ch={}
    for i,c in enumerate(w): ch.setdefault(c,[]).append(i)
    ph=[tuple(ch[c]) for c in sorted(ch)]
    el=[(i,i+1) for i in range(2*n-1)]
    ed=ph+el; E=len(ed); V=2*n
    def comps(T):
        p=list(range(V))
        def f(x):
            while p[x]!=x:x=p[x]
            return x
        for e in T:
            a,b=f(ed[e][0]),f(ed[e][1])
            if a==b:return None
            p[a]=b
        return [f(x) for x in range(V)]
    U=Counter()
    for T in itertools.combinations(range(E),V-1):
        if comps(T): U[tuple(0 if e in T else 1 for e in range(E))]+=1
    A=Counter()
    for m,c in U.items():
        for e in range(n,E):
            k=list(m);k[e]+=1;A[tuple(k)]+=c
    for T in itertools.combinations(range(E),V-2):
        c=comps(T)
        if c and c[0]!=c[V-1]: A[tuple(0 if e in T else 1 for e in range(E))]-=1
    A={k:v for k,v in A.items() if v}
    assert min(A.values())>0
    return n,E,np.array(list(U)),np.array(list(A))
def verts(P):
    P=np.unique(P,axis=0)
    try: return P[ConvexHull(P).vertices]
    except Exception: return P
def rays(w,cube=True):
    n,E,U,A=polys(w)
    UA=verts(np.vstack([U,A]))
    S=verts((U[:,None]+UA[None]).reshape(-1,E))
    if cube:
        for i in range(n):
            e=np.zeros(E,int);e[i]=1
            S=verts(np.vstack([S,S+e]))
    H=ConvexHull(S)
    R=set()
    for q in H.equations:
        v=q[:-1]; m=np.abs(v)[np.abs(v)>1e-7].min(); 
        for k in range(1,13):
            x=v/m*k
            if np.abs(x-np.rint(x)).max()<1e-5: break
        else: raise Exception(v)
        x=np.rint(x).astype(int); x=x//np.gcd.reduce(x); R.add(tuple(int(t) for t in x))
    return n,E,U,A,R,len(S)
if __name__=="__main__":
    for w in sys.argv[1:]:
        n,E,U,A,R,N=rays(w)
        ok=[v for v in R if (A@np.array(v)).max()<=(U@np.array(v)).max()]
        mixph=[v for v in ok if min(v[:n])<0<max(v[:n])]
        mix=[v for v in ok if min(v)<0<max(v)]
        z=[v for v in ok if (U@np.array(v)).max()==0]
        print(w,"verts",N,"rays",len(R),"with A<=U",len(ok),"mixed photon",len(mixph),"mixed any",mix[:5],"hU=0:",len(z),"all<=0:",all(max(v)<=0 for v in z), "max sum v there",max([sum(v) for v in z],default=None),flush=True)
        if n<3: print(sorted(ok))
        allmix=[v for v in R if min(v[:n])<0<max(v[:n])]
        print("   control: mixed-photon rays outside the A<=U cone:",len(allmix),allmix[:3])
