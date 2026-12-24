# Independent check: ordinary Dirac matrices, momenta random in all d dimensions, complex floats.
# usage: explicit.py fam d [irr]    (irr: odd d with the irreducible matrices, half the size)
import sys, numpy as np
from common import *
from loader import completion
f=int(sys.argv[1]); d=int(sys.argv[2]); irr=len(sys.argv)>3; l='abcdefghij'[f]
X=np.array([[0,1],[1,0]],complex);Y=np.array([[0,-1j],[1j,0]]);Zz=np.diag([1,-1]).astype(complex)
def euclid(n):
    k=(n+1)//2; o=[]
    for a in range(k):
        for q in (X,Y):
            m=np.eye(1)
            for b in range(k): m=np.kron(m,Zz if b<a else q if b==a else np.eye(2))
            o.append(m)
    if irr and n%2:
        o=euclid2(n-1); m=np.eye(len(o[0]),dtype=complex)
        for q in o: m=m@q
        o.append(m/np.sqrt((m@m)[0,0]))
    return o[:n]
def euclid2(n):
    global irr; s=irr; irr=False; o=euclid(n); irr=s; return o
e=euclid(d); g=np.array([e[0]]+[1j*x for x in e[1:]]); n=len(g[0]); eta=np.array([-1]+[1]*(d-1)); Id=np.eye(n)
for m in range(d):
    for q in range(d): assert np.allclose(g[m]@g[q]+g[q]@g[m],(-2*eta[m] if m==q else 0)*Id)
gl=eta[:,None,None]*g; H=Id+g[0]; tr=lambda x: np.trace(x)*4/n
order,seg,C,M=kin(f)
T=D2(target(l)); K=completion(l)
for seed in range(2):
    r=np.random.default_rng(seed); k=np.zeros((4,d),complex); k[:3]=r.normal(size=(3,d))*.6+1j*r.normal(size=(3,d))*.4; k[3,0]=1
    mom=np.array(C)@k; D=(eta*mom*mom).sum(1)+np.array(M)
    N=[Id-np.tensordot(eta*mom[s],g,1) for s in seg]
    R=np.indices((d,d,d)).reshape(3,-1); sg=eta[R[0]]*eta[R[1]]*eta[R[2]]
    tot=0
    for j in range(5):
        Ns=[N[s if s<=j else s-1] for s in range(6)]; Ds=[D[seg[s if s<=j else s-1]] for s in range(6)]
        def line(P,mu):
            v=np.broadcast_to(Id,(d**3,n,n)).copy()
            for q in range(7):
                G=g[mu][None] if q==j+1 else g[R[order[q if q<j+1 else q-1]]]
                v=G@v
                if q<6: v=P[q]@v
            return np.tensordot(sg,v,1)
        val=0
        for mu in range(d):
            V0=line(Ns,mu); val+=-(d-1)**2*tr(-H@gl[mu]@H@V0)
            for a in range(1,d):
                B=gl[mu]@g[a]-g[a]@gl[mu]
                val+=.5*tr((H@B@g[a]-g[a]@B@H)@V0)
                W=0
                for i in range(6):
                    P=list(Ns); P[i]=Ns[i]@g[a]@Ns[i]; W=W+(.5 if i<=j else -.5)/Ds[i]*line(P,mu)
                val+=tr(-H@B@H@W)
        tot+=val/(D[0]*D[1]*D[2]*np.prod(Ds))
    ev_=lambda L: sum(peval(c,d)*np.prod((-D)**(-np.array(q,float))) for q,c in L.items())
    t,c=ev_(T),ev_(K); print(f'f3{l} d={d} irr={irr} seed={seed} trace={tot:.10g} rel.err={abs(tot/(t+c)-1):.1e} without completion={abs(tot/t-1):.1e}',flush=True)
