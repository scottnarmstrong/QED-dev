# independent check of proj_all.out (before IBP): explicit gamma matrices in d = 4, 6, 8, random complex momenta, numerical q- and mass-derivatives
import numpy as np, itertools
from fractions import Fraction as Fr
raw=eval(open('ctdr/proj_all.out').read()); rng=np.random.default_rng(3)
def gammas(d):
    X=np.array([[0,1],[1,0]],complex);Y=np.array([[0,-1j],[1j,0]]);Z=np.diag([1,-1]).astype(complex);I=np.eye(2)
    k=d//2;G=[]
    for j in range(k):
        for A in(X,Y):
            m=np.eye(1)
            for i in range(k): m=np.kron(m,Z if i<j else A if i==j else I)
            G.append(m)
    return np.array(G)
V2=[(2,((1,4),(3,5))),(2,((1,5),(3,4))),(3,((1,4),(2,5))),(3,((1,5),(2,4))),(4,((1,3),(2,5))),(4,((1,5),(2,3)))]
def run(d):
    G=gammas(d);n=G.shape[1];one=np.eye(n);sl=lambda v:np.tensordot(v,G,1)
    P=np.zeros(d,complex);P[0]=1;k=rng.normal(size=(2,d))*.7+1j*rng.normal(size=(2,d))*.4
    def line(npts,ext,prs,p1,p2,M,dress=None):
        # returns Gamma^mu (sum over photon indices) ; momentum p1 before ext, p2 after ; ext=None: self-energy
        def mom(j):
            q=(p1 if ext is None or j<ext else p2).copy()
            for t,(a,b) in enumerate(prs):
                if a<=j<b: q=q-k[t]
            return q
        S=[np.linalg.inv(sl(mom(j))-M*one) for j in range(1,npts)]
        idx={}
        for t,(a,b) in enumerate(prs): idx[a]=t;idx[b]=t
        out=np.zeros((d if ext else 1,n,n),complex)
        for al in itertools.product(range(d),repeat=len(prs)):
            L=None
            for mu in range(d if ext else 1):
                L=one
                for j in range(npts,0,-1):
                    L=L@(G[mu] if j==ext else G[al[idx[j]]])
                    if j>1: L=L@S[j-2]
                out[mu]+=L
        ph=1
        for t in range(len(prs)): ph*=k[t]@k[t]
        return out/ph
    gv=lambda gr,q,M:sum(line(3 if len(p)==1 else 5,e,p,P-q/2,P+q/2,M) for e,p in gr)
    norm=4/n
    def X(gr,M):
        h=1e-4;tot=0
        def tr(al,q):
            g=gv(gr,q,M);return sum(np.trace((sl(P-q/2)+one)@(G[m]@G[al]-G[al]@G[m])@(sl(P+q/2)+one)@g[m]) for m in range(d))
        for al in range(1,d):
            e=np.zeros(d,complex);e[al]=h
            tot+=(8*(tr(al,e)-tr(al,-e))-(tr(al,2*e)-tr(al,-2*e)))/(12*h)
        g=gv(gr,0*P,M);H=sl(P)+one
        return norm*(tot-(d-1)**2*sum(np.trace(H@G[m]@H@g[m]) for m in range(d)))
    SE={1:[(2,((1,2),))],2:[(4,((1,4),(2,3))),(4,((1,3),(2,4)))]}
    def Sg(L,M,s=1.):
        return norm/4*np.trace((sl(P)+one)@sum(line(a,None,p,s*P,s*P,M)[0] for a,p in SE[L]))
    D=lambda f,x,h=1e-3:(8*(f(x+h)-f(x-h))-(f(x+2*h)-f(x-2*h)))/(12*h)
    A=[k[0]@k[0],k[1]@k[1],(P-k[0])@(P-k[0])-1,(P-k[1])@(P-k[1])-1,(P-k[0]-k[1])@(P-k[0]-k[1])-1]
    tab=lambda nm:sum(sum(float(Fr(c))*d**i for i,c in enumerate(cs))*np.prod([a**(-float(e)) if e else 1 for a,e in zip(A,ix)]) for ix,cs in raw[nm].items())
    o1=[(2,((1,3),))]
    r={'X1':X(o1,1.),'X1p':D(lambda m:X(o1,m),1.),'S1':Sg(1,1.),'S1d':D(lambda s:Sg(1,1.,s),1.),'S1m':D(lambda m:Sg(1,m),1.),
       'S1dm':D(lambda m:D(lambda s:Sg(1,m,s),1.),1.),'S2':Sg(2,1.),'S2d':D(lambda s:Sg(2,1.,s),1.)}
    h=1e-2;f=lambda m:X(o1,m); r['X1pp']=(-f(1+2*h)+16*f(1+h)-30*f(1.)+16*f(1-h)-f(1-2*h))/(12*h*h)
    if d<8: r['X2']=X(V2,1.)
    if d==4: r['X2p']=D(lambda m:X(V2,m),1.)
    print('d',d,{nm:float('%.1e'%(abs(v/tab(nm)-1))) for nm,v in r.items()},flush=True)
for d in(4,6,8): run(d)
