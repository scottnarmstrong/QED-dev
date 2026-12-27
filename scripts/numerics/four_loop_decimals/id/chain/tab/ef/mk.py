"""Matchings and trace data of the words with two photons."""
import numpy as np, itertools, sys
P='@W@/id/link/tables.txt'
L=[l.split() for l in open(P)]; pos=0; W={}
while pos<len(L):
    n,k=int(L[pos][0]),int(L[pos][1]); pos+=1
    for _ in range(k):
        w=tuple(int(x) for x in L[pos]); rows=[[int(x) for x in r] for r in L[pos+1:pos+1+2*n]]; nt=int(L[pos+1+2*n][0])
        T=[[int(x) for x in r] for r in L[pos+2+2*n:pos+2+2*n+nt]]; pos+=2+2*n+nt
        if n==3: W[w]=T
def match(S):
    if not S: return [[]]
    return [[(S[0],S[i])]+m for i in range(1,len(S)) for m in match(S[1:i]+S[i+1:])]
B=[()]
for r in (2,4,6):
    for S in itertools.combinations(range(6),r):
        B+= [tuple(m) for m in match(list(S))]
assert len(B)==76
C={}
for w,T in W.items():
    d={b:0 for b in B}
    for t in T:
        m=tuple(sorted(tuple(sorted((t[2+2*z],t[3+2*z]))) for z in range(t[1]))); d[m]+=t[0]
    C[w]=[d[b] for b in B]
i_=1j
g=[np.array(m,complex) for m in ([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]],[[0,0,0,1],[0,0,1,0],[0,-1,0,0],[-1,0,0,0]],[[0,0,0,-i_],[0,0,i_,0],[0,i_,0,0],[-i_,0,0,0]],[[0,0,1,0],[0,0,0,-1],[-1,0,0,0],[0,1,0,0]])]
me=np.array([-1,1,1,1.]); rng=np.random.default_rng(5)
def prop(M,v):
    p=np.array([1j*v[0],v[1],v[2],v[3]]); sl=sum(me[m]*p[m]*g[m] for m in range(4)); return (M*np.eye(4)-sl)/(np.sum(me*p*p)+M*M)
def code(l):
    f=[x for x in l if x!='L'][0]; return tuple(0 if x=='L' else (1 if x==f else 2) for x in l)
words=sorted(set(itertools.permutations(['L',0,0,1,1],5)),key=str); assert len(words)==30
worst=0
for l in words:
    x=rng.normal(size=4); q=rng.normal(size=(2,4)); kk=np.array([0,rng.normal()*2,0,0])
    line=lambda done: x+(0 if 'L' in done else 1)*kk+sum((q[c] if list(done).count(c)==1 else 0*x) for c in (0,1))
    v=[line(l[:i]) for i in range(6)]; tot=0
    for nu in itertools.product(range(4),repeat=2):
        for a in range(4):
            A=g[a]@prop(1.,v[0])
            for i,y in enumerate(l): A=A@(g[a] if y=='L' else g[nu[y]])@prop(1.,v[i+1])
            tot+=me[a]*me[nu[0]]*me[nu[1]]*np.trace(A)
    c=C[(0,)+code(l)]
    val=-4*sum(cc*np.prod([v[i]@v[j] for i,j in b]) for cc,b in zip(c,B))/np.prod([u@u+1 for u in v])
    worst=max(worst,abs(tot-val)/abs(val))
print('P1b, 30 words, largest relative deviation',worst)
if __name__=='__main__':
    h,wt=np.polynomial.hermite.hermgauss(4); dev=0
    for trial in range(3):
        LL=np.zeros((9,3)); ee=np.zeros(9); l=words[rng.integers(30)]
        for i in range(6):
            LL[i]=[1]+[1 if list(l[:i]).count(c)==1 else 0 for c in (0,1)]; ee[i]=0 if 'L' in l[:i] else 1
        LL[6]=[0,1,0]; LL[7]=[0,0,1]; be=np.concatenate([rng.exponential(size=8)+.1,[0]]); kap=1.3
        A=(LL.T*be)@LL; gv=(be*ee)@LL; U=np.linalg.det(A); adj=np.linalg.inv(A)*U
        gS=adj@gv/U; gC=adj/(2*U); gF=gv@adj@gv
        cov=LL@gC@LL.T; mean=ee-LL@gS; rad=be@ee**2-gF/U; z=kap**2
        def M1(p): return 4*cov[p]+z*mean[p[0]]*mean[p[1]]
        def con(p,r):
            (i,j),(k,l_)=p,r; c=cov; m=mean
            return 4*(c[i,k]*c[j,l_]+c[i,l_]*c[j,k])+z*(c[i,k]*m[j]*m[l_]+c[i,l_]*m[j]*m[k]+c[j,k]*m[i]*m[l_]+c[j,l_]*m[i]*m[k])
        def M3(p,q,r):
            s=M1(p)*M1(q)*M1(r)+con(p,q)*M1(r)+con(p,r)*M1(q)+con(q,r)*M1(p); c=cov; m=mean
            for a in (0,1):
                for b in (0,1):
                    for e in (0,1):
                        s+=4*c[p[a],q[b]]*c[q[1-b],r[e]]*c[r[1-e],p[1-a]]
                        for (u,v,w) in ((p,q,r),(q,p,r),(r,p,q)):
                            s+=z*c[u[a],v[b]]*c[u[1-a],w[e]]*m[v[1-b]]*m[w[1-e]]
            return s
        R=np.linalg.cholesky(np.linalg.inv(A))
        Y=np.array(list(itertools.product(h,repeat=3))); WW=np.array([np.prod(x) for x in itertools.product(wt,repeat=3)])
        X=[(-kap*gS*(mu==1))[None,:]+Y@R.T for mu in range(4)]
        V=[X[mu]@LL.T+kap*ee*(mu==1) for mu in range(4)]
        base=[]
        for mu in range(4):
            wmu=WW*np.exp(np.sum(Y**2,1)-np.sum(be*V[mu]**2,1))/np.sqrt(U)
            base.append(wmu)
        def quad(pairs):
            tot=0
            for mus in itertools.product(range(4),repeat=len(pairs)):
                t=1
                for mu in range(4):
                    f=np.ones(len(WW))
                    for (i,j),m_ in zip(pairs,mus):
                        if m_==mu: f=f*V[mu][:,i]*V[mu][:,j]
                    t*=np.sum(base[mu]*f)
                tot+=t
            return tot
        pref=np.pi**6/U**2*np.exp(-z*rad)
        for pairs,val in (([],1),([(0,3)],M1((0,3))),([(0,3),(1,4)],M1((0,3))*M1((1,4))+con((0,3),(1,4))),([(0,3),(1,4),(2,5)],M3((0,3),(1,4),(2,5))),([(0,0),(0,1),(1,7)],M3((0,0),(0,1),(1,7)))):
            a=quad(pairs); dev=max(dev,abs(a/(pref*val)-1))
    print('P1a, largest relative deviation',dev)
    print('entries',sum(map(len,C.values())),'max',max(max(map(abs,c)) for c in C.values()))
