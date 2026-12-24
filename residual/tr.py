"""Full d-dimensional numerators of the one/two-loop pieces: Lean targets + scaleless completion fitted to integer-dimension traces."""
import numpy as np,itertools,random,sys,json
from low import tgt,P as PP,d
from data import R,family
p=134217689  # prime < 2^27, = 1 mod 4 ?
def isp(q):
    return all(q%a for a in range(2,12000))
while not(isp(p) and p%4==1): p-=2
I=next(pow(a,(p-1)//4,p) for a in range(2,50) if pow(pow(a,(p-1)//4,p),2,p)==p-1)
inv=lambda a:pow(int(a)%p,p-2,p)
one2=np.eye(2,dtype=np.int64);sx=np.array([[0,1],[1,0]]);sy=np.array([[0,-I],[I,0]])%p;sz=np.array([[1,0],[0,-1]])%p
def mm(*M):
    r=M[0]
    for m in M[1:]: r=(r@m)%p
    return r
def gam(n):
    k=max(2,(n+1)//2)
    def kr(l):
        r=np.eye(1,dtype=np.int64)
        for a in l:r=np.kron(r,a)%p
        return r
    eu=[kr([sz]*i+[s]+[one2]*(k-1-i)) for i in range(k) for s in (sx,sy)]
    return ([eu[0]]+[I*e%p for e in eu[1:]])[:n],2**k
FAM={'1a':([0,0],[1,1],[1]),'2a':([0,1,0,1],None,[2,3,4]),'2b':([0,1,1,0],None,[2,3,2])}
PHOT={'1a':[0],'2a':[0,1],'2b':[0,1]}
def geom(nm):
    q,c,z=family(R+f'ThreeLoopE/SetECertF{nm}Family.lean','f'+nm); V=[]; nl=len(q[0])-1
    for Q in q:
        i=next(i for i in range(nl+1) if Q[i][i]); v=[Q[i][j] for j in range(nl+1)]
        V.append([-x for x in v] if v[nl]==-1 else v)
    return V,[abs(x) for x in c],z,nl
SEG={'1a':[1],'2a':[2,3,4],'2b':[2,3,2]}
def evalpt(nm,kind,ins,n,rng):
    """kind p,t,S ; ins = number of mass insertions (sum over all placements, S->S.S)"""
    V,m2,z,nl=geom(nm); g,dim=gam(n); met=[1]+[-1]*(n-1); gl=[met[m]*g[m]%p for m in range(n)]; E=np.eye(dim,dtype=np.int64); H=(E+g[0])%p; h=inv(2)
    nn=min(n,4); dot=lambda a,b:sum(met[i]*a[i]*b[i] for i in range(nn))%p
    k=[[rng.randrange(p) for _ in range(nn)] for _ in range(nl)]+[[1]+[0]*(nn-1)]
    mom=[[sum(V[i][r]*k[r][m] for r in range(nl+1))%p for m in range(nn)] for i in range(len(V))]
    D=[(dot(v,v)-m2[i])%p for i,v in enumerate(mom)]
    Pq={q:(sum(mom[q][m]*gl[m] for m in range(nn))+E)%p*inv(D[q])%p for q in SEG[nm]}
    ph=FAM[nm][0]; seg=SEG[nm]; L=len(seg); sgp=1
    tr=lambda M:int(np.trace(M)%p)*4*inv(dim)%p
    def chain(S,vert,mus):   # S: propagators in order, vert: list of vertex index (int photon tag) or ('x',matrix)
        t=np.zeros((dim,dim),dtype=np.int64)
        for a in itertools.product(range(n),repeat=nl):
            M=E
            for i,v in enumerate(vert):
                M=mm(mus if v=='x' else g[a[v]],M)
                if i<len(S): M=mm(S[i],M)
            s=1
            for x in a: s*=met[x]
            t=(t+s*M)%p
        return t
    y=0; phf=1
    for q in PHOT[nm]: phf=phf*inv(D[q])%p
    def places(m): return itertools.combinations_with_replacement(range(m),ins)
    def dress(S,pl):
        S=list(S)
        for i in pl: S[i]=mm(S[i],E,Pq_of[i])
        return S
    if kind=='S':
        for pl in places(L):
            S=[Pq[q] for q in seg]
            for i in pl: S[i]=mm(S[i],Pq[seg[i]])
            y+=tr(mm(H,chain(S,ph,None)))
        return y*phf%p,D
    for j in range(L):
        sl=[seg[i] if i<=j else seg[i-1] for i in range(L+1)]; vert=ph[:j+1]+['x']+ph[j+1:]
        for pl in places(L+1):
            mult=[1+pl.count(i) for i in range(L+1)]
            pw=lambda i,m:mm(*([Pq[sl[i]]]*m))
            S=[pw(i,mult[i]) for i in range(L+1)]
            V0=[chain(S,vert,g[mu]) for mu in range(n)]
            for mu in range(n): 
                t=tr(mm(H,gl[mu],H,V0[mu])); y+= t if kind=='t' else -(n-1)**2*t
            if kind=='p':
                for a in range(1,n):
                    dS=[]
                    for i in range(L+1):
                        s=np.zeros((dim,dim),dtype=np.int64)
                        for m in range(1,mult[i]+1): s=(s+mm(pw(i,m),g[a],pw(i,mult[i]+1-m)))%p
                        dS.append(s*((h if i<=j else -h)%p)%p)
                    for mu in range(n):
                        B=(gl[mu]@g[a]-g[a]@gl[mu])%p; y+=-h*tr(mm((mm(H,B,g[a])-mm(g[a],B,H))%p,V0[mu])); 
                        if nl==2 and False: pass
                        W=sum(chain([dS[q] if q==i else S[q] for q in range(L+1)],vert,g[mu]) for i in range(L+1))%p
                        y-=tr(mm(H,B,H,W))
    return y*phf%p,D
def fit(nm,kind,ins,n,name,pad=1,smax=None,fac=1,seed=1):
    V,m2,z,nl=geom(nm); T=[(tuple(l),c) for l,c in tgt(name)]; NV=len(V)
    sc=lambda l:any(all(l[i]<=0 for i in S) for S in z)
    T=[t for t in T if not sc(t[0])]
    hi=[max(t[0][i] for t in T) for i in range(NV)]; lo=[min(0,min(t[0][i] for t in T)) for i in range(NV)]
    top=max(sum(t[0]) for t in T); bot=min(sum(t[0]) for t in T)
    unk=[l for l in itertools.product(*[range(a-pad,b+1) for a,b in zip(lo,hi)]) if sc(l) and bot-1<=sum(l)<=top]
    rng=random.Random(seed); rows=[]
    ev=lambda c:sum(v*n**i for i,v in enumerate(c))
    for _ in range(len(unk)+4):
        y,D=evalpt(nm,kind,ins,n,rng); iD=[inv(x) for x in D]
        def ex(l):
            r=1
            for q,i,e in zip(D,iD,l): r=r*pow(q if e<=0 else i,abs(e),p)%p
            return r
        rows.append([ex(l) for l in unk]+[(fac*y-sum(ev(c)*ex(l) for l,c in T))%p])
    A=np.array(rows,dtype=np.int64); r0=0; pv=[]; N=len(unk)
    for c in range(N):
        q=next((i for i in range(r0,len(A)) if A[i,c]),None)
        if q is None: continue
        A[[r0,q]]=A[[q,r0]]; A[r0]=A[r0]*inv(A[r0,c])%p
        o=[i for i in range(len(A)) if i!=r0 and A[i,c]]; A[o]=(A[o]-A[o,c][:,None]*A[r0][None])%p; pv.append(c); r0+=1
    ok=not A[r0:,N].any()
    return ok,{unk[c]:int((A[i,N]+p//2)%p-p//2) for i,c in enumerate(pv) if A[i,N]},N,r0
if __name__=='__main__':
    for nm,k,i,name in (('1a','p',0,'F1aV0p'),('1a','t',0,'F1aV0t'),('1a','S',0,'F1aS0'),('1a','p',1,'F1aV1p'),('1a','t',1,'F1aV1t')):
        for fac in (1,-1,2,-2,4,-4):
            r=fit(nm,k,i,4,name,fac=fac)
            if r[0]: print(name,'fac',fac,r); break
        else: print(name,'no fit',r[2:])
