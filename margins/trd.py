"""Exact merged numerator at integer dimension n=6: fit of the scaleless labels from pointwise traces (mod p<2^29)."""
import sys,time,json
src=open('chk2.py').read().split("rng=random.Random(3)")[0]
exec(src.split("# Minkowski")[0])
from compl_util import isz
n=int(sys.argv[2]); x=sys.argv[1]; fi='abcdefghij'.index(x)
one2=np.eye(2,dtype=np.int64); k_=(n+1)//2; dim=2**k_
def kr(l):
    r=np.eye(1,dtype=np.int64)
    for a in l: r=np.kron(r,a)%p
    return r
eu=[]
for i in range(k_):
    for s in (sx,sy): eu.append(kr([sz]*i+[s]+[one2]*(k_-1-i)))
g=[eu[0]]+[I*e%p for e in eu[1:]]; met=[1]+[-1]*(n-1); E4=np.eye(dim,dtype=np.int64)
g=g[:n]; gl=[met[m]*g[m]%p for m in range(n)]; inv=lambda a:pow(int(a)%p,p-2,p)
sl=lambda v:sum(int(v[m])*gl[m]%p for m in range(4))%p
dot=lambda a,b:sum(met[m]*int(a[m])*int(b[m]) for m in range(4))%p
F=setE(x); V,m2=geom(F); V=[[-z for z in v] if v[3]==-1 else v for v in V]; seg=SEG[fi];ph=PH[fi]
r=np.array(list(itertools.product(range(n),repeat=3))); sg=np.array([met[a]*met[b]*met[c] for a,b,c in r])%p; G=np.array(g); H=(E4+g[0])%p
def trm(A,B): return int((A*B.T%p).sum()%p)
wt=[]
for mu in range(n):
    for a in range(1,n):
        B=(gl[mu]@g[a]-g[a]@gl[mu])%p; wt.append((mu,a,mm(H,B,H),(mm(H,B,g[a])-mm(g[a],B,H))%p))
def tracept(k):
    mom=[[sum(V[i][q]*k[q][m] for q in range(4))%p for m in range(4)] for i in range(9)]
    D=[(dot(v,v)-m2[i])%p for i,v in enumerate(mom)]; iD=[inv(z) for z in D]
    SS={q:(sl(mom[q])+E4)*iD[q]%p for q in set(seg)}; y=0; h=inv(2)
    for j in range(5):
        slots=[seg[i] if i<=j else seg[i-1] for i in range(6)]; S=[SS[q] for q in slots]
        # prefix/suffix: left part (after vertex) and right part, with derivative: generic a handled by loops
        vi=iter(range(6)); vert=[None if i==j+1 else next(vi) for i in range(7)]
        # right = P_j G_j ... P_0 G_0 ; left = G_6 P_5 ... G_{j+2} P_{j+1}
        def chain(lo,hi,start,mark=None,a=None):
            M=start
            for i in range(lo,hi):
                if vert[i] is not None: M=mm(G[r[:,ph[vert[i]]]],M)
                if i<6: M=mm((S[i] if i!=mark else mm(S[i],g[a],S[i]))[None],M)
            return M
        idm=np.broadcast_to(E4,(len(r),dim,dim))
        R0=chain(0,j+1,idm); L0=chain(j+1,7,idm) if False else None
        # after external vertex slot j+1: first P_{j+1}, then G_{j+2},...
        def left(mark=None,a=None):
            M=mm((S[j+1] if mark!=j+1 else mm(S[j+1],g[a],S[j+1]))[None],idm) if j+1<6 else idm
            return chain(j+2,7,M,mark,a)
        L0=left(); 
        dR={a:sum(chain(0,j+1,idm,m,a) for m in range(j+1))%p for a in range(1,n)}
        dL={a:sum(left(m,a) for m in range(j+1,6))%p for a in range(1,n)}
        V0=[(mm(L0,g[mu][None],R0)*sg[:,None,None]%p).sum(0)%p for mu in range(n)]
        for mu,a,w1,w2 in wt:
            W=((mm(L0,g[mu][None],dR[a])-mm(dL[a],g[mu][None],R0))%p*sg[:,None,None]%p).sum(0)%p*h%p
            y=(y-trm(w1,W)-h*trm(w2,V0[mu]))%p
        for mu in range(n): y=(y-(n-1)**2*trm(mm(H,gl[mu],H),V0[mu]))%p
    y=y*iD[0]*iD[1]*iD[2]%p*4*inv(dim)%p
    return y,D,iD
M=merged(F); T={tuple(l):c for l,c in F['T'] if not isz(F,l)}
nu=[max(0,max(l[i] for l in M)) for i in range(9)]; lo=[min(l[i] for l in M) for i in range(9)]
unk=[l for l in M if isz(F,l)]; big=set(unk); mo=max(sum(nu)-sum(q) for q in M)
for rr in range(int(sys.argv[3])):
    for l in list(big):
        for i in range(9):
            for s in (-1,1):
                m=l[:i]+(l[i]+s,)+l[i+1:]
                if lo[i]<=m[i]<=nu[i] and isz(F,m) and sum(nu)-sum(m)<=mo: big.add(m)
unk=sorted(big); N=len(unk); print(F['name'],'n',n,'unknown',N,flush=True)
rng=random.Random(11); rows=[]; t=time.time()
def ex(D,iD,l):
    v=1
    for q,i,e in zip(D,iD,l): v=v*pow(q if e<=0 else i,abs(e),p)%p
    return v
for t_ in range(N+6):
    k=[[rng.randrange(p) for _ in range(4)] for _ in range(3)]+[[1,0,0,0]]
    y,D,iD=tracept(k); rows.append([ex(D,iD,l) for l in unk]+[(y-sum(ev(c,n)*ex(D,iD,l) for l,c in T.items()))%p])
    if t_==0: print('one point',round(time.time()-t,2),'s',flush=True)
A=np.array(rows,dtype=np.int64); r0=0; piv=[]
for c in range(N):
    q=next((i for i in range(r0,len(A)) if A[i,c]),None)
    if q is None: continue
    A[[r0,q]]=A[[q,r0]]; A[r0]=A[r0]*inv(A[r0,c])%p
    o=[i for i in range(len(A)) if i!=r0 and A[i,c]]; A[o]=(A[o]-A[o,c][:,None]*A[r0][None]%p)%p
    piv.append(c); r0+=1
ok=not A[r0:,N].any(); sol={unk[c]:int((A[i,N]+p//2)%p-p//2) for i,c in enumerate(piv) if A[i,N]}
print('consistent',ok,'rank',r0,'nonzero',len(sol),'max',max(map(abs,sol.values())) if sol else 0,'time',round(time.time()-t))
json.dump([[list(l),v] for l,v in sol.items()] if ok else None,open(f'S_{x}_{n}.json','w'))
