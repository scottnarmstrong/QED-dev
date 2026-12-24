"""Label sets (d=4) of restricted lower-loop pieces: chosen external positions and mass-insertion lines."""
import tr; from tr import *
def evalsel(nm,n,rng,ext,ins,H2=True):
    """ext: set of segment indices carrying the external vertex; ins: None or denominator line on which one unit mass insertion sits (all copies)"""
    V,m2,z,nl=geom(nm); g,dim=gam(n); met=[1]+[-1]*(n-1); gl=[met[m]*g[m]%p for m in range(n)]; E=np.eye(dim,dtype=np.int64); H=(E+g[0])%p; h=inv(2)
    dot=lambda a,b:sum(met[i]*a[i]*b[i] for i in range(4))%p
    k=[[rng.randrange(p) for _ in range(4)] for _ in range(nl)]+[[1,0,0,0]]
    mom=[[sum(V[i][r]*k[r][m] for r in range(nl+1))%p for m in range(4)] for i in range(len(V))]
    D=[(dot(v,v)-m2[i])%p for i,v in enumerate(mom)]; seg=SEG[nm]; ph=FAM[nm][0]; L=len(seg)
    Pq={q:(sum(mom[q][m]*gl[m] for m in range(4))+E)%p*inv(D[q])%p for q in set(seg)}
    t4=lambda M:int(np.trace(M)%p)*4*inv(dim)%p
    def chain(S,vert,mus):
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
    y=0
    for j in ext:
        sl=[seg[i] if i<=j else seg[i-1] for i in range(L+1)]; vert=ph[:j+1]+['x']+ph[j+1:]
        for pl in ([None] if ins is None else [i for i in range(L+1) if sl[i]==ins]):
            S=[Pq[sl[i]] if i!=pl else mm(Pq[sl[i]],Pq[sl[i]]) for i in range(L+1)]
            V0=[chain(S,vert,g[mu]) for mu in range(n)]
            for mu in range(n): y-=(n-1)**2*t4(mm(H,gl[mu],H,V0[mu]))
            for a in range(1,n):
                dS=[]
                for i in range(L+1):
                    q=Pq[sl[i]]; s=mm(q,g[a],q) if i!=pl else (mm(q,g[a],q,q)+mm(q,q,g[a],q))%p
                    dS.append(s*((h if i<=j else -h)%p)%p)
                for mu in range(n):
                    B=(gl[mu]@g[a]-g[a]@gl[mu])%p; y-=h*t4(mm((mm(H,B,g[a])-mm(g[a],B,H))%p,V0[mu]))
                    W=sum(chain([dS[q] if q==i else S[q] for q in range(L+1)],vert,g[mu]) for i in range(L+1))%p
                    y-=t4(mm(H,B,H,W))
    for q in PHOT[nm]: y=y*inv(D[q])%p
    return y%p,D
def solve(nm,ext,ins,unk,seed=1,n=4,f=None):
    rng=random.Random(seed); rows=[]
    for _ in range(len(unk)+4):
        y,D=evalsel(nm,n,rng,ext,ins); iD=[inv(x) for x in D]
        def ex(l):
            r=1
            for q,i,e in zip(D,iD,l): r=r*pow(q if e<=0 else i,abs(e),p)%p
            return r
        rows.append([ex(l) for l in unk]+[y])
    A=np.array(rows,dtype=np.int64); r0=0; pv=[]; N=len(unk)
    for c in range(N):
        nz=np.nonzero(A[r0:,c])[0]
        if not len(nz): continue
        q=r0+nz[0]; A[[r0,q]]=A[[q,r0]]; A[r0]=A[r0]*inv(A[r0,c])%p
        o=np.nonzero(A[:,c])[0]; o=o[o!=r0]; A[o]=(A[o]-A[o,c][:,None]*A[r0][None])%p; pv.append(c); r0+=1
    ok=not A[r0:,N].any(); return ok,r0==N,{unk[c]:int((A[i,N]+p//2)%p-p//2) for i,c in enumerate(pv) if A[i,N]}
def grid(hi,lo,smin,smax): return [l for l in itertools.product(*[range(a,b+1) for a,b in zip(lo,hi)]) if smin<=sum(l)<=smax]
if __name__=='__main__':
    import time,sys
    out={}
    if sys.argv[1]=='2b':
        jobs=[('2b_e',[1],None,(1,1,2,2,0)),('2b_o',[0,2],None,(1,1,3,1,0)),('2b_me',[1],3,(1,1,2,3,0)),('2b_mo',[0,2],3,(1,1,3,2,0))]
    elif sys.argv[1]=='2a':
        jobs=[('2a_all',[0,1,2],None,(1,1,2,2,2))]
    else: jobs=[('1a_all',[0],None,(1,2)),('1a_m',[0],1,(1,3))]
    for nm,ext,ins,hi in jobs:
        t=time.time(); nn=nm[:2]; lo=(-1,-1,-1,-1,-2) if nn=='2b' else (-1,-1,-1,-1,-1) if nn=='2a' else (-1,-1); sm=sum(hi) if nn!='2b' else {'2b_e':6,'2b_o':6,'2b_me':7,'2b_mo':7}[nm]; low=max(1,sm-4)
        unk=grid(hi,lo,low,sm); ok,uq,S=solve(nn,ext,ins,unk); print(nm,'unknown',len(unk),'ok',ok,'unique',uq,'nonzero',len(S),round(time.time()-t,1),flush=True)
        json.dump([[list(k),v] for k,v in S.items()] if ok else None,open(f'pc_{nm}.json','w'))
