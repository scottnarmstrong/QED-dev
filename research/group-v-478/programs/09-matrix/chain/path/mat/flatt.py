"""flatt.py M.pkl OUT HI,LO [prime] [closed|all|i,j,..] [i,j] : all rational rows r with r' + r A = 0, block by block from the top. For a block B: r_B' + r_B A_BB = - sum over the functions above. Carried along: the space of rows that are still possible. New parameters: the start values of the block. Condition: r_j W is a polynomial of degree at most deg W + 12 (W = product of the z-factors to the powers HI, LO); 100 further orders must vanish. Output in the form of flat.py (functions, form modulo one prime) for flatq.py."""
import sys,os,pickle,time; import numpy as np; from flint import nmod_poly,nmod_mat
A=pickle.load(open(sys.argv[1],'rb')); OUT=sys.argv[2]; HI,LO=map(int,sys.argv[3].split(','))     # powers allowed: HI for M, M-1, 3M-1 ; LO for all other factors
EX=lambda f:HI if f in ([0,1],[-1,1],[-1,3]) else LO
if 'CAPS' in os.environ: import json; CA={tuple(f):m for f,m in json.load(open(os.environ['CAPS']))}; EX=lambda f:CA[tuple(f)]     # one power for each factor, from an earlier run
p=int(sys.argv[4]) if len(sys.argv)>4 else 4194301; T=sys.argv[5] if len(sys.argv)>5 else 'closed'; C=tuple(map(int,sys.argv[6].split(','))) if len(sys.argv)>6 else None; t0=time.time()
IX=[l.split() for l in open('../../../fourloop/basis/path884.ix')]; no={x[0]:i for i,x in enumerate(IX)}; row={}
if C: a,b=A[C]; A[C]=([(a[m] if m<len(a) else 0)+(b[m] if m<len(b) else 0) for m in range(max(len(a),len(b)))],b); print('entry',C,'changed by 1')
for (i,j),v in A.items(): row.setdefault(i,{})[j]=v
S={no[l.split()[0]] for l in open('../../../fourloop/basis/path884.closed')} if T=='closed' else set(range(884)) if T=='all' else set(map(int,T.split(','))); st=list(S)
while st:
    for j in row.get(st.pop(),{}):
        if j not in S: S.add(j); st.append(j)
# strongly connected blocks (Tarjan), callers first
sys.setrecursionlimit(5000); low={}; num={}; stk=[]; on=set(); BL=[]
def scc(v):
    num[v]=low[v]=len(num); stk.append(v); on.add(v)
    for w in row.get(v,{}):
        if w not in num: scc(w); low[v]=min(low[v],low[w])
        elif w in on: low[v]=min(low[v],num[w])
    if low[v]==num[v]:
        b=[]
        while True:
            w=stk.pop(); on.discard(w); b.append(w)
            if w==v: break
        BL.append(sorted(b))
for v in sorted(S): 
    if v not in num: scc(v)
BL.reverse()      # now every block comes after all blocks that use it
M0=3141592%p; pol=lambda c:nmod_poly([int(v)%p for v in c],p); X0=nmod_poly([M0,1],p); sh=lambda c:pol(c)(X0); ZF=[[int(c) for c in l.split()] for l in open('MATRIX884.zfactors.txt')]
D={tuple(b) for i in S for a,b in row.get(i,{}).values()}; used=[f for f in ZF if any(pol(b)%pol(f)==0 for b in D)]; W=nmod_poly([1],p)
for f in used: W*=sh(f)**EX(f)
G=W.degree()+12; N=G+101; tr=lambda f,m:nmod_poly([int(f[i]) for i in range(min(m,f.degree()+1))] or [0],p); assert N*p*p<2**53
def inv(b):
    g=nmod_poly([pow(int(b[0]),-1,p)],p); m=1
    while m<N: m*=2; g=tr(g*(nmod_poly([2],p)-tr(b*g,m)),m)
    return tr(g,N)
IV={b:inv(sh(b)) for b in D}
def ser(a,b): s=sh(a)*IV[tuple(b)]; return np.array([int(s[m]) for m in range(N)],dtype=np.float64)
ii=np.subtract.outer(np.arange(N),np.arange(N)).T; up=ii>=0; ii=np.where(up,ii,0)      # Toeplitz: (x*a)_m = sum_t x_t a_{m-t}
toe=lambda a:np.where(up,a[ii],0.); md=lambda x:x-np.floor(x/p)*p
wv=np.array([int(W[m]) if m<=W.degree() else 0 for m in range(N)],dtype=np.float64); TW=toe(wv); inve=[0]+[pow(k,-1,p) for k in range(1,N+1)]
print('functions',len(S),'blocks',len(BL),'largest',max(map(len,BL)),'z-factors',len(used),'degree of W',W.degree(),'orders',N,flush=True)
d=0; RHS={}; R={}; peak=0
for nb,B in enumerate(BL):
    b=len(B); X=np.zeros((d+b,b,N)); X[d:,:,0]=np.eye(b); H=[md(-RHS.pop(j)) if j in RHS else None for j in B]; H=np.stack([np.concatenate([h if h is not None else np.zeros((d,N)),np.zeros((b,N))]) for h in H],1)
    AB=[(x,y,ser(*row[i][j])) for x,i in enumerate(B) for y,j in enumerate(B) if j in row.get(i,{})]
    for k in range(N-1):
        s=H[:,:,k].copy()
        for x,y,a in AB: s[:,y]-=md(X[:,x,:k+1]@a[k::-1] if k else X[:,x,0:1]@a[0:1])
        X[:,:,k+1]=md(md(s)*inve[k+1])
    Y=md(X.reshape(-1,N)@TW).reshape(d+b,b,N); tail=Y[:,:,G+1:].reshape(d+b,-1); d+=b
    # rows of parameters whose tail vanishes: echelon form of the tails; dropped parameters are expressed by the others
    Q=tail.copy(); keep=np.ones(d,bool); tr_=[]
    for r in range(d):
        nz=np.flatnonzero(Q[r])
        if not len(nz): continue
        # parameter r is dropped: the other rows with an entry in this column get a multiple of it
        c=nz[0]; iv=pow(int(Q[r,c]),-1,p); m=md(-md(Q[:,c]*iv)); m[r]=0; m[~keep]=0; keep[r]=False; Q=md(Q+np.outer(m,Q[r])); tr_.append((r,m))
    if tr_:
        L=np.eye(d)
        for r,m in tr_: L=md(L+np.outer(m,L[r]))
        L=L[keep]; X=md(np.tensordot(L,X,1)); n0=d-b
        if n0: 
            for k_ in RHS: RHS[k_]=md(L[:,:n0]@RHS[k_])
            for k_ in R: R[k_]=md(L[:,:n0]@R[k_])
        else: RHS={}
        d=int(keep.sum())
    else:
        for k_ in RHS: RHS[k_]=np.concatenate([RHS[k_],np.zeros((b,N))])
        for k_ in R: R[k_]=np.concatenate([R[k_],np.zeros((b,G+1))])
    peak=max(peak,d); Y=md(X.reshape(-1,N)@TW).reshape(d,b,N)
    for x,i in enumerate(B): R[i]=Y[:,x,:G+1]
    if d:
        for x,i in enumerate(B):
            for j,v in row.get(i,{}).items():
                if j in B: continue
                z=md(X[:,x]@toe(ser(*v))); RHS[j]=md(RHS[j]+z) if j in RHS else z
    if nb%100==99: print('block',nb+1,'rows still possible',d,'%.0f s'%(time.time()-t0),flush=True)
print('rational rows',d,'; most on the way',peak,'%.0f s'%(time.time()-t0),flush=True)
SO=sorted(S,key=lambda i:(-int(IX[i][1]),-i)); SO=[j for j in SO if R[j].any()]; wd=G+1; sb=nmod_poly([-M0%p,1],p); FLT=[]
for a in range(d):
    l=[]
    for j in SO: q=nmod_poly([int(x) for x in R[j][a]],p)(sb); l+=[int(q[m]) for m in range(wd)]
    FLT.append(l)
Bm=nmod_mat(d,len(SO)*wd,[x for l in FLT for x in l],p).rref()[0]; FZ=[pol(f) for f in used]; sol=[]; form=[]
for a in range(d):
    v={}; g={}
    for n_,j in enumerate(SO):
        c=[int(Bm[a,n_*wd+m]) for m in range(wd)]
        if not any(c): continue
        q=nmod_poly(c,p); ex=[]
        for f,u_ in zip(FZ,used):
            e=EX(u_)
            while e and q%f==0: q//=f; e-=1
            ex.append(e)
        v[j]=[int(x) for x in q.coeffs()]; g[j]=(q.degree(),ex)
    sol.append(v); form.append(g)
pickle.dump(dict(functions=SO,p=p,M0=M0,E=(HI,LO),solutions=sol,form=form,used=used),open(OUT+'.pkl','wb')); print('single functions',sum(len(g)==1 for g in form),'%.0f s'%(time.time()-t0))
for g in form: t=next(iter(g)); print('leading',t,IX[t][0],'%s:%s lines %s'%(IX[t][2],IX[t][3],IX[t][1]),'functions',len(g),'degree up to',max(x[0] for x in g.values()),'powers up to',max(max(x[1]) for x in g.values()))
