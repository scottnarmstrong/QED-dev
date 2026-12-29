"""rec2.py DIR NPROC p1 p2 .. / pc : the matrix over Q from DIR/p.M.out when only the first prime has enough M for unknown denominators.
1. p1: every entry as a rational function of M (smallest gap printed). 2. Its denominators are factored over Z into polynomials with small whole numbers; every denominator must be such a product. 3. Other primes: values times the known denominator = polynomial (gap printed), all primes together -> numerator over Q. 4. Primes after / : only a test at their points; the values of p1 that were not needed are a test too.
-> DIR/M.pkl {(row, column): ([numerator M^0..], [denominator])}, whole numbers without common factor, DIR/zfactors.txt"""
import sys,os,glob,pickle,math,collections,multiprocessing as mp; from flint import nmod_poly,fmpz_poly
D=sys.argv[1]; NP=int(sys.argv[2]); a=sys.argv[3:]; i=a.index('/') if '/' in a else len(a); PR=[int(x) for x in a[:i]]; CH=[int(x) for x in a[i+1:]]; P1=PR[0]
import array
def read(p):
    X=[]; T={}; fs=sorted((int(os.path.basename(f).split('.')[1]),f) for f in glob.glob('%s/%d.*.out'%(D,p)))
    for n,(M,f) in enumerate(fs):
        X.append(M)
        for l in open(f):
            r,c,v=l.split(); k=int(r)<<12|int(c); y=T.get(k)
            if y is None: y=T[k]=array.array('q',bytes(8*len(fs)))
            y[n]=int(v)
    return X,T
DAT={p:read(p) for p in PR+CH}; KEY=sorted(set().union(*[DAT[p][1] for p in PR+CH]))
def prep(X,p):
    x=nmod_poly([0,1],p); m=nmod_poly([1],p); W=[]
    for t in X: m*=x-t
    for t in X: q=m//(x-t); W.append(q*pow(int(q(t)),-1,p))
    return m,W
PP={p:prep(DAT[p][0],p) for p in PR}; MOD=math.prod(PR); CR=[MOD//p*pow(MOD//p,-1,p)%MOD for p in PR]
def val(p,k): return DAT[p][1].get(k) or [0]*len(DAT[p][0])
def itp(y,p):
    g=nmod_poly([0],p)
    for v,w in zip(y,PP[p][1]):
        if v: g+=w*int(v)
    return g
def rf(k):
    y=val(P1,k); g=itp(y,P1)
    if g==0: return k,None
    r0,r1,t0,t1=PP[P1][0],g,nmod_poly([0],P1),nmod_poly([1],P1); b=(-1,)
    while r1!=0:
        d=r0.degree()-r1.degree()
        if d>b[0]: b=(d,r1,t1)
        if b[0]>len(y)//2: break
        q=r0//r1; r0,r1,t0,t1=r1,r0-q*r1,t1,t0-q*t1
    g,n,d=b; iv=pow(int(d[d.degree()]),-1,P1); return k,(g,n.degree(),tuple(int(c*iv) for c in d.coeffs()))
def rat(x,m,B):
    r0,r1,s0,s1=m,x%m,0,1
    while r1>B: q=r0//r1; r0,r1,s0,s1=r1,r0-q*r1,s1,s0-q*s1
    return (r1,s1) if s1>0 else (-r1,-s1)
def small(q):
    "monic polynomial modulo P1 -> factors over Z if its numbers are small"
    r=[rat(int(c),P1,2**24) for c in q.coeffs()]; L=math.lcm(*[y for _,y in r])
    if max(max(abs(x),y) for x,y in r)>2**21 or L>2**21: return []
    return [f for f,_ in fmpz_poly([x*(L//y) for x,y in r]).factor()[1]]
def factors(dens):
    FZ=[]; FP=[]; ex={}; left=sorted(dens,key=len)
    def new(f):
        f=f if int(f[f.degree()])>0 else -f
        if f not in FZ and f.degree()>0: FZ.append(f); FP.append(nmod_poly([int(c)%P1 for c in f.coeffs()],P1)); print('z-factor',len(FZ)-1,[int(c) for c in f.coeffs()],flush=True)
    def strip(q):
        e={}
        for n,f in enumerate(FP):
            while q.degree()>=f.degree() and q%f==0: q//=f; e[n]=e.get(n,0)+1
        return q*pow(int(q[q.degree()]),-1,P1),e
    while left:
        n0=len(FZ); nx=[]
        for t in left:
            q,e=strip(nmod_poly(list(t),P1))
            if q.degree()>0:
                for f in small(q): new(f)
                q,e=strip(nmod_poly(list(t),P1))
            if q.degree()>0:
                fa=[f for f,_ in q.factor()[1]]
                for f in fa:
                    for g in small(f): new(g)
                for i in range(len(fa)):
                    for j in range(i):
                        for g in small(fa[i]*fa[j]): new(g)
                q,e=strip(nmod_poly(list(t),P1))
            if q.degree()>0: nx.append(t)
            else: ex[t]=e
        if nx and len(FZ)==n0: print('denominators NOT factored',len(nx),'shortest',len(nx[0])); break
        left=nx
    return FZ,ex
def one(k):
    d=DEN[k]; dz=fmpz_poly([1])
    for n,e in d.items(): dz*=FZ[n]**e
    dz=[int(c) for c in dz.coeffs()]; NU=[]; gap=999
    for p in PR:
        X=DAT[p][0]; f=nmod_poly([c%p for c in dz],p); g=itp([int(v)*int(f(M))%p for v,M in zip(val(p,k),X)],p); gap=min(gap,len(X)-1-g.degree()); NU.append(g)
    n=max(g.degree() for g in NU)+1; den=1; o=[]; B=1<<(MOD.bit_length()*3//4)
    for i in range(n):
        x=sum(int(g[i])*c for g,c in zip(NU,CR))*den%MOD; u,v=rat(x,MOD,B)
        if v>1: o=[y*v for y in o]; den*=v
        o.append(u)
    g=math.gcd(den,*o); o=[x//g for x in o]; dz=[x*(den//g) for x in dz]; bad=0
    for p in CH:
        for M,w in zip(DAT[p][0],val(p,k)): bad+=(sum(c*pow(M,i,p) for i,c in enumerate(o))-int(w)*sum(c*pow(M,i,p) for i,c in enumerate(dz)))%p!=0
    big=max(abs(x).bit_length() for x in o); return k,o,dz,gap,big+den.bit_length(),bad
if __name__=='__main__':
    mp.set_start_method('fork'); q=lambda x:[sorted(x)[int(len(x)*t)] for t in (.5,.9,.99)]+[max(x)]
    with mp.Pool(NP) as Q: R=dict(Q.map(rf,KEY,chunksize=300))
    Z0=[k for k in KEY if R[k] is None]; G=[R[k][0] for k in KEY if R[k]]; print('points',{p:len(DAT[p][0]) for p in PR+CH},'entries',len(KEY),'zero in the first prime',len(Z0),'smallest gap',min(G),'entries with gap below 5:',sum(g<5 for g in G),'degree numerator',q([R[k][1] for k in KEY if R[k]]),'denominator',q([len(R[k][2])-1 for k in KEY if R[k]]),flush=True)
    if min(G)<int(os.environ.get("GAP","5")) or Z0: sys.exit('more z-values needed for the first prime')
    FZ,ex=factors({R[k][2] for k in KEY}); left=[k for k in KEY if R[k][2] not in ex]
    if left: sys.exit('denominators not factored: %d entries'%len(left))
    DEN={k:ex[R[k][2]] for k in KEY}; open(D+'/zfactors.txt','w').write('\n'.join(' '.join(str(int(c)) for c in f.coeffs()) for f in FZ)+'\n')
    with mp.Pool(NP) as Q: O=Q.map(one,KEY,chunksize=300)
    print('smallest gap of the numerators',min(x[3] for x in O),'; bits of numerator and denominator together',q([x[4] for x in O]),'of',MOD.bit_length(),'; wrong at the points kept back',sum(x[5]>0 for x in O),'of',len(O),'at',sum(len(DAT[p][0]) for p in CH),'points')
    pickle.dump({(x[0]>>12,x[0]&4095):(x[1],x[2]) for x in O},open(D+'/M.pkl','wb')); sys.exit(any(x[5] for x in O))
