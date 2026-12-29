"""smallv.py STEP [N]: the small change of columns V with a finite invertible limit, from the rows T, D over Z. Settings: PATHSET (sets/*.json), output folder PATH_OUT.
 rows      T', D' = numerators over one denominator for each row, times e^m
 lattice   candidates at one z: columns v with T v finite at e = 0, by rounds, until the limits are independent
 degrees   degrees in z of the candidates (values at points_degrees points)
 pick      cheapest basis: greedy, weight = coefficients * (degree + 1)
 values N  the chosen columns at `points` points modulo the prime number N, as polynomials in z
 lift      columns over Z from all primes that are there; the number of the columns that need more primes
 products  over Z: every order below the limit is zero; R = numerators of P0 and Q0; writes SMALL.pkl
 check     rank of P0 and MD P0 = Q0 at random z modulo four primes
Only `products` is exact; all steps before it are a search, so an error there cannot give a wrong SMALL.pkl. No size of a set is written here."""
import os,sys,json,pickle,random,collections,time,math
import numpy as np
C=json.load(open(os.environ['PATHSET']));O=C['small_v'];OUT=os.environ['PATH_OUT'].rstrip('/')+'/smallv/';os.makedirs(OUT,exist_ok=True)
load=lambda n:pickle.load(open(OUT+n,'rb'))
def save(x,n): pickle.dump(x,open(OUT+n+'.tmp','wb'));os.replace(OUT+n+'.tmp',OUT+n)
def primes(n,q=2**26-1):
    r=[]
    while len(r)<n:
        if all(q%d for d in range(3,int(q**.5)+1,2)): r.append(q)
        q-=2
    return r
D=pickle.load(open(C['last'],'rb'));fac=D['factors'];E0=D['e'];J=sorted(D['names']);jn={j:a for a,j in enumerate(J)};N=len(J);ROWS=[('T',i) for i in sorted(D['T'])]+[('D',i) for i in sorted(D['D'])]
assert len(D['T'])==N,'T is not square: a hidden relation is missing'
pole=[0]*N
for r in D['T'].values():
    for j,(n,c,F) in r.items(): pole[jn[j]]=max(pole[jn[j]],F.get(E0,0)-min(a for a,b in n))
P=primes(1)[0]
# ---- one point z
def start(z0,K):
    ze=[pow(z0,k,P) for k in range(200)]
    def ser(p,sh=0):
        s=[0]*K
        for (a,b),c in p.items():
            if 0<=a+sh<K: s[a+sh]=(s[a+sh]+c*ze[b])%P
        return s
    def smul(a,b):
        r=[0]*K
        for i,x in enumerate(a):
            if x:
                for j in range(K-i): r[i+j]+=x*b[j]
        return [x%P for x in r]
    def sinv(a):
        i0=pow(a[0],-1,P);r=[i0]
        for n in range(1,K): r.append(-i0*sum(a[k]*r[n-k] for k in range(1,n+1))%P)
        return r
    iv={}
    def ivp(f,x):
        if (f,x) not in iv: iv[f,x]=sinv(ser(fac[f])) if x==1 else smul(ivp(f,x-1),ivp(f,1))
        return iv[f,x]
    A=np.zeros((N,N,K),dtype=np.int64)
    for i,r in D['T'].items():
        for j,(n,c,F) in r.items():
            s=ser(n,pole[jn[j]]-F.get(E0,0))
            for f,x in F.items():
                if f!=E0: s=smul(s,ivp(f,x))
            A[i,jn[j]]=np.array(s,dtype=np.int64)*pow(c,-1,P)%P
    return A
def rref(M,plan=None):
    piv=[];r=0
    for c in range(N) if plan is None else plan:
        nz=np.nonzero(M[r:,c])[0]
        if not len(nz):
            if plan is not None: raise ZeroDivisionError
            continue
        q=r+nz[0]
        if q!=r: M[[r,q]]=M[[q,r]]
        M[r]=M[r]*pow(int(M[r,c]),-1,P)%P;s=np.nonzero(M[:,c])[0];s=s[s!=r];M[s]=(M[s]-M[s,c][:,None]*M[r][None,:]%P)%P;piv.append(c);r+=1
        if r==N: break
    return piv
def run(z0,rounds,plans=None):
    """all candidates at z0; rounds None: until the rank is N (then the number of rounds is len(plans)-1)"""
    K=(rounds if rounds is not None else 24)+1;A=start(z0,K);Vc=[{(j,pole[j]):1} for j in range(N)];pl=[];cand={(-1,j):(Vc[j],A[:,j,0].copy()) for j in range(N)};rnd=0
    while rounds is None or rnd<rounds:
        R=A[:,:,0]
        if plans is None:
            order=sorted(range(N),key=lambda j:(len(Vc[j]),np.count_nonzero(R[:,j])));M=R[:,order].copy();piv=rref(M);pl.append((order,piv));print('round',rnd,'rank',len(piv),flush=True)
            if len(piv)==N: pl.pop();break
            assert rnd<K-1,'more than 24 rounds'
        else: order,piv=plans[rnd];M=R[:,order].copy();rref(M,piv)
        sp=set(piv);free=[c for c in range(N) if c not in sp];op=[order[p] for p in piv];of=[order[f] for f in free];Cf=(-M[:len(piv),:][:,free])%P;B=A[:,of].copy()
        for k in range(1,K): B[:,:,k]=(A[:,of,k]+A[:,op,k]@Cf)%P
        B[:,:,:-1]=B[:,:,1:].copy();B[:,:,-1]=0;nv={}
        for t,f in enumerate(of):
            v=collections.defaultdict(int)
            for key,y in Vc[f].items(): v[key]+=y
            for s in np.nonzero(Cf[:,t])[0]:
                x=int(Cf[s,t])
                for key,y in Vc[op[s]].items(): v[key]+=x*y
            nv[f]={(j,e-1):y%P for (j,e),y in v.items() if y%P}
        for t,f in enumerate(of): Vc[f]=nv[f];cand[rnd,f]=(nv[f],B[:,t,0].copy())
        A[:,of]=B;rnd+=1
    return cand,pl
def points(zs,keys,c,pl,log=''):
    """values of the candidates `keys` at the points, in several processes"""
    n=O['processes'];sup={k:sorted(c[k][0]) for k in keys};pid=[]
    for w in range(n):
        q=os.fork()
        if q==0:
            o=[]
            for z in zs[w::n]:
                try: d,_=run(z,len(pl),pl);o.append((z,np.concatenate([np.array([d[k][0].get(x,0) for x in sup[k]],dtype=np.int64) for k in keys])))
                except ZeroDivisionError: pass
            save(o,'part%s_%d.pkl'%(log,w));os._exit(0)
        pid.append(q)
    for q in pid: assert os.waitpid(q,0)[1]==0,'a process failed'
    o=[x for w in range(n) for x in load('part%s_%d.pkl'%(log,w))]
    for w in range(n): os.remove(OUT+'part%s_%d.pkl'%(log,w))
    return [z for z,_ in o],np.array([x for _,x in o])
# ---- rational functions modulo P
def tr(a):
    n=np.nonzero(a)[0];return a[:n[-1]+1] if len(n) else a[:0]
def pm(a,b):
    r=np.zeros(len(a)+len(b)-1,dtype=np.int64)
    for i,x in enumerate(a): r[i:i+len(b)]=(r[i:i+len(b)]+int(x)*b)%P
    return r
def ratfun(xs,ys):
    """numerator and denominator (monic) of least total degree"""
    m=np.array([1],dtype=np.int64);ip=np.zeros(1,dtype=np.int64)
    for x,y in zip(xs,ys):
        ev=me=0
        for c in ip[::-1]: ev=(ev*x+int(c))%P
        for c in m[::-1]: me=(me*x+int(c))%P
        q=m*((y-ev)*pow(me,-1,P)%P)%P;w=np.zeros(max(len(q),len(ip)),dtype=np.int64);w[:len(ip)]=ip;w[:len(q)]+=q;ip=w%P;m=pm(np.array([(-x)%P,1]),m)
    r0,r1=m,tr(ip);t0,t1=np.zeros(0,dtype=np.int64),np.array([1],dtype=np.int64);best=None
    if not len(r1): return r1,t1
    while len(r1):
        s=len(r1)+len(t1)
        if best is None or s<best[0]: best=(s,r1,t1)
        a=r0.copy();iv=pow(int(r1[-1]),-1,P);q=np.zeros(len(r0)-len(r1)+1,dtype=np.int64)
        for k in range(len(q)-1,-1,-1):
            c=int(a[k+len(r1)-1])*iv%P;q[k]=c
            if c: a[k:k+len(r1)]=(a[k:k+len(r1)]-c*r1)%P
        nt=pm(q,t1);n=np.zeros(max(len(nt),len(t0)),dtype=np.int64);n[:len(t0)]=t0;n[:len(nt)]-=nt;r0,r1,t0,t1=r1,tr(a),t1,tr(n%P)
    s,n,d=best;iv=pow(int(d[-1]),-1,P);return n*iv%P,d*iv%P
# ---- steps
def rows():
    def mul(p,q,pr):
        r=collections.defaultdict(int)
        for (a,b),c in p.items():
            for (x,y),d in q.items():
                if a+x<pr: r[a+x,b+y]+=c*d
        return {k:c for k,c in r.items() if c}
    pw={}
    def power(f,k):
        if (f,k) not in pw: pw[f,k]={(0,0):1} if k==0 else mul(power(f,k-1),fac[f],10**9)
        return pw[f,k]
    out={};smax=max(pole)
    for nm,i in ROWS:
        r=D[nm][i]
        if not r: continue
        K,L=D['u'+nm][i];m=D['m'+nm][i];pr=m+smax+1;ent={}
        for j,(n,c,F) in r.items():
            t={(a+m-F.get(E0,0),b):v*(K//c) for (a,b),v in n.items() if a+m-F.get(E0,0)<pr}
            for f,x in L.items():
                if f!=E0 and x-F.get(f,0): t=mul(t,power(f,x-F.get(f,0)),pr)
            ent[j]=t
        out[nm,i]=(m,ent)
    save(out,'rows.pkl');print('rows',len(out),'entries',sum(len(e) for m,e in out.values()),'terms',sum(len(t) for m,e in out.values() for t in e.values()),'largest pole of a column of T',smax)
def lattice(): random.seed(1);c,pl=run(random.randrange(P),None);save((c,pl),'ref.pkl');print('rounds',len(pl),'candidates',len(c),'coefficients',sum(len(v) for v,_ in c.values()))
def degrees():
    """degree of the primitive polynomial vector of each candidate: one random combination of ALL coefficients, over the first one (single ratios give a degree that is too small)"""
    c,pl=load('ref.pkl');keys=sorted(c);rng=random.Random(2);zs,X=points(rng.sample(range(2,P),O['points_degrees']),keys,c,pl);o=0;deg={};full=0
    for k in keys:
        n=len(c[k][0]);Y=X[:,o:o+n];o+=n;d=0
        if n>1:
            w=np.array([rng.randrange(1,P) for _ in range(n)],dtype=np.int64);y=(Y*w%P).sum(axis=1)%P;u,v=ratfun(zs,[int(a)*pow(int(x),-1,P)%P for a,x in zip(y,Y[:,0])]);d=max(len(u),len(v))-1
            if len(u)+len(v)>len(zs)-4: full+=1;d=10**6
        deg[k]=(n,d)
    save(deg,'deg.pkl');print('largest degree',max(d for n,d in deg.values() if d<10**6),'; candidates with too few points',full)
def pick():
    c,pl=load('ref.pkl');deg=load('deg.pkl');R=[];piv=[];sel=[]
    for k in sorted(c,key=lambda k:deg[k][0]*(deg[k][1]+1)):
        v=c[k][1]%P
        for p,x in zip(piv,R):
            if v[p]: v=(v-v[p]*x)%P
        nz=np.nonzero(v)[0]
        if len(nz): R.append(v*pow(int(v[nz[0]]),-1,P)%P);piv.append(nz[0]);sel.append(k)
        if len(sel)==N: break
    assert len(sel)==N;save(sel,'keys.pkl');print('coefficients',sum(deg[k][0] for k in sel),'places',sum(deg[k][0]*(deg[k][1]+1) for k in sel))
def values(ip):
    global P
    P=primes(ip+1)[-1];c,pl=load('ref.pkl');keys=load('keys.pkl');rng=random.Random(100+ip);zs,X=points(rng.sample(range(2,P),O['points']),keys,c,pl,str(ip));o=0;out={}
    for k in keys:
        n=len(c[k][0]);Y=X[:,o:o+n];o+=n;Y=Y*np.array([pow(int(x),-1,P) for x in Y[:,0]],dtype=np.int64)[:,None]%P;comb=np.zeros(len(zs),dtype=np.int64)
        for q in range(n): comb=(comb+Y[:,q]*rng.randrange(P))%P
        num,den=ratfun(zs,[int(x) for x in comb])
        if len(num)+len(den)>len(zs)-4: print('too few points for',k);out[k]=None;continue
        dd=max(len(num),len(den));m=dd+3;x=np.array(zs[:m],dtype=np.int64);A=np.ones((m,m),dtype=np.int64);dv=np.zeros(m,dtype=np.int64)
        for a in range(1,m): A[:,a]=A[:,a-1]*x%P
        for y in den[::-1]: dv=(dv*x+int(y))%P
        B=np.concatenate([A,Y[:m]*dv[:,None]%P],axis=1)
        for a in range(m):
            q=a+np.nonzero(B[a:,a])[0][0]
            if q!=a: B[[a,q]]=B[[q,a]]
            B[a]=B[a]*pow(int(B[a,a]),-1,P)%P;s=np.nonzero(B[:,a])[0];s=s[s!=a];B[s]=(B[s]-B[s,a][:,None]*B[a][None,:]%P)%P
        assert not B[dd:,m:].any(),(k,'degree');out[k]=B[:dd,m:].copy()
    save((P,out),'values%d.pkl'%ip);print('prime',P,'columns',sum(v is not None for v in out.values()))
def lift():
    c,pl=load('ref.pkl');keys=load('keys.pkl');L=[load('values%d.pkl'%i) for i in range(O['primes']) if os.path.exists(OUT+'values%d.pkl'%i)];M=math.prod(p for p,_ in L);e=[M//p*pow(M//p,-1,p) for p,_ in L];res={};bad=[]
    def rr(a):
        B=math.isqrt(M//2);r0,r1,s0,s1=M,a%M,0,1
        while r1>B: q=r0//r1;r0,r1,s0,s1=r1,r0-q*r1,s1,s0-q*s1
        return (r1,s1) if s1>0 else (-r1,-s1)
    for k in keys:
        S=[o[k] for _,o in L]
        if any(s is None for s in S) or len({s.shape for s in S})>1: bad.append(k);continue
        v={};ok=True
        for q,key in enumerate(sorted(c[k][0])):
            for z in range(len(S[0])):
                a=sum(int(s[z,q])*x for s,x in zip(S,e))%M
                if a:
                    r=rr(a);ok=ok and r[1]>0 and 2*max(abs(r[0]),r[1]).bit_length()<=M.bit_length()-20;v.setdefault(key,{})[z]=r
            if not ok: break
        if not ok: bad.append(k);continue
        d=math.lcm(*[r[1] for p in v.values() for r in p.values()]);v={key:{z:a*(d//b) for z,(a,b) in p.items()} for key,p in v.items()};g=math.gcd(*[x for p in v.values() for x in p.values()]);res[k]={key:{z:x//g for z,x in p.items()} for key,p in v.items()}
    save((res,bad),'cols.pkl');print('primes',len(L),'lifted',len(res),'need more primes',len(bad),'terms',sum(len(p) for v in res.values() for p in v.values()))
def products():
    R0=load('rows.pkl');res,bad=load('cols.pkl');c,_=load('ref.pkl');V={};org={}
    for k,v in res.items():
        s=max(0,-min(e for j,e in v));w={}
        for (j,e),p in v.items():
            for z,x in p.items(): w.setdefault(J[j],{})[e+s,z]=x
        n=len(V);V[n]=dict(K=1,s=s,L={},v=w);org[n]=('new',k)
    im=[c[k][1]%primes(1)[0] for k in res]
    if bad:       # fill up with columns of the old V, if there is one: their limits are unit vectors
        assert O.get('heavy_from_old_V') and 'V' in D,('more primes needed for',len(bad));q=primes(1)[0];wt=lambda v:sum(map(len,v['v'].values()));pool=sorted([(wt(V[n]),'new',n) for n in V]+[(wt(v),'old',k) for k,v in D['V'].items()]);B=[];piv=[];sel=[]
        for w,t,k in pool:
            v=im[k].copy() if t=='new' else np.eye(1,N,k,dtype=np.int64)[0]
            for p,x in zip(piv,B):
                if v[p]: v=(v-v[p]*x)%q
            nz=np.nonzero(v)[0]
            if len(nz): B.append(v*pow(int(v[nz[0]]),-1,q)%q);piv.append(nz[0]);sel.append((t,k))
            if len(sel)==N: break
        sel.sort(key=lambda x:x[0]);W={};o2={}
        for n,(t,k) in enumerate(sel): W[n]=V[k] if t=='new' else dict(K=1,s=D['V'][k]['s'],L={},v=D['V'][k]['v']);o2[n]=org[k] if t=='new' else ('old',k)
        V,org=W,o2
    assert len(V)==N;W=8+max(sum(sum(map(abs,t.values())) for t in e.values()).bit_length() for m,e in R0.values())+max(abs(x).bit_length() for v in V.values() for p in v['v'].values() for x in p.values());h=1<<(W-1);M=(1<<W)-1
    def pk(p):
        r=collections.defaultdict(int)
        for (e,z),x in p.items(): r[e]+=x<<(W*z)
        return r
    def un(x):
        o={};z=0
        while x:
            d=((x+h)&M)-h
            if d: o[z]=d
            x=(x-d)>>W;z+=1
        return o
    by=collections.defaultdict(list)
    for k,v in V.items():
        for j,p in v['v'].items(): by[j]+=[(k,e,x) for e,x in pk(p).items()]
    R={};U={}
    for r in ROWS:
        R[r]={}
        if r not in R0: U[r]=(1,{});continue
        m,ent=R0[r];acc=collections.defaultdict(int);K,L=D['u'+r[0]][r[1]];U[r]=(K,{f:x for f,x in L.items() if f!=E0})
        for j,t in ent.items():
            tp=pk(t)
            for k,e,x in by[j]:
                for a,y in tp.items():
                    if a+e<=m+V[k]['s']: acc[k,a+e]+=x*y
        for (k,o),x in acc.items():
            if x: assert o==m+V[k]['s'],('an order below the limit is not zero',r,k,o);R[r][k]=un(x)
    save(dict(V=V,R=R,U=U,m={r:m for r,(m,_) in R0.items()},origin=org,complete=True),'SMALL.pkl')
    f=lambda q:'entries %d terms %d bits %d degree %d'%(len(q),sum(map(len,q)),max(abs(x).bit_length() for p in q for x in p.values()),max(z if type(z)==int else z[1] for p in q for z in p));print('V',f([p for v in V.values() for p in v['v'].values()]));print('P0',f([p for r in R if r[0]=='T' for p in R[r].values()]));print('Q0',f([p for r in R if r[0]=='D' for p in R[r].values()]),'; columns of the old V',sum(x[0]=='old' for x in org.values()))
def check():
    global P
    S=load('SMALL.pkl')
    for q in primes(5)[1:]:
        P=q;z=random.randrange(2,q);pw=[pow(z,k,q) for k in range(1000)];ev=lambda p:sum(c%q*pw[k] for k,c in p.items())%q;f0={f:sum(c*pw[b] for (e,b),c in p.items() if e==0)%q for f,p in fac.items()}
        def u(t):
            K,L=S['U'].get(t,(1,{}));r=K%q
            for f,x in L.items(): r=r*pow(f0[f],x,q)%q
            return pow(r,-1,q)
        nd=len(D['D']);A=np.zeros((N,N),dtype=np.int64);Q=np.zeros((nd,N),dtype=np.int64);M=np.zeros((nd,N),dtype=np.int64)
        for (t,i),o in S['R'].items():
            w=u((t,i))
            for k,p in o.items(): (A if t=='T' else Q)[i,k]=ev(p)*w%q
        for i,r in D['MD'].items():
            for j,(a,b) in r.items(): M[i,j]=ev(a)*pow(ev(b),-1,q)%q
        MP=np.zeros((nd,N),dtype=np.int64)
        for a in range(0,N,400): MP=(MP+M[:,a:a+400]@A[a:a+400])%q
        w=int(np.count_nonzero((MP-Q)%q));rk=len(rref(A.copy()));print('prime',q,'rank of P0',rk,'of',N,'; M0 P0 = Q0 wrong',w,'of',nd*N);assert w==0 and rk==N
if __name__=='__main__': t=time.time();globals()[sys.argv[1]](*map(int,sys.argv[2:]));print(sys.argv[1],'%.0f s'%(time.time()-t))
