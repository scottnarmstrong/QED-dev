"""Subtracted merged integrand: orders over F_p[[s]] at rays, for forests of UV/IR leading-term subtractions."""
import subprocess,random,sys,time
from drv import *
import os
K=4; MM=int(os.environ.get("MMX","48")); XX=int(os.environ.get("XXX","12")); MULTI=False; ADAPT=True
inv=lambda a:pow(a%P,P-2,P)
def smul(a,b): 
    r=[0]*K
    for i,x in enumerate(a):
        if x:
            for j in range(K-i): r[i+j]=(r[i+j]+x*b[j])%P
    return r
def sinv(a):
    i0=inv(a[0]);r=[i0]
    for k in range(1,K): r.append(-i0*sum(a[j]*r[k-j] for j in range(1,k+1))%P)
    return r
def sexp(a):
    r=[1]
    for k in range(1,K): r.append(sum(j*a[j]*r[k-j] for j in range(1,k+1))*inv(k)%P)
    return r
def spow(a,k):
    r=[1]+[0]*(K-1); b=a if k>=0 else sinv(a)
    for _ in range(abs(k)): r=smul(r,b)
    return r
class Fam:
    def __init__(s,x,d=4,extra=None):
        s.F=setD() if x=='D' else setE(x); s.d=d; s.x=x
        s.V,s.m2=geom(s.F); s.pr=prep(s.F,d)
        s.nu=s.pr[2]; s.L=[i for i in range(9) if s.nu[i]>0]; s.memo={}; s.cache={}
        s.p=subprocess.Popen(['./eng4','1'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        V,m2,nu,T=s.pr
        q=' '.join(str(z) for r in V for z in r)+'\n'+' '.join(map(str,m2))+'\n'+' '.join(map(str,nu))+'\n%d %d\n'%(d%P,len(T))
        q+='\n'.join(' '.join(map(str,a))+' '+str(c) for a,c in T)+'\n'; s.p.stdin.write(q)
    def eng(s,W,seed,cut=2,mu=(1,)*9):
        key=(tuple(W),seed,cut,tuple(mu),MM)
        if key not in s.cache:
            s.p.stdin.write('%d %d %d %d '%(cut,seed,MM,XX)+' '.join(map(str,W))+' '+' '.join(map(str,mu))+'\n'); s.p.stdin.flush()
            a=list(map(int,s.p.stdout.readline().split())); b=s.p.stdout.readline().split()
            c=list(map(int,b[1:1+K])); dd=list(map(int,b[2+K:2+2*K])); al=list(map(int,b[3+2*K:]))
            s.cache[key]=(a,c,dd,al)
        return s.cache[key]
    def uf(s,block):
        block=tuple(sorted(block))
        if block not in s.memo:
            U,Fp=UF(s.V,s.m2,block,[l for l in block if l<3]); s.memo[block]=(U,Fp)
        return s.memo[block]
def pser(Pol,lines,w,al):
    """(order, K coefficients) of polynomial at alpha_i=al_i s^w_i"""
    o=order(Pol,[w[i] for i in lines]); c=[0]*K
    for m,co in Pol.items():
        e=sum(a*w[i] for a,i in zip(m,lines))-o
        if e<K:
            t=co
            for a,i in zip(m,lines): t=t*pow(al[i],a,P)%P
            c[e]=(c[e]+t)%P
    return o,c
class El:   # subtraction direction
    def __init__(s,kind,big,u): s.kind,s.set,s.u=kind,frozenset(big),u
def UVel(f,lines): return El('UV',lines,[int(i in lines) for i in range(9)])
def IRel(f,soft,eik): return El('IR',tuple(soft)+tuple(eik),[-2 if i in soft else -1 if i in eik else 0 for i in range(9)])
def blocks(f,els):
    bl=[frozenset(f.L)]
    for e in els: bl=[c for b in bl for c in (b&e.set,b-e.set) if c]
    return bl
def phi(f,els,w,al):
    tot=None
    for b in blocks(f,els):
        U,Fp=f.uf(b); ln=sorted(b); ou,cu=pser(U,ln,w,al); 
        of,cf=pser(Fp,ln,w,al); o=of-ou; c=smul(cf,sinv(cu))
        yield o,c
def damp(f,els,w,al,k):
    o=0;c=[1]+[0]*(K-1)
    for b in blocks(f,els):
        ir=[e for e in els if e.kind=='IR' and b<=e.set]
        if ir:
            U,_=f.uf(b); ln=sorted(b); u=ir[0].u; m=order(U,[u[i] for i in ln])
            lead={x:y for x,y in U.items() if sum(a*u[i] for a,i in zip(x,ln))==m}
            o1,c1=pser(lead,ln,w,al); o2,c2=pser(U,ln,w,al)
            o+=k*(o1-o2); c=smul(c,spow(smul(c1,sinv(c2)),k))
    return o,c
def ordphi(f,els,w):
    r=[]
    for b in blocks(f,els):
        U,Fp=f.uf(b); ln=sorted(b); x=[w[i] for i in ln]; r.append(order(Fp,x)-order(U,x))
    return min(r)
def raw(f,els,w,seed,cut,mu):
    """leading T_els coefficient without exponential and damping: order and series of alpha^nu U^{-2} E[N]"""
    global MM,XX
    if ADAPT:
        MM0=(MM,XX); wl=[w[i] for i in f.L]; sp=max(1,max(wl)-min(wl)); MM,XX=(64*sp,16*sp) if ADAPT==2 else (24*sp+40+4*max(0,cut-4),6*sp+10+max(0,cut-4))
    W=list(w)
    for i,e in enumerate(reversed(els)):
        for j in range(9): W[j]+=e.u[j]*(MM**(i+1) if MULTI else MM)   # one level: interior of the cone of the forest
    a,c,dd,al=f.eng(W,seed,cut,mu)
    if ADAPT: MM,XX=MM0
    if a[3]==99: return None,al,None
    assert abs(a[3])<8+max(0,cut)+4*(max(w)-min(w)),(a[3],W)
    return (a[3],smul(c,spow(dd,-2))),al,dd[0]
def acc(tot,o,ser):
    for i,z in enumerate(ser): tot[o+i]=(tot.get(o+i,0)+z)%P
def term(f,els,w,seed,k=4,cut=2):
    """dict order->coefficient (valid up to the lowest order + K-1), key (const Phi, lead U)"""
    os_=[e for e in els if getattr(e,'os',None)]
    one=(1,)*9; al=f.eng([0]*9,seed)[3]; tot={}; hi=99
    lead=1
    for b in blocks(f,els):
        o,c=pser(f.uf(b)[0],sorted(b),w,al); lead=lead*c[0]%P
    for r in range(len(os_)+1):
        for sub in itertools.combinations(os_,r):
            # each e in sub: rho_e * M*, M* from two auxiliary points
            pre_o=0; pre=[1]+[0]*(K-1); w2=list(w)
            for e in sub:
                g_,q_=e.os; w2[g_]=w2[q_]=0
                p1,p2={(1,0):al[g_],(0,1):al[q_]},{(0,1):al[q_]}
                oU,cU=pser({(1,0):1,(0,1):1},(g_,q_),w,al); oq,cq=pser({(0,1):1},(g_,q_),w,al)
                ox=oq-oU; x=smul(cq,sinv(cU)); X=[0]*K
                for i in range(K-min(ox,K)): X[i+ox]=x[i]
                onepx=[(1+X[0])%P]+X[1:]; twomx=[(2-X[0])%P]+[-z%P for z in X[1:]]
                # rho = (1+x) x (2-x) U^-2 , times alpha^nu measure w_g+2w_q, relative alpha coefficients handled in aux
                pre_o+=w[g_]+2*w[q_]+ox-2*oU; pre=smul(pre,smul(smul(onepx,smul(x,twomx)),spow(cU,-2)))
            for ch in itertools.product((0,1),repeat=len(sub)):
                mu=[1]*9; fac=1
                for e,c_ in zip(sub,ch):
                    g_,q_=e.os; xs=[]
                    for m in (2,3): xs.append(m*al[q_]*inv(al[g_]+m*al[q_])%P)
                    U3=[pow(al[g_]+m*al[q_],3,P) for m in (2,3)]
                    A=[(1+3*z)%P for z in xs]; B=[(3*z-2)%P for z in xs]
                    dt=(A[0]*B[1]-A[1]*B[0])%P
                    fac=fac*(B[1]*U3[0] if c_==0 else -B[0]*U3[1])*inv(dt)%P
                    mu[q_]=(2,3)[c_]
                rr,_,_=raw(f,els,w2,seed,cut+max(0,-pre_o),mu)
                if rr is None: continue
                acc(tot,rr[0]+pre_o,[z*fac%P for z in smul(rr[1],pre)]); hi=min(hi,rr[0]+pre_o+K-1)
    if not tot: return None
    o0=min(tot); ser=[tot.get(o0+i,0) if o0+i<=hi else 0 for i in range(K)]; ph0=0
    for o,q in phi(f,els,w,al):
        assert o>=0
        q=[0]*min(o,K)+q[:max(0,K-o)]; ph0=(ph0+q[0])%P; ser=smul(ser,sexp([0]+[-z%P for z in q[1:]]))
    o,q=damp(f,els,w,al,k); ser=smul(ser,q)
    return o0+o,ser,ph0,lead
def value(f,forests,w,seed=1,cut=1):
    """order of sum over forests (sign (-1)^|F|) at w; min over exponential classes"""
    grp={}; lead={}
    for els in forests:
        if ordphi(f,els,w)<0: continue
        t=term(f,els,w,seed)
        if t is None: continue
        v,ser,key,ul=t; key=(key,ul); g=grp.setdefault(key,{})
        for i,z in enumerate(ser):
            if z: g[v+i]=(g.get(v+i,0)+(-1)**len(els)*z)%P
        lead.setdefault(key,set()).add(ul)
    best=99;raw=99
    for key,g in grp.items():
        nz=[o for o in g if g[o]]
        if g: raw=min(raw,min(g))
        if nz and min(nz)<best: best=min(nz)
    return best,raw,grp,lead
def testvecs(f,forests,projs):
    out=set()
    n=len(f.L)
    for w in projs:
        w9=full(f.L,w); os={ordphi(f,e,w9) for e in forests}
        for o in os: out.add(tuple(x-o if i in f.L else 0 for i,x in enumerate(w9)))
    out.add(tuple(full(f.L,[1]*n)))
    return sorted(out)
def fanrays(f,forests,pairs=True,maxn=6):
    n=len(f.L); ix={l:i for i,l in enumerate(f.L)}; polys=[]; seen=set()
    def emb(Pol,b):
        r={}
        for m,c in Pol.items():
            v=[0]*n
            for a,l in zip(m,sorted(b)): v[ix[l]]=a
            r[tuple(v)]=c
        return r
    tot=[]
    for els in forests:
        Un={(0,)*n:1}; bl=blocks(f,els); Fn={}
        for b in bl:
            U,Fp=f.uf(b)
            if b not in seen: seen.add(b); polys+= [emb(U,b),emb(Fp,b)]
        for b in bl: Un=pmul(Un,emb(f.uf(b)[0],b))
        for b in bl:
            q=emb(f.uf(b)[1],b)
            for c in bl:
                if c!=b: q=pmul(q,emb(f.uf(c)[0],c))
            Fn=padd(Fn,q)
        tot.append((Un,Fn))
        polys.append(Fn)
    if pairs:
        for i in range(len(tot)):
            for j in range(i):
                polys.append(padd(pmul(tot[i][1],tot[j][0]),pmul(tot[j][1],tot[i][0])))
    polys.sort(key=len)
    return rays([q for q in polys if len(q)>1]+[polys[-1]],n)[0]
def subsets(n): return [tuple(int(i in s) for i in range(n)) for k in range(1,n) for s in itertools.combinations(range(n),k)]
def study(x,elsets,forests,label,rs=None,rnd=0,faces=False,verbose=True,d=4,seeds=(1,)):
    f=x if isinstance(x,Fam) else Fam(x,d); t=time.time()
    if rs is None: rs=enumrays(fanpolys(f,forests),len(f.L),{6:8,7:6,8:5}[len(f.L)]); print('  rays',len(rs),'max entry',max(map(max,rs)),round(time.time()-t,1),'s',flush=True)
    projs=set(rs)|(set(subsets(len(f.L))) if faces else set()); rg=random.Random(5)
    for _ in range(rnd): 
        w=[rg.randrange(4) for _ in f.L]; m=min(w); projs.add(tuple(z-m for z in w))
    tv=testvecs(f,forests,projs); bad=[]; mn=99
    for w in tv:
        for sd in seeds:
            b,raw,grp,lead=value(f,forests,w,sd)
            mn=min(mn,b)
            if b<=0: bad.append((w,b,raw))
    print(label,f.F['name'],'forests',len(forests),'fan rays',len(rs),'test vectors',len(tv),'min margin',mn,'nonpositive',len(bad),round(time.time()-t,1),'s',flush=True)
    if verbose:
        for b in bad[:14]: print('    ',[b[0][i] for i in f.L],'margin',b[1],'termwise',b[2],flush=True)
    return f,bad
def enumrays(polys,n,mx):
    """all primitive rays with entries in 0..mx of the common normal fan (exact criterion via rank of tight exponents)"""
    Es=[np.array(sorted(Pl),dtype=np.float32) for Pl in polys if len(Pl)>1]
    # keep only vertices-relevant duplicates out
    Es=list({e.tobytes():e for e in Es}.values()); Es.sort(key=len)
    E2=[np.einsum('ij,ik->ijk',e,e).reshape(len(e),-1) for e in Es]
    tail=np.array(list(itertools.product(range(mx+1),repeat=min(n-2,5))),dtype=np.float32); out=[]
    for head in itertools.product(range(mx+1),repeat=n-tail.shape[1]):
        W=np.hstack([np.tile(np.array(head,dtype=np.float32),(len(tail),1)),tail]); W=W[W.min(1)==0]
        g=np.gcd.reduce(W.astype(np.int64),axis=1); W=W[g==1]
        if not len(W): continue
        G=np.zeros((len(W),n,n),dtype=np.float32)
        for e,e2 in zip(Es,E2):
            v=W@e.T; T=(v<v.min(1)[:,None]+.5).astype(np.float32); s0=T.sum(1); s1=T@e
            G+=(T@e2).reshape(-1,n,n)/s0[:,None,None]-np.einsum('ij,ik->ijk',s1,s1)/(s0**2)[:,None,None]
        ev_=np.linalg.eigvalsh(G.astype(np.float64)); r=(ev_>1e-3).sum(1); assert r.max()<=n-1
        out+=[tuple(int(z) for z in w) for w in W[r>=n-2]]
    return sorted(set(out))
def fanpolys(f,forests,pairs=True):
    n=len(f.L); ix={l:i for i,l in enumerate(f.L)}; polys=[]; seen=set(); tot=[]
    def emb(Pol,b):
        r={}
        for m,c in Pol.items():
            v=[0]*n
            for a,l in zip(m,sorted(b)): v[ix[l]]=a
            r[tuple(v)]=c
        return r
    for els in forests:
        Un={(0,)*n:1}; bl=blocks(f,els); Fn={}
        for b in bl:
            if b not in seen: seen.add(b); polys+=[emb(f.uf(b)[0],b),emb(f.uf(b)[1],b)]
            Un=pmul(Un,emb(f.uf(b)[0],b))
        for b in bl:
            q=emb(f.uf(b)[1],b)
            for c in bl:
                if c!=b: q=pmul(q,emb(f.uf(c)[0],c))
            Fn=padd(Fn,q)
        if not any(t[0]==Un and t[1]==Fn for t in tot): tot.append((Un,Fn))
    if len(tot)>1: polys+=[t[1] for t in tot]
    if pairs:
        for i in range(len(tot)):
            for j in range(i): polys.append(padd(pmul(tot[i][1],tot[j][0]),pmul(tot[j][1],tot[i][0])))
    return [p for p in polys if len(p)>1]
