"""Independent 1/2-loop open-line engine (audit). Minkowski (+---), ext. mass 1, S=1/(k-slash-M), photon -g/(k^2-lam^2) minus the same with Lam.
Own Dirac traces (explicit matrices + exact fit), own Schwinger parametrisation. Units x=e^2/16pi^2."""
import numpy as np, itertools, math, functools
from sympy import ring, QQ
I2=np.eye(2);sx=np.array([[0,1],[1,0]],complex);sy=np.array([[0,-1j],[1j,0]]);sz=np.diag([1,-1]).astype(complex)
G=[np.kron(np.diag([1,-1]),I2).astype(complex)]+[np.kron(np.array([[0,1],[-1,0]]),s) for s in (sx,sy,sz)]
g=np.array([1,-1,-1,-1.]); ID=np.eye(4,dtype=complex)
Gl=[g[m]*G[m] for m in range(4)]   # lower index
def sl(k): return np.einsum('nm,mab->nab',k*g,np.array(G))
def dot(a,b): return (a*b*g).sum(-1)
P0=np.array([1.,0,0,0]); PS=G[0]
rng=np.random.default_rng(5)
# external "closers": trace functional of (Gamma^mu words)
def comm(a,b): return a@b-b@a
# Lines: electron momentum q_l = p + sum r_li k_i
ROWS={1:[(-1,)],'a':[(-1,0),(-1,-1),(0,-1)],'b':[(-1,0),(-1,-1)]}
SKEL={1:([0,0],[0]),'a':([0,1,0,1],[0,1,2]),'b':([0,1,1,0],[0,1,0])}  # photon index at vertices, line class of the segments
def words(sk,mode,ins=()):
    """token lists (coef, tokens). mode: 'S' self-energy, 'V' vertex at q=0, 'T' d/dq_rho of vertex. ins: list of insertion tokens ('1' or 'K') each placed on all lines, all orders"""
    ph,seg=SKEL[sk]; out=[]
    base=[]
    if mode=='S':
        t=[('g',ph[0])]
        for v,s in zip(ph[1:],seg): t+=[('S',s),('g',v)]
        base=[(1.,t)]
    else:
        for j in range(len(seg)):
            t=[('g',ph[0])]
            for i,(v,s) in enumerate(zip(ph[1:],seg)):
                t+=[('S',s)]+([('mu',),('S',s)] if i==j else [])+[('g',v)]
            base.append((1.,t))
    def put(ws,tok):   # -> S tok S on every line
        r=[]
        for c,t in ws:
            for i,x in enumerate(t):
                if x[0]=='S': r.append((c,t[:i]+[x,tok+(x[1],) ,x]+t[i+1:]))
        return r
    for q in ins: base=put(base,(q,))
    if len(ins)==2 and ins[0]==ins[1]: base=[(c/2,t) for c,t in base]   # unordered pairs: each word made twice
    if mode=='T':
        r=[]
        for c,t in base:
            m=t.index(('mu',))
            for i,x in enumerate(t):
                if x[0]=='S': r.append((c*(-.5 if i<m else .5),t[:i]+[x,('rho',),x]+t[i+1:]))
                if x[0]=='K': r.append((c*(.5 if i<m else -.5),t[:i]+[('rho',)]+t[i+1:]))   # d/dq of the k-slash insertion itself
        base=r
    return base
def chain(t,qs,phv,mu,rho,M):
    A=None
    for x in t:
        if x[0]=='g': B=(G if x[1] not in phv['seen'] else Gl)[phv[x[1]]]; phv['seen'].add(x[1])
        elif x[0]=='S': B=qs[x[1]]+M*ID
        elif x[0]=='mu': B=G[mu]
        elif x[0]=='rho': B=G[rho]
        elif x[0]=='1': continue
        elif x[0]=='K': B=qs[x[1]]
        A=B if A is None else A@B
    return A
def functional(mode,F0,F1=None):
    """scalar from matrices. 'S': (Tr[(P+1)Sigma])/4 = A+B.  'V': F1 = Tr[(P+1) P_mu V^mu]/4"""
L4=[0,1,2,3]
CS=[[comm(Gl[m],Gl[n]) for n in L4] for m in L4]
PP=PS+ID
def Tzero(V):  # contribution of V^mu(P,P) to the first order term: dict mu->matrix(n,4,4); rho=nu spatial
    r=0
    for m in L4:
        for n in (1,2,3):
            if m==n: continue
            X=-.5*(G[n]@CS[m][n]@PP-PP@CS[m][n]@G[n]); r=r+np.einsum('ab,nba->n',X,V[m])
    return r
def Tone(m,n): return PP@CS[m][n]@PP
# calibration: Gamma=F1 gamma^mu + F2*(-1/4)[gamma^mu,gamma^rho]q_rho  (= i sigma^{mu nu}q_nu/2m, q=p'-p)
al=Tzero([G[m][None] for m in L4])[0].real
be=sum(np.trace(Tone(m,n)@(-.25*comm(G[m],G[n]))) for m in L4 for n in (1,2,3) if m!=n).real
NAMES=['s11','s22','s12','t1','t2','h11','h12','h22','u1','u2']
R,s11,s22,s12,t1,t2,h11,h12,h22,u1,u2=ring(NAMES,QQ)
def monos(L,D):
    r=[]
    for a in range(D//2+1):
        for b in (range(D//2+1) if L==2 else [0]):
            for c in (range(D//2+1) if L==2 else [0]):
                for d in range(D+1):
                    for e in (range(D+1) if L==2 else [0]):
                        if 2*(a+b+c)+d+e<=D: r.append((a,b,c,d,e))
    return r
def gauss(f):
    d=lambda q,v:q.diff(v)
    def L11(q): return 8*d(q,s11)+4*s11*d(d(q,s11),s11)+s22*d(d(q,s12),s12)+d(d(q,t1),t1)+4*s12*d(d(q,s11),s12)+4*t1*d(d(q,s11),t1)+2*t2*d(d(q,s12),t1)
    def L22(q): return 8*d(q,s22)+4*s22*d(d(q,s22),s22)+s11*d(d(q,s12),s12)+d(d(q,t2),t2)+4*s12*d(d(q,s22),s12)+4*t2*d(d(q,s22),t2)+2*t1*d(d(q,s12),t2)
    def L12(q):
        a=[(2,s11,'1'),(1,s12,'2'),(1,t1,'p')]; b=[(2,s22,'2'),(1,s12,'1'),(1,t2,'p')]
        ip={('1','1'):s11,('2','2'):s22,('1','2'):s12,('2','1'):s12,('1','p'):t1,('p','1'):t1,('2','p'):t2,('p','2'):t2,('p','p'):R(1)}
        r=4*d(q,s12)
        for c,v,x in a:
            for c2,v2,y in b: r+=c*c2*ip[x,y]*d(d(q,v),v2)
        return r
    tot=f; cur=f; n=1
    while True:   # exp( 1/2 G_ij d_i.d_j ), G=-1/2 A^{-1}=-h/2
        cur=(L11(cur)*h11+L22(cur)*h22+2*L12(cur)*h12)*QQ(-1,4)
        if cur==0: break
        cur=cur*QQ(1,n); n+=1; tot+=cur
    return tot.compose([(s11,u1**2),(s22,u2**2),(s12,u1*u2),(t1,u1),(t2,u2)])
def denpow(t,nl):
    n=[0]*nl
    for x in t:
        if x[0]=='S': n[x[1]]+=1
    return tuple(n)
@functools.lru_cache(None)
def build(sk,what,ins=(),M=1.0,pos=None):
    """what: 'S','F1','F2'. returns list of (denpows, qpower, polynomial as arrays)"""
    L=1 if sk==1 else 2; nl=len(ROWS[sk])
    mode={'S':'S','F1':'V','F2':'T'}[what]
    W=[(m,)+w for m in ((mode,) if what!='F2' else ('V','T')) for w in words(sk,m,ins)]
    groups={}
    for m,c,t in W: groups.setdefault(denpow(t,nl),[]).append((m,c,t))
    out=[]
    for dp,ws in groups.items():
        D=max(sum(x[0] in 'SK' for x in t) for _,_,t in ws)
        mon=monos(L,D); N=int(1.5*len(mon))+10
        ks=rng.integers(-4,5,size=(L,N,4)).astype(float)
        qs=[sl(P0+sum(r[i]*ks[i] for i in range(L))) for r in ROWS[sk]]
        val=np.zeros(N,complex)
        for m,c,t in ws:
            for idx in itertools.product(L4,repeat=L):
                pv=lambda:{'seen':set(),**dict(enumerate(idx))}
                if m=='S': val+=c*np.einsum('ab,nba->n',PP,chain(t,qs,pv(),0,0,M))/4
                elif what=='F1': val+=c*np.einsum('ab,nba->n',PP,chain(t,qs,pv(),0,0,M))/4
                elif m=='V':
                    V=[chain(t,qs,pv(),mu,0,M) for mu in L4]
                    val+=c*(Tzero(V)/be)
                    val+=-al/be*c*np.einsum('ab,nba->n',PP,V[0])/4
                else:
                    for mu in L4:
                        for n in (1,2,3):
                            if mu!=n: val+=c*np.einsum('ab,nba->n',Tone(mu,n),chain(t,qs,pv(),mu,n,M))/be
        inv=[dot(ks[0],ks[0]),dot(ks[-1],ks[-1]),dot(ks[0],ks[-1]),ks[0][:,0],ks[-1][:,0]]
        B=np.stack([np.prod([inv[i]**e[i] for i in range(5)],axis=0) for e in mon],1)
        sc=np.abs(B).max(0); sc[sc==0]=1
        co,_,rk,_=np.linalg.lstsq(B/sc,val,rcond=1e-12); assert rk==len(mon),(rk,len(mon))
        assert abs(B/sc@co-val).max()<1e-8*(1+abs(val).max()),'fit'
        co=co/sc; assert abs(co.imag).max()<1e-8
        out.append((dp,poly_from(mon,co.real)))
    return finish(out)
def poly_from(mon,co):
    f=R(0)
    exact=np.all(abs(co*96-np.round(co*96))<1e-5)
    for e,c in zip(mon,co):
        if exact: 
            if round(c*96): f+=QQ(int(round(c*96)),96)*s11**e[0]*s22**e[1]*s12**e[2]*t1**e[3]*t2**e[4]
        elif abs(c)>1e-10: f+=QQ(int(round(c*2**44)),2**44)*s11**e[0]*s22**e[1]*s12**e[2]*t1**e[3]*t2**e[4]
    return f
def finish(lst):
    r=[]
    for dp,f in lst:
        gq=gauss(f); by={}
        for e,c in gq.terms(): by.setdefault(e[5]+e[6]+e[7],[]).append((e[5:],float(c)))
        for q,ts in by.items(): r.append((dp,q,ts))
    return r
def smooth(n,k):
    x,w=np.polynomial.legendre.leggauss(n); x=(x+1)/2; w=w/2
    # regularised incomplete beta map of order k
    c=math.factorial(2*k+1)/math.factorial(k)**2
    from numpy.polynomial import polynomial as Po
    p=Po.polyfromroots([0]*k); q=np.array([1.]); 
    for _ in range(k): q=Po.polymul(q,[1,-1])
    d=Po.polymul(p,q)*c; I=Po.polyint(d)
    # evaluate with accuracy near 1 by symmetry
    y=np.where(x<.5,Po.polyval(x,I),0); yc=np.where(x<.5,1-y,Po.polyval(1-x,I)); y=np.where(x<.5,y,1-yc)
    return y,yc,w*Po.polyval(x,d)
def smoothde(n,h0=3.4):
    s=np.linspace(-h0,h0,n); h=s[1]-s[0]; q=np.exp(-math.pi*np.sinh(s))
    return 1/(1+q),q/(1+q),h*math.pi*np.cosh(s)*q/(1+q)**2
def integ(terms,sk,lam,Lam,M=1.,n=40,rule=None):
    """terms: from build. returns the x^L coefficient"""
    L=1 if sk==1 else 2; rows=np.array(ROWS[sk]); nl=len(rows)
    y,yc,w=rule or smooth(n,3)
    dim=nl+L-1; tot=0.
    sg=[(m,s) for m,s in ((lam**2,1.),(Lam**2,-1.))]
    secs=[0,1,2] if sk=='a' else [None]
    outer=[(q,o) for q in secs for o in (range(len(y)) if dim>=3 else [None])]
    for sec,o in outer:
        ax=[np.arange(len(y))]*(dim-(o is not None))
        g_=np.meshgrid(*ax,indexing='ij'); g_=[z.ravel() for z in g_]
        if o is not None: g_=[np.full(g_[0].shape,o)]+g_
        Y=[y[i] for i in g_]; C=[yc[i] for i in g_]; J=np.prod([w[i] for i in g_],axis=0)
        if sk==1: a=[Y[0]]; z=[C[0]]
        elif sk=='b':
            a=[C[0]*Y[1],Y[0]*Y[2]]; z=[C[0]*C[1],Y[0]*C[2]]; J=J*Y[0]*C[0]
        else:   # chains X0={a0,z1}, X1={a2,z2}, X2={a1}; partition of unity over the largest chain
            X=[None]*3; X[sec]=C[0]; X[(sec+1)%3]=Y[0]*Y[1]; X[(sec+2)%3]=Y[0]*C[1]
            J=J*Y[0]*X[sec]**2/(X[0]**2+X[1]**2+X[2]**2)*X[0]*X[1]
            a=[X[0]*Y[2],X[2],X[1]*Y[3]]; z=[X[0]*C[2],X[1]*C[3]]
        A=[[sum(a[l]*rows[l][i]*rows[l][j] for l in range(nl))+(z[i] if i==j else 0) for j in range(L)] for i in range(L)]
        b=[sum(a[l]*rows[l][i] for l in range(nl)) for i in range(L)]; c=sum(a)
        if L==1:
            det=A[0][0]; H=[1/det,0,0]; U=[-b[0]/det,0]
        else:
            if sk=='b': det=a[0]*(a[1]+z[1])+z[0]*(a[1]+z[1])+a[1]*z[1]
            else: det=z[0]*z[1]+z[0]*(a[1]+a[2])+z[1]*(a[0]+a[1])+a[0]*a[1]+a[1]*a[2]+a[0]*a[2]
            H=[A[1][1]/det,-A[0][1]/det,A[0][0]/det]; U=[-(H[0]*b[0]+H[1]*b[1]),-(H[1]*b[0]+H[2]*b[1])]
        E0=c*(M*M-1)-sum(b[i]*U[i] for i in range(L))     # + b A^-1 b, no cancellation
        Es=[(E0+sum(zz*m for zz,(m,_) in zip(z,cc)),np.prod([s for _,s in cc])) for cc in itertools.product(sg,repeat=L)]
        KT={}
        def K(s):
            if s not in KT:
                if s==0:   # -sum sign*log E, numerically stable
                    KT[s]=-sum(q*np.log(e) for e,q in Es) if L==1 else -(np.log1p((Es[0][0]*Es[3][0]-Es[1][0]*Es[2][0])/(Es[1][0]*Es[2][0])))
                else:   # signed sum over the regulators, written with positive terms only
                    D=Lam**2-lam**2
                    hh=lambda n,v: 1. if n==0 else (v[0]**n if len(v)==1 else sum(v[0]**i*hh(n-i,v[1:]) for i in range(n+1)))
                    e=[1/x for x,_ in Es]
                    KT[s]=math.gamma(s)*(z[0]*D*hh(s-1,e)*e[0]*e[1] if L==1 else z[0]*z[1]*D*D*(hh(s-1,e[1:])*e[1]*e[2]*e[3]+hh(s-1,e[:3])*e[0]*e[1]*e[2]))
            return KT[s]
        pw={}
        def P(nm,arr,e):
            if e==0: return 1.
            if (nm,e) not in pw: pw[nm,e]=arr**e
            return pw[nm,e]
        acc=0.
        for dp,q,ts in terms:
            nn=sum(dp); s=nn+L-2*L-q
            assert s>=0,(dp,q)
            f=0.
            for e,co in ts: f=f+co*P('h11',H[0],e[0])*P('h12',H[1],e[1])*P('h22',H[2],e[2])*P('u1',U[0],e[3])*P('u2',U[1],e[4])
            wt=(-1.)**(nn+L)
            for l in range(nl):
                if dp[l]==0: raise ValueError
                wt=wt*P(('a',l),a[l],dp[l]-1)/math.factorial(dp[l]-1)
            acc=acc+f*wt*K(s)
        tot+=(acc*J/det**2).sum()
    return tot
def val(what,sk,lam,Lam,ins=(),M=1.,n=40,rule=None): return integ(build(sk,what,tuple(ins),M),sk,lam,Lam,M,n,rule)
if __name__=='__main__':
    import time
    l,Lm=11/13,40/13
    for k in (1,2):
      for wh in ('F2','F1','S'):
        t=time.time(); print('a',k,wh,[val(wh,'a',l,Lm,rule=smooth(n,k)) for n in (16,24,32,40)],round(time.time()-t,1),flush=True)
