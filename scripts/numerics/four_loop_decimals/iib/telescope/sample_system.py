"""Matrix of the forms, boundary terms and derivative of the diagonal functions at random points.  usage: sample_system.py JOB COUNT"""
from closure_system import *
import time
from flint import nmod_poly,nmod_mat
inv=lambda x:pow(int(x)%p,-1,p)
class Red2(Red):
    def __init__(R,s,sg,o,K):
        R.s,R.sg,R.fs=s,sg,facs(s);R.A=system(s,sg);R.B=ssystem(s,sg);rows=[];R.gen=[]
        for j in range(16):
            for kind,mx in (('oo',K),('0',o[0]),('4',o[1]),('q',o[2]),('l',o[3]),('s',o[4])):
                for k in range(0 if kind=='oo' else 1,mx+1):
                    for e in (0,1) if kind=='l' else (0,):
                        g=Rat(P(*([0]*k+[1]))) if kind=='oo' else Rat(P(0,1) if e else P(1),R.fs[kind]**k)
                        v={i:g*a for i,a in R.A[j].items()};v[j]=v[j]+g.diff() if j in v else g.diff()
                        rows.append(vec(v,R.fs));R.gen.append((j,(kind,k,e)))
        keys=sorted({k for r in rows for k in r},key=weight);R.keys=keys;n,m=len(keys),len(rows)
        M=nmod_mat([[r.get(k,0) for k in keys]+[int(a==i) for a in range(m)] for i,r in enumerate(rows)],p);M,_=M.rref()
        R.piv={};R.T={}
        for i in range(m):
            row=[int(M[i,j]) for j in range(n)];j=next((j for j,x in enumerate(row) if x),None)
            if j is None:break
            R.piv[keys[j]]={keys[l]:x for l,x in enumerate(row) if x and l!=j};R.T[keys[j]]={a:int(M[i,n+a]) for a in range(m) if int(M[i,n+a])}
    def reduce2(R,v):
        g={}
        for k,x in v.items():
            if k in R.piv:
                for a,y in R.T[k].items():g[a]=(g.get(a,0)+x*y)%p
        return R.reduce(v),{a:x for a,x in g.items() if x}
# ---------- series helpers: lists of ints mod p
def shiftser(r,c,N):
    """Rat r at t=c+d : (valuation, coefs[N])"""
    sh=nmod_poly([c%p,1],p);n=r.n(sh);d=r.d(sh);v=0
    while int(d[v])==0:v+=1
    return -v,divser([int(n[i]) for i in range(N)],[int(d[i+v]) for i in range(N)],N)
def divser(a,b,N):
    i0=inv(b[0]);o=[]
    for k in range(N):o.append((a[k]-sum(b[j]*o[k-j] for j in range(1,k+1)))*i0%p)
    return o
def infser(r,N):
    """Rat at t=1/z: (valuation in z, coefs)"""
    dn,dd=r.n.degree(),r.d.degree();a=[int(r.n[dn-i]) if i<=dn else 0 for i in range(N)];b=[int(r.d[dd-i]) if i<=dd else 0 for i in range(N)]
    return dd-dn,divser(a,b,N)
def mul(a,b,N):return [sum(a[i]*b[k-i] for i in range(k+1))%p for k in range(N)]
def sqrtser(a,r0,N):
    o=[r0];i2=inv(2*r0)
    for k in range(1,N):o.append((a[k]-sum(o[j]*o[k-j] for j in range(1,k)))*i2%p)
    return o
def integ(a,c0,N):return [c0%p]+[a[k-1]*inv(k)%p for k in range(1,N)]
NS=9;NP=14
def local_s(R):
    """phi_c(s+d)=sum d^k (U[c][k]+ln d V[c][k]) , vectors of length 14 over pi"""
    s,sg=R.s,R.sg;Z=lambda:[0]*NP;U=[[Z() for _ in range(NS)] for _ in range(16)];V=[[Z() for _ in range(NS)] for _ in range(16)]
    q2=[s*(s+4)%p,(2*s+4)%p,1]+[0]*(NS-3);sig=sqrtser(q2,sg,NS);isg=divser([1]+[0]*(NS-1),sig,NS);l1=integ(isg,0,NS)
    U[0][0][0]=1
    for k in range(NS):U[1][k][0]=sig[k];U[2][k][0]=l1[k]
    U[2][0][7]=1
    sl0=mul(sig,l1,NS)
    for k in range(NS):U[3][k][0]=sl0[k];U[3][k][7]=sig[k]
    A={(i,j):shiftser(R.A[i][j],s,NS+1) for i in range(4,10) for j in R.A[i]}
    res={}   # residue matrix
    AA={}
    for (i,j),(v,c) in A.items():
        assert v>=-1,(i,j,v);AA[i,j]=c if v==-1 else [0]*(-1-v if v<-1 else v+1)+c   # index m -> power m-1
        if AA[i,j][0]:res[i,j]=AA[i,j][0]
    # r l^T with l_4=1
    piv=next(j for j in range(4,10) if (4,j) in res);assert piv==4
    r=[res.get((i,4),0) for i in range(4,10)];l=[res.get((4,j),0)*inv(res[4,4])%p for j in range(10)]
    for i in range(4,10):
        for j in range(10):assert (res.get((i,j),0)-r[i-4]*l[j])%p==0
    lv=lambda y:[sum(l[4+i]*y[i][a] for i in range(6))%p for a in range(NP)]
    assert sum(l[4+i]*r[i] for i in range(6))%p==2
    # order 0
    for i,a in ((5,1),(6,2),(7,3),(8,4),(9,5)):U[i][0][a]=1
    x1=[0]*NP
    for j in (0,1,5,6,7,8,9):
        for a in range(NP):x1[a]=(x1[a]-l[j]*U[j][0][a])%p
    U[4][0]=x1
    for k in range(1,NS):
        S=[Z() for _ in range(6)];T=[Z() for _ in range(6)]
        for (i,j),c in AA.items():
            for m in range(0,k+1):
                cc=c[m]
                if not cc or k-m<0:continue
                if m==0 and j>=4:continue      # residue times the unknown of the same order
                u_,v_=U[j][k-m],V[j][k-m]
                for a in range(NP):
                    if u_[a]:S[i-4][a]=(S[i-4][a]+cc*u_[a])%p
                    if v_[a]:T[i-4][a]=(T[i-4][a]+cc*v_[a])%p
        if k!=2:
            f=lambda y:(lambda q:[[(y[i][a]*inv(k)+r[i]*q[a]*inv(k*(k-2)))%p for a in range(NP)] for i in range(6)])(lv(y))
            v_=f(T);u_=f([[ (S[i][a]-v_[i][a])%p for a in range(NP)] for i in range(6)])
        else:
            assert not any(any(t) for t in T);c=[x*inv(2)%p for x in lv(S)];v_=[[r[i]*c[a]%p for a in range(NP)] for i in range(6)]
            y=[[(S[i][a]-v_[i][a])%p for a in range(NP)] for i in range(6)];h=[-y[0][a]*inv(2)%p for a in range(NP)];h[6]=(h[6]+1)%p;h=[x*inv(r[0])%p for x in h]
            u_=[[(y[i][a]*inv(2)+h[a]*r[i])%p for a in range(NP)] for i in range(6)]
        for i in range(6):U[4+i][k],V[4+i][k]=u_[i],v_[i]
    # products x * sigma ell = x*(sl0+L sig)
    for i in range(6):
        for W in (U,V):
            for k in range(NS):
                o=Z()
                for m in range(k+1):
                    w=W[4+i][k-m]
                    for a in range(7):
                        if w[a]:o[a]=(o[a]+w[a]*sl0[m])%p;o[a+7]=(o[a+7]+w[a]*sig[m])%p
                W[10+i][k]=o
    return U,V
NI=14
def local_inf(R):
    """finite part data at t=oo: phi_c = sum z^k c_k (starting at power -1), ln t dropped"""
    from flint import fmpz_poly
    import math
    s,sg=R.s,R.sg;al=(sg-s)*inv(2*s)%p;K=NI;A=fmpz_poly([0,1]);ph=[fmpz_poly([1])]
    for k in range(1,K+1):
        c=fmpz_poly([0])
        for i in range(k):c+=ph[i]*ph[k-1-i]
        ph.append((A-1)*c-A*ph[k-1])
    d=[2-ph[0]]+[-ph[k]-A*ph[k-1] for k in range(1,K+1)];X=[]
    for k in range(K+1):
        c=fmpz_poly([0])
        for i in range(k+1):c+=ph[i]*ph[k-i]
        for i in range(k):c-=X[i]*d[k-i]
        X.append(c)
    cat=[1]
    for j in range(2*K+6):cat.append(cat[-1]*2*(2*j+1)//(j+2))
    mu=[sum(pow(s,m-j,p)*((-1)**j*math.comb(m,2*j)*cat[j]) for j in range(m//2+1))%p for m in range(2*K+6)]
    av=lambda Q,h=0:sum(mu[i+h]*int(Q[i]) for i in range(Q.degree()+1))%p;avi=lambda Q:(sum(mu[i-1]*int(Q[i]) for i in range(1,Q.degree()+1))+al*int(Q[0]))%p
    f={};N=NI                                   # f[c][k] coefficient of z^(k-1)
    f[4]=[0,0]+[av(q) for q in ph[:N-2]];f[5]=[0,0,0]+[av(q) for q in X[:N-3]];x3=[0,0]+[av(q,1) for q in ph[:N-2]];x3[1]=(x3[1]+1)%p;x3[2]=(x3[2]-s)%p;f[6]=x3
    f[7]=[0,0]+[avi(q) for q in ph[:N-2]]
    g=sqrtser([1,4]+[0]*(N-2),1,N);f[0]=[0,1]+[0]*(N-2);f[1]=g[:N]                    # sigma=t g : z^-1
    dl=divser([1]+[0]*(N-1),g,N);l0=[0]+[(dl[k]-(k==0))*(-inv(k))%p for k in range(1,N)]   # d ell/dz=-1/(z g): ell=ln t+l0
    f[2]=[0]+l0[:N-1];f[3]=mul(g,l0,N)
    ser={(i,j):infser(R.A[i][j],N+4) for i in (8,9) for j in R.A[i]}
    for i in (8,9):
        y=[0,0,0]                                  # orders -1,0,1 vanish
        f[i]=y
        for n in range(3,N):                       # power n-1 : -(n-1) y_n = [t*rhs]_(n-1)
            tot=0;a0=0
            for (ii,j),(v,c) in ser.items():
                if ii!=i:continue
                # t*A : valuation v-1 ; term z^(v-1+m) * z^(k-1)
                for m in range(N+4):
                    k=(n-1)-(v-1+m)+1
                    if k<0:break
                    if j==i and k==n:a0=(a0+c[m])%p;continue
                    if j==i and k>n:assert c[m]==0;continue
                    if k<len(f[j]):tot+=c[m]*f[j][k]
                    elif c[m]:assert False,(i,j,n,k)
            y.append(tot*inv(-(n-1)-a0)%p)
    for i in range(6):                             # x*sigma*ell: valuations -1 and -1 (sigma ell0 has z^0 at least)
        full=[0]*(N+1)
        for a in range(N):
            for b in range(N):
                if a+b<N+1:full[a+b]=(full[a+b]+f[4+i][a]*f[3][b])%p
        f[10+i]=full[1:]
        assert full[0]==0
    return f
def functional(R,U,V,f,c,key):
    """(-FP at s, FP at oo) of phi_c*mon"""
    kind,k,e=key;s=R.s;r=Rat(P(*([0]*k+[1]))) if kind=='oo' else Rat(P(0,1) if e else P(1),R.fs[kind]**k)
    v,co=shiftser(r,s,NS);a=[0]*NP
    for m in range(NS):
        j=-(v+m)
        if 0<=j<NS and co[m]:
            for q in range(NP):a[q]=(a[q]-co[m]*U[c][j][q])%p
    assert -v<NS
    v,co=infser(r,NI);t=0
    for m in range(NI):
        j=-(v+m)+1
        if 0<=j<NI:t+=co[m]*f[c][j]
        elif j>=NI:assert co[m]==0 or False,'order'
    return a,t%p
def sample(u,W):
    """W: list of 15 dicts key->(N,D) in u"""
    iu=inv(u);s=(1-u)**2*iu%p;sg=(1-u*u)*iu%p;du=-u*u*inv(1-u*u)%p      # du/ds
    R=Red2(s,sg,(5,4,3,3,4),6);U,V=local_s(R);f=local_inf(R)
    ev=lambda Q:int(Q(u))
    w=[];dw=[]
    for d in W:
        a={};b={}
        for k,(N,D) in d.items():n_,d_=ev(N),inv(ev(D));a[k]=n_*d_%p;b[k]=(ev(N.derivative())*d_-n_*ev(D.derivative())*d_*d_)%p*du%p
        w.append(a);dw.append(b)
    pv=[next(k for k in d if len(d[k][0])==1 and int(d[k][0][0])==1 and len(d[k][1])==1 and all(k not in W[j] for j in range(15) if j!=i)) for i,d in enumerate(W)]
    F_={}
    def fun(c,key):
        if (c,key) not in F_:F_[c,key]=functional(R,U,V,f,c,key)
        return F_[c,key]
    MM=[[0]*29 for _ in range(29)]
    def addb(row,c,key,x,ats=True,atinf=True):
        a,t=fun(c,key)
        for q in range(NP):row[15+q]=(row[15+q]+x*a[q])%p
        if atinf:row[15]=(row[15]+x*t)%p
    def dec(v,row):
        res,g=R.reduce2(v);c=[res.get(k,0) for k in pv]
        for i in range(15):
            row[i]=(row[i]+c[i])%p
            for k,x in w[i].items():res[k]=(res.get(k,0)-c[i]*x)%p
        assert not any(res.values()),'not in the module'
        for a,x in g.items():j,key=R.gen[a];addb(row,j,key,x)
    for i in range(15):
        v=dict(dw[i])
        for k,x in w[i].items():
            for l,y in R.dsel(k).items():v[l]=(v.get(l,0)+x*y)%p
        dec(v,MM[i])
        for k,x in w[i].items():addb(MM[i],k[0],k[1],x,atinf=False)
    GG=[0]*29;dec(vec(integrand(s,sg),R.fs),GG)
    # diagonal states: total derivative (A+B) phi, orders 0 and 2
    tot={}
    for i in range(4,10):
        for src in (R.A,R.B):
            for j,x in src[i].items():tot[i,j]=tot[i,j]+x if (i,j) in tot else x
    def order(i,n):
        o=[0]*NP;lg=[0]*NP
        for (ii,j),x in tot.items():
            if ii!=i or not x.n:continue
            v,c=shiftser(x,s,NS)
            for m in range(NS):
                k=n-(v+m)
                if 0<=k<NS and c[m]:
                    for a in range(NP):o[a]=(o[a]+c[m]*U[j][k][a])%p;lg[a]=(lg[a]+c[m]*V[j][k][a])%p
        return o,lg
    isg=inv(sg);rows=[(1,5,0),(2,6,0),(3,7,0),(4,8,0),(5,9,0),(6,4,2)]
    for a,i,n in rows:
        o,lg=order(i,n)
        if n==0:assert not any(lg)
        for q in range(7):
            assert o[q+7]==0;MM[15+a][15+q]=o[q];MM[22+a][22+q]=o[q]
        MM[22+a][15+a]=isg
    MM[22][15]=isg
    for i,n in ((4,-1),(5,-1),(9,-1),(4,-2)):assert not any(order(i,n)[0]),'pole does not cancel'
    chk=[(order(4,0)[0][q]) for q in range(7)]
    return MM,GG
if __name__=='__main__':
    keys,W=pickle.load(open('tele6_%s.pkl'%os.environ.get('TAG','a'),'rb'));W=[{k:(nmod_poly(n,p),nmod_poly(d,p)) for k,(n,d) in x.items()} for x in W]
    random.seed(1000+int(sys.argv[1]));t=time.time();out=[]
    for _ in range(int(sys.argv[2])):
        u=random.randrange(p);out.append((u,)+sample(u,W))
    pickle.dump(out,open('tele7_%s_%s.pkl'%(os.environ.get('TAG','a'),sys.argv[1]),'wb'));print(len(out),time.time()-t)
