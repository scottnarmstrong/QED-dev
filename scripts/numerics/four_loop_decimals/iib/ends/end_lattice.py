"""End points of the 54-component system: lattice basis and resonant normal form, exact over Q.  usage: end_lattice.py AT [ORDERS]   (AT 0: s = infinity, 1: s = 0) Writes ends_AT.pkl, with ORDERS ends_ATL.pkl."""
import pickle,sys,time
from flint import fmpq_poly,fmpq_mat,fmpq,fmpz_mat
at=int(sys.argv[1]);t0=time.time();MM_=26;KBIG=int(sys.argv[2]) if len(sys.argv)>2 else 14;MBIG=KBIG+14;KM=KBIG
keys,M,G=pickle.load(open('../telescope/sys54.pkl','rb'));n=54
def pq(x):
    c={}
    for t in x.replace('-','+-').replace(' ','').replace('*','').split('+'):
        if not t:continue
        a,b=(t.split('u') if 'u' in t else (t,None));e=0 if b is None else (int(b[1:]) if b else 1);a={'':'1','-':'-1'}.get(a,a);c[e]=c.get(e,0)+int(a)
    return fmpq_poly([c.get(i,0) for i in range(max(c)+1)])
X=fmpq_poly([0,1]);J=(X*X-1,X*X) if at==0 else (1-X*X,X*X)     # x=u at 0, x=1-u at 1; ds/du=-(1-u^2)/u^2
val=lambda f:next(i for i in range(f.degree()+1) if f[i]!=0)
mk=lambda f,a,m:fmpq_poly([f[i] for i in range(a,min(m+a,f.degree()+1))])
def iser(f,m):
    b=[f[i] for i in range(min(m,f.degree()+1))];i0=1/b[0];o=[]
    for k in range(m):o.append(((1 if k==0 else 0)-sum((b[j]*o[k-j] for j in range(1,min(len(b),k+1))),fmpq(0)))*i0)
    return fmpq_poly(o)
def ser(a,b,m):
    s=fmpq_poly([1,-1]) if at else X;a,b=a(s),b(s);va,vb=val(a),val(b);return va-vb,mk(mk(a,va,m)*iser(mk(b,vb,m),m),0,m)
E={k:ser(pq(a)*J[0],pq(b)*J[1],MBIG+8) for k,(a,b) in M.items()};E={k:(v+1,f) for k,(v,f) in E.items()};SH=max(0,max(-v for v,_ in E.values()))
A={k:mk(f*fmpq_poly([0]*(v+SH)+[1]),0,MM_) for k,(v,f) in E.items()}
tr=lambda f:mk(f,0,MM_);pw=lambda k:fmpq_poly([0]*k+[1])
def Dv(v,S):
    o=[(X*f.derivative()-S*f)*pw(SH) if f!=0 else fmpq_poly([]) for f in v]
    for (i,j),q in A.items():
        if v[i]!=0:o[j]+=v[i]*q
    return [tr(f) for f in o]
def ech(rows):
    rows=[r for r in rows if any(f!=0 for f in r)];out=[]
    while rows:
        best=None
        for a,r in enumerate(rows):
            for j in range(n):
                if r[j]!=0:
                    v=val(r[j]);h=r[j][v].q.bit_length()+abs(int(r[j][v].p)).bit_length()
                    if best is None or (v,h)<best[:2]:best=(v,h,a,j)
        v,_,a,j=best;r=rows.pop(a);ui=iser(mk(r[j],v,MM_),MM_);r=[tr(f*ui) if f!=0 else f for f in r];out.append((v,j,r));new=[]
        for t in rows:
            if t[j]!=0:c=mk(t[j],v,MM_);t=[tr(t[k]-c*r[k]) if r[k]!=0 else t[k] for k in range(n)]
            if any(f!=0 for f in t):new.append(t)
        rows=new
    return out
B=[[fmpq_poly([int(i==j)]) for j in range(n)] for i in range(n)];S=0;hist=[]
for it in range(10):
    e=ech([[f*pw(SH) for f in v] for v in B]+[Dv(v,S) for v in B]);assert len(e)==n;S+=SH;hist.append(sum(v for v,_,_ in e)-n*S);mn=min(v for v,_,_ in e);S-=mn
    # low truncation: a lattice basis is determined modulo x^(large)
    B=[[mk(f,mn,MM_) for f in r] for _,_,r in e];print('step',it,hist[-1],round(time.time()-t0),'s',flush=True)
    if len(hist)>1 and hist[-1]==hist[-2]:break
# keep only Laurent polynomials: cut each row at the order where the lattice does not change
CUT=S+7;Bc=[[mk(f,0,CUT) for f in r] for r in B]
MM_=MBIG;A={k:mk(f*fmpq_poly([0]*(v+SH)+[1]),0,MM_) for k,(v,f) in E.items()}
FM=lambda f:fmpq_mat(n,n,[f(i,j) for i in range(n) for j in range(n)])
Bk=[FM(lambda i,j:Bc[i][j][k] if Bc[i][j].degree()>=k else fmpq(0)) for k in range(CUT)]
O=fmpq_mat(n,n)
# invert B over Laurent series via echelon-free trick: B = x^? ... use Hermite: solve R row by row using leading pivots
e=ech(Bc);L_=[r for _,_,r in e];Bc=[[mk(f,0,MM_) for f in r] for r in L_]
def coords(w,shift):
    """w (list of polys, truncated) = x^shift * sum c_a L_a"""
    w=list(w);c=[]
    for v,j,r in e:
        f=w[j]
        if f==0:c.append(fmpq_poly([]));continue
        assert val(f)>=v+shift,('pole',val(f),v,shift);q=mk(f,v,MM_-v);w=[tr(w[k]-q*r[k]) if r[k]!=0 else w[k] for k in range(n)];c.append(mk(q,shift,KM))
    return c
Rr=[coords(Dv(v,S),SH) for v in Bc]
ds=pq
sx=((1-X)*(1-X),X)                     # s=(1-u)^2/u
def add(p,q):return p[0]*q[1]+q[0]*p[1],p[1]*q[1]
def mu_(p,q):return p[0]*q[0],p[1]*q[1]
si=(sx[1],sx[0]);one=fmpq_poly([1]);sg=((1-X*X),X)
al=mu_(add((fmpq_poly([-5]),fmpq_poly([9])),mu_((fmpq_poly([4]),fmpq_poly([3])),si)),si)
be=mu_(mu_(mu_(add((one,one),mu_((fmpq_poly([-2]),one),si)),mu_(sg,si)),(one,fmpq_poly([3]))),si)
RO=[]
for fac in (al,be):
    w={}
    for j,(a_,b_) in G.items():
        q_=mu_(mu_(fac,(pq(a_),pq(b_))),J);v,f=ser(q_[0],q_[1],MBIG+8);w[j]=(v+1,f)
    RO.append(w)
SR=max(0,max(-v-S for w in RO for v,_ in w.values()));SR=max(-v for w in RO for v,_ in w.values())
def rocoords(w,sh):       # x^(sh) r = sum c_a L_a (rows L_a carry x^-S); sh large enough
    vec=[mk(w[j][1]*pw(w[j][0]+sh-S),0,MM_) if j in w else fmpq_poly([]) for j in range(n)];return coords(vec,0)
sh=SR+S+max(v for v,_,_ in e)
RC=[rocoords(w,sh) for w in RO]
Rk=[FM(lambda i,j:Rr[i][j][k] if Rr[i][j].degree()>=k else fmpq(0)) for k in range(KM)]
print('simple pole, residue exact; lattice determinant',hist,'S',S,round(time.time()-t0),'s',flush=True)
def null(Mx):   # left nullspace rows v: v*Mx=0
    m=Mx.nrows();N_=fmpq_mat(m,2*m,sum([[Mx[i,j] if False else Mx[i,j] for j in range(m)]+[fmpq(int(i==k)) for k in range(m)] for i in range(m)],[]));H,_=N_.rref();return [[H[i,m+j] for j in range(m)] for i in range(m) if all(H[i,j]==0 for j in range(m))]
I_=FM(lambda i,j:fmpq(int(i==j)));T=[];ev=[]
for h in range(-40,41):
    Q=Rk[0]-I_*fmpq(h,2)
    if Q.rank()==n:continue
    QQ=Q
    while (QQ*Q).rank()<QQ.rank():QQ=QQ*Q
    v=null(QQ);T+=v;ev+=[fmpq(h,2)]*len(v)
assert len(T)==n;Tm=fmpq_mat(n,n,sum(T,[]));Ti=Tm.inv();Rk=[Tm*r*Ti for r in Rk]
print('exponents',{str(a):ev.count(a) for a in sorted(set(ev),key=lambda z:float(z.p)/float(z.q))},round(time.time()-t0),'s',flush=True)
# x P' + P R = Lam(x) P , P0=1, Lam(x)=R0+sum N_k x^k, N_k resonant (e_i-e_j=k)
ALLR=Rk;KF=KM;mx0=int(max(ev)-min(ev));KM=max(mx0+1,min(KM,14));Pk=[I_];Nk=[Rk[0]];R0=Rk[0];nil=R0-FM(lambda i,j:ev[i] if i==j else fmpq(0));mxd=int(max(ev)-min(ev))
assert all(nil[i,j]==0 for i in range(n) for j in range(n) if ev[i]!=ev[j])
for k in range(1,KM):
    rhs=O
    for a in range(k):
        rhs=rhs-Pk[a]*Rk[k-a]
        if a:rhs=rhs+Nk[k-a]*Pk[a]
    # k P + P R0 - R0 P = rhs + N_k ; entry (i,j): (k+e_j-e_i) P + P nil - nil P = rhs+N
    N=FM(lambda i,j:-rhs[i,j] if ev[i]-ev[j]==k else fmpq(0));y=rhs+N;P=O
    f=lambda m:FM(lambda i,j:m[i,j]/(k+ev[j]-ev[i]) if ev[i]-ev[j]!=k else fmpq(0))
    cur=f(y)
    for _ in range(80):
        P=P+cur;cur=f(nil*cur-cur*nil)
        if cur==O:break
    else:raise SystemExit('no convergence')
    Pk.append(P);Nk.append(N)
res=O+nil
for k in range(1,KM):res=res+Nk[k]
q=res;m=1
while q!=O:q=q*res;m+=1
print('normal form: resonant orders',[k for k in range(1,KM) if Nk[k]!=O],'largest exponent difference',mxd,'Lam nilpotent of order',m,round(time.time()-t0),'s')
hb=lambda ms:max(max(abs(int(z.p)).bit_length(),int(z.q).bit_length()) for mm in ms for z in mm.entries())
S_=[Tm*fmpq_mat(n,n,[Bc[i][j][k] if Bc[i][j].degree()>=k else fmpq(0) for i in range(n) for j in range(n)]) for k in range(CUT)]
print('bits: T B',hb(S_),'P_1..P_%d'%(KM-1),[hb([z]) for z in Pk[1:]],'Lam',hb([res]))
s2=lambda ms:[[str(z) for z in mm.entries()] for mm in ms]
pickle.dump(dict(at=at,S=S,ev=[str(z) for z in ev],TB=s2(S_),P=s2(Pk),Lam=s2([res])[0],R=s2(ALLR),N=s2(Nk),T=s2([Tm])[0],Ti=s2([Ti])[0],CUT=CUT,sh=sh,RC=[[[str(f[k]) if f.degree()>=k else '0' for k in range(KF)] for f in z] for z in RC]),open('ends_%d%s.pkl'%(at,'' if len(sys.argv)<3 else 'L'),'wb'))
