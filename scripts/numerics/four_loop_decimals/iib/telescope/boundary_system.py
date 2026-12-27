"""The 54-component system over Q(u), with exact checks. Writes sys54.pkl."""
import sys; sys.dont_write_bytecode=True
from exact_forms import *
import pickle, math, time
from fractions import Fraction
Z=Fr(0);I1=Fr(1);NS=9;NP=14;NI=14
def pr(x):
    c=lambda z:cx.from_dict(z)
    return Fr(eval(x[0].replace('^','**'),{'u':u_,'t':t_})+ZERO,eval(x[1].replace('^','**'),{'u':u_,'t':t_})+ZERO)
raw=pickle.load(open('cert40.pkl','rb'));keys=[k for k in raw if k!='I']
cert={k:tuple({l:pr(x) for l,x in y.items()} for y in v) for k,v in raw.items()}
def tco(P):
    """coefficients in t, polynomials in u"""
    o={}
    for (i,j),c in P.to_dict().items():o.setdefault(j,{})[i,0]=c
    n=max(o) if o else 0
    return [Fr(cx.from_dict(o[j])) if j in o else Z for j in range(n+1)]
def shift(c):
    c=list(c)
    for i in range(len(c)-1):
        for k in range(len(c)-2,i-1,-1):c[k]=c[k]+s*c[k+1]
    return c
def divser(a,b,N):
    i0=b[0].inv();o=[]
    for k in range(N):
        x=a[k]
        for j in range(1,k+1):
            if b[j] and o[k-j]:x=x-b[j]*o[k-j]
        o.append(x*i0)
    return o
pad=lambda a,N:(a+[Z]*N)[:N]
def shiftser(r,N):
    n,d=shift(tco(r.n)),shift(tco(r.d));v=next(i for i,x in enumerate(d) if x);return -v,divser(pad(n,N),pad(d[v:],N),N)
def infser(r,N):
    n,d=tco(r.n),tco(r.d);return len(d)-len(n),divser(pad(n[::-1],N),pad(d[::-1],N),N)
def mul(a,b,N):
    o=[Z]*N
    for i in range(N):
        if a[i]:
            for j in range(N-i):
                if b[j]:o[i+j]=o[i+j]+a[i]*b[j]
    return o
def sqrtser(a,r0,N):
    o=[r0];i2=(2*r0).inv()
    for k in range(1,N):o.append((a[k]-sum((o[j]*o[k-j] for j in range(1,k)),Z))*i2)
    return o
integ=lambda a,c0,N:[c0]+[a[k-1]*Fr(1,k) for k in range(1,N)]
def local_s():
    zz=lambda:[Z]*NP;U_=[[zz() for _ in range(NS)] for _ in range(16)];V=[[zz() for _ in range(NS)] for _ in range(16)]
    sig=sqrtser(pad([s*(s+4),2*s+4,I1],NS),sg,NS);isg=divser(pad([I1],NS),sig,NS);l1=integ(isg,Z,NS);U_[0][0][0]=I1
    for k in range(NS):U_[1][k][0]=sig[k];U_[2][k][0]=l1[k]
    U_[2][0][7]=I1;sl0=mul(sig,l1,NS)
    for k in range(NS):U_[3][k][0]=sl0[k];U_[3][k][7]=sig[k]
    AA={};res={}
    for i in range(4,10):
        for j,r in A[i].items():
            v,c=shiftser(r,NS+1);assert v>=-1;AA[i,j]=[Z]*(v+1)+c
            if AA[i,j][0]:res[i,j]=AA[i,j][0]
    r=[res.get((i,4),Z) for i in range(4,10)];l=[res.get((4,j),Z)/res[4,4] for j in range(10)]
    for i in range(4,10):
        for j in range(10):assert res.get((i,j),Z)==r[i-4]*l[j]
    lv=lambda y:[sum((l[4+i]*y[i][a] for i in range(6)),Z) for a in range(NP)]
    assert sum((l[4+i]*r[i] for i in range(6)),Z)==fr(2)
    for i,a in ((5,1),(6,2),(7,3),(8,4),(9,5)):U_[i][0][a]=I1
    x1=zz()
    for j in (0,1,5,6,7,8,9):
        for a in range(NP):x1[a]=x1[a]-l[j]*U_[j][0][a]
    U_[4][0]=x1
    for k in range(1,NS):
        S_=[zz() for _ in range(6)];T=[zz() for _ in range(6)]
        for (i,j),c in AA.items():
            for m in range(k+1):
                if not c[m] or (m==0 and j>=4):continue
                for a in range(NP):
                    x=U_[j][k-m][a]
                    if x:S_[i-4][a]=S_[i-4][a]+c[m]*x
                    x=V[j][k-m][a]
                    if x:T[i-4][a]=T[i-4][a]+c[m]*x
        if k!=2:
            def f(y):
                q=lv(y);return [[y[i][a]*Fr(1,k)+r[i]*q[a]*Fr(1,k*(k-2)) for a in range(NP)] for i in range(6)]
            v_=f(T);w_=f([[(S_[i][a]-v_[i][a]) for a in range(NP)] for i in range(6)])
        else:
            assert not any(any(x) for x in T);c=[x*h for x in lv(S_)];v_=[[r[i]*c[a] for a in range(NP)] for i in range(6)]
            y=[[S_[i][a]-v_[i][a] for a in range(NP)] for i in range(6)];hh=[-y[0][a]*h for a in range(NP)];hh[6]=hh[6]+1;hh=[x/r[0] for x in hh]
            w_=[[y[i][a]*h+hh[a]*r[i] for a in range(NP)] for i in range(6)]
        for i in range(6):U_[4+i][k],V[4+i][k]=w_[i],v_[i]
    for i in range(6):
        for W in (U_,V):
            for k in range(NS):
                o=zz()
                for m in range(k+1):
                    w=W[4+i][k-m]
                    for a in range(7):
                        if w[a]:o[a]=o[a]+w[a]*sl0[m];o[a+7]=o[a+7]+w[a]*sig[m]
                W[10+i][k]=o
    return U_,V
def local_inf():
    """as in tele7: expansions of the averages at t=oo from the generating polynomials in al"""
    from flint import fmpz_poly
    K=NI;X_=fmpz_poly([0,1]);ph=[fmpz_poly([1])]
    for k in range(1,K+1):ph.append((X_-1)*sum((ph[i]*ph[k-1-i] for i in range(k)),fmpz_poly([0]))-X_*ph[k-1])
    d=[2-ph[0]]+[-ph[k]-X_*ph[k-1] for k in range(1,K+1)];X=[]
    for k in range(K+1):X.append(sum((ph[i]*ph[k-i] for i in range(k+1)),fmpz_poly([0]))-sum((X[i]*d[k-i] for i in range(k)),fmpz_poly([0])))
    cat=[1]
    for j in range(2*K+6):cat.append(cat[-1]*2*(2*j+1)//(j+2))
    mu=[sum((s**(m-j)*((-1)**j*math.comb(m,2*j)*cat[j]) for j in range(m//2+1)),Z) for m in range(2*K+6)]
    av=lambda Q,q=0:sum((mu[i+q]*int(Q[i]) for i in range(Q.degree()+1)),Z);avi=lambda Q:sum((mu[i-1]*int(Q[i]) for i in range(1,Q.degree()+1)),Z)+al*int(Q[0])
    f={};N=NI;f[4]=[Z,Z]+[av(q) for q in ph[:N-2]];f[5]=[Z,Z,Z]+[av(q) for q in X[:N-3]];x3=[Z,Z]+[av(q,1) for q in ph[:N-2]];x3[1]=x3[1]+1;x3[2]=x3[2]-s;f[6]=x3
    f[7]=[Z,Z]+[avi(q) for q in ph[:N-2]];g=sqrtser(pad([I1,Fr(4)],N),I1,N);f[0]=pad([Z,I1],N);f[1]=g
    dl=divser(pad([I1],N),g,N);l0=[Z]+[(dl[k]-(1 if k==0 else 0))*Fr(-1,k) for k in range(1,N)];f[2]=[Z]+l0[:N-1];f[3]=mul(g,l0,N)
    for i in (4,5,6,7):                              # exact check: these series satisfy the t-system
        for n in range(N-3):
            tot=-(-(n-1))*f[i][n]
            for j,r in A[i].items():
                v,c=infser(r,N+4)
                for m in range(N+4):
                    k=n-(v-1+m)
                    if k<0:break
                    if c[m]:
                        if j in f and k<len(f[j]):tot=tot+c[m]*f[j][k]
                        else:raise Exception('order %d %d'%(i,j))
            assert not tot,('series at infinity',i,n)
    for i in (8,9):
        ser={j:infser(r,N+4) for j,r in A[i].items()};y=[Z,Z,Z];f[i]=y
        for n in range(3,N):
            tot=Z;a0=Z
            for j,(v,c) in ser.items():
                for m in range(N+4):
                    k=(n-1)-(v-1+m)+1
                    if k<0:break
                    if j==i and k==n:a0=a0+c[m];continue
                    if j==i and k>n:assert not c[m];continue
                    if k<len(f[j]):tot=tot+c[m]*f[j][k]
                    else:assert not c[m]
            y.append(tot/(-(n-1)-a0))
    for i in range(6):
        full=[Z]*(N+1)
        for a in range(N):
            for b in range(N):
                if a+b<N+1 and f[4+i][a] and f[3][b]:full[a+b]=full[a+b]+f[4+i][a]*f[3][b]
        f[10+i]=full[1:];assert not full[0]
    return f
if __name__=='__main__':
    t0=time.time();U_,V=local_s();f=local_inf();print('local series exact',round(time.time()-t0),'s',flush=True)
    cache={}
    def fun(c,k):
        if (c,k) in cache:return cache[c,k]
        r=mon(k);v,co=shiftser(r,NS);a=[Z]*NP;assert -v<NS
        for m in range(NS):
            j=-(v+m)
            if 0<=j<NS and co[m]:
                for q in range(NP):
                    if U_[c][j][q]:a[q]=a[q]-co[m]*U_[c][j][q]
        v,co=infser(r,NI);x=Z
        for m in range(NI):
            j=-(v+m)+1
            if 0<=j<NI:x=x+co[m]*f[c][j]
            elif j>=NI:assert not co[m]
        cache[c,k]=a,x;return a,x
    def bnd(g,edge):
        """boundary values of the certificate g and of the moving end point"""
        o=[Z]*NP
        for (c,k),x in g.items():
            a,y=fun(c,k)
            for q in range(NP):
                if a[q]:o[q]=o[q]+x*a[q]
            o[0]=o[0]+x*y
        for (c,k),x in edge.items():
            a,_=fun(c,k)
            for q in range(NP):
                if a[q]:o[q]=o[q]+x*a[q]
        return o
    # diagonal block
    tot={}
    for i in range(4,10):
        for src in (A,B):
            for j,x in src[i].items():tot[i,j]=tot.get((i,j),Z)+x
    def order(i,n):
        o=[Z]*NP;lg=[Z]*NP
        for (ii,j),x in tot.items():
            if ii!=i or not x:continue
            v,c=shiftser(x,NS)
            for m in range(NS):
                k=n-(v+m)
                if 0<=k<NS and c[m]:
                    for a in range(NP):o[a]=o[a]+c[m]*U_[j][k][a];lg[a]=lg[a]+c[m]*V[j][k][a]
        return o,lg
    DD=[[Z]*14 for _ in range(14)]
    for a,i,n in ((1,5,0),(2,6,0),(3,7,0),(4,8,0),(5,9,0),(6,4,2)):
        o,lg=order(i,n);assert n or not any(lg);assert not any(o[7:])
        for q in range(7):DD[a][q]=o[q];DD[7+a][7+q]=o[q]
        DD[7+a][a]=1/sg
    DD[7][0]=1/sg
    for i,n in ((4,-1),(5,-1),(9,-1),(4,-2)):assert not any(order(i,n)[0])
    B40={k:bnd(cert[k][1],{k:I1}) for k in keys};BI=bnd(cert['I'][1],{})
    print('boundary terms of the 40 forms exact',round(time.time()-t0),'s',flush=True)
    # 15 forms: w' + w C = c w
    import ratrec;from flint import nmod_poly
    lp=lambda n,d:ratrec.liftpair(nmod_poly(n,ratrec.p),nmod_poly(d,ratrec.p))[:2]
    def pol(c):
        r=Z;v=I1
        for a in c:r=r+fr(a)*v;v=v*u
        return r
    W=[]
    for x in pickle.load(open('w_a.pkl','rb'))[1]:
        W.append({k:(lambda z:pol(z[0])/pol(z[1]))(lp(n,d)) for k,(n,d) in x.items()})
    M29,G29=pickle.load(open('sys29_a.pkl','rb'));M29={k:pol(n)/pol(d) for k,(n,d) in M29.items()};G29={k:pol(n)/pol(d) for k,(n,d) in G29.items()}
    for i,w in enumerate(W):
        v={k:ds(x) for k,x in w.items()}
        for k,x in w.items():
            for l,y in cert[k][0].items():v[l]=v.get(l,Z)+x*y
        for j in range(15):
            if (i,j) in M29:
                for l,y in W[j].items():v[l]=v.get(l,Z)-M29[i,j]*y
        assert not any(v.values()),('15-module',i)
        o=[Z]*14
        for k,x in w.items():
            for q in range(14):o[q]=o[q]+x*B40[k][q]
        for q in range(14):assert o[q]==M29.get((i,15+q),Z),('boundary',i,q)
    for a in range(14):
        for q in range(14):assert DD[a][q]==M29.get((15+a,15+q),Z),('diagonal',a,q)
        assert not any((15+a,j) in M29 for j in range(15))
    v=dict(cert['I'][0])
    for j in range(15):
        if j in G29:
            for l,y in W[j].items():v[l]=v.get(l,Z)-G29[j]*y
    assert not any(v.values()) and all(BI[q]==G29.get(15+q,Z) for q in range(14))
    print('the 29-system and its read-out are exact over Q(u):',len(M29),'+',len(G29),'entries',round(time.time()-t0),'s')
    M54={}
    ix={k:i for i,k in enumerate(keys)}
    for k in keys:
        for l,x in cert[k][0].items():M54[ix[k],ix[l]]=x
        for q in range(14):
            if B40[k][q]:M54[ix[k],40+q]=B40[k][q]
    for a in range(14):
        for q in range(14):
            if DD[a][q]:M54[40+a,40+q]=DD[a][q]
    G54={ix[l]:x for l,x in cert['I'][0].items()};G54.update({40+q:x for q,x in enumerate(BI) if x})
    def info(nm,xs):
        D={};dg=0;mx=0
        for x in xs:
            for g,e in x.d.factor()[1]:D[str(g)]=max(D.get(str(g),0),e)
            dg=max(dg,x.n.degrees()[0],x.d.degrees()[0]);mx=max([mx]+[abs(int(c)) for c in x.n.coeffs()+x.d.coeffs()])
        print(nm,'entries',len(xs),'degree',dg,'largest integer',mx,'denominators',D)
    info('M29',list(M29.values()));info('G29',list(G29.values()));info('M54',list(M54.values()));info('G54',list(G54.values()))
    pickle.dump((keys,{k:(str(x.n),str(x.d)) for k,x in M54.items()},{k:(str(x.n),str(x.d)) for k,x in G54.items()}),open('sys54.pkl','wb'))
