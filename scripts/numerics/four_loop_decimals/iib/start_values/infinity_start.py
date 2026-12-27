"""Values from the expansion at infinity (library)."""
import sys;sys.dont_write_bytecode=True
import pickle, sympy as sp, time, math
from flint import arb,arb_mat,fmpz,ctx
T=pickle.load(open('sys10.pkl','rb'));S,U,al=sp.symbols('s t al');iq=sp.symbols('iq');n=10
fn=lambda e:sp.lambdify((S,al,iq),e,'math')
def cf(e):
    e=sp.together(e);nu,de=sp.fraction(e);
    def poly(P):
        P=sp.Poly(sp.expand(P),S,al,iq);L=math.lcm(*[int(sp.Rational(c).q) for c in P.coeffs()]) if P.coeffs() else 1
        return [(i,j,k,int(sp.Rational(c)*L)) for (i,j,k),c in P.terms()],L
    return poly(nu),poly(de)
def ev(c,s,a,q):
    def pe(p):
        r=arb(0)
        for i,j,k,x in p[0]:r+=s**i*a**j*q**k*x
        return r/p[1]
    return (pe(c[0])/pe(c[1])).mid()
SP=lambda M:[(i,j,cf(M[i,j])) for i in range(n) for j in range(n) if M[i,j]!=0]
RT={k:SP(T['R'][k]) for k in T['R']};L0=SP(T['L0']);L1=SP(T['L1'])
RHO=[]
for i,(P,de) in enumerate(T['rho']):
    if P.is_zero:continue
    # common denominator t(t+4)^2(s+t+4)
    ex=sp.cancel(sp.together(P.as_expr()/de*U*(U+4)**2*(S+U+4)));Q=sp.Poly(sp.expand(ex*(S+4)**2),U)
    RHO.append((i,[cf(sp.factor(Q.nth(k))/(S+4)**2) for k in range(Q.degree()+1)]))
def lin(a,b):return sum((x*y for x,y in zip(a,b)),arb(0)).mid()
class Node:
    def __init__(N,s,prec):
        ctx.prec=prec;N.s=s=arb(s).mid();q=(s*(s+4)).sqrt();N.al=a=(2/(s+q)).mid();N.iq=(1/q).mid()
        N.R={k:[(i,j,ev(c,s,a,N.iq)) for i,j,c in v] for k,v in RT.items()}
        N.L0=[(j,ev(c,s,a,N.iq)) for i,j,c in L0];N.L1=[(j,ev(c,s,a,N.iq)) for i,j,c in L1]
        N.rho=[(i,[ev(c,s,a,N.iq) for c in v]) for i,v in RHO]
        N.pt={'0':arb(0),'4':arb(-4),'q':-s-4,'s':s};N.ops=0
    # ---- series at infinity
    def moments(N,K):
        s=N.s;cat=[1]
        for j in range(K+3):cat.append(cat[-1]*2*(2*j+1)//(j+2))
        return [sum((s**(m-j)*((-1)**j*math.comb(m,2*j)*cat[j]) for j in range(m//2+1)),arb(0)) for m in range(K+2)]
    def initial(N,K=6):
        from flint import fmpz_poly
        A=fmpz_poly([0,1]);ph=[fmpz_poly([1])]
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
        mu=N.moments(2*K+4);av=lambda P,h=0:sum((mu[i+h]*P[i] for i in range(P.degree()+1)),arb(0))
        avi=lambda P:sum((mu[i-1]*P[i] for i in range(1,P.degree()+1)),arb(0))+N.al*P[0]
        x1=[arb(0)]+[av(p) for p in ph];x2=[arb(0),arb(0)]+[av(p) for p in X];x3=[arb(0)]+[av(p,1) for p in ph];x3[0]+=1;x3[1]-=N.s
        y1=[arb(0)]+[avi(p) for p in ph];return x1,x2,x3,y1
    def infinity(N,z1,K):
        """coefficients of X (x2 as is), E replaced by E1=E-g*L, L=ln t"""
        s=N.s;x1,x2,x3,y1=N.initial();R={k:list(v) for k,v in N.R.items()};R['0'].append((3,2,arb(-1)))
        lam=[arb(1),8-2*s,(s+4)**2];X=[];SS={k:[arb(0)]*n for k in R};ql=[arb(0),arb(0)]
        # unknown Y_n = X_n with component 5 = x2_{n+1}
        base=[[arb(0)]*n for _ in range(n)]
        for k,v in R.items():
            for i,j,c in v:
                if i!=5 and j!=5:base[i][j]+=c
                if i==5 and j!=5:base[5][j]+=N.pt[k]*c
        for j,c in N.L0:
            if j!=5:base[5][j]+=c
        for j,c in N.L1:
            if j!=5:base[5][j]-=c*lam[1]
        r55=sum((c for v in R.values() for i,j,c in v if i==5 and j==5),arb(0))+[c for j,c in N.L1 if j==5][0];base[5][5]=r55+1;base[6][5]+=1
        out=[];prev=[arb(0)]*n;x2n=arb(0)
        for m in range(K):
            # S_p,m = p S_p,m-1 + X_m ; known parts use x2_m
            kn={k:[N.pt[k]*a for a in SS[k]] for k in R}
            for k in R:kn[k][5]+=x2n
            rhs=[arb(0)]*n
            for k,v in R.items():
                for i,j,c in v:
                    if i==5:rhs[5]+=c*N.pt[k]*kn[k][j]
                    else:rhs[i]+=c*kn[k][j]
            # lambda part, order m+1: ql_{m+1}=L1 X_{m+1}+L0 X_m -lam1 ql_m-lam2 ql_{m-1}; ql_m=L1X_m+L0X_{m-1}-lam1 ql_{m-1}-lam2 ql_{m-2}
            qk=sum((c*prev[j] for j,c in N.L0),arb(0))-lam[1]*ql[0]-lam[2]*ql[1]+[c for j,c in N.L1 if j==5][0]*x2n
            rhs[5]+=[c for j,c in N.L0 if j==5][0]*x2n-lam[1]*qk-lam[2]*ql[0]
            if m<=4:
                Y=[arb(1 if m==0 else 0),arb(1 if m==1 else 0),None,None,x1[m],x2[m+1],x3[m],y1[m],None,None]
                gg=[1,2,-2,4,-10,28];Y[2]=arb(gg[m])
                order=[3,8,9]
                for i in order:
                    d=base[i][i]+m
                    if (i==3 and m==0) or (i in(8,9) and m<=1):Y[i]=arb(0);continue
                    Y[i]=-(rhs[i]+sum((base[i][j]*Y[j] for j in range(n) if j!=i and Y[j] is not None),arb(0)))/d
            else:
                G=arb_mat([[base[i][j]+(m if i==j else 0) for j in range(n)] for i in range(n)]).mid();Y=[-x for x in rhs]
                Y=G.solve(arb_mat([[y.mid()] for y in Y]),nonstop=True);Y=[Y[i,0].mid() for i in range(n)]
                if m==5:N.chk=max((abs(a-b)/(1+abs(b))) for a,b in ((Y[4],x1[5]),(Y[5],x2[6]),(Y[6],x3[5]),(Y[7],y1[5])))
            Xm=list(Y);Xm[5]=x2n
            qlm=qk+sum((c*Y[j] for j,c in N.L1 if j!=5),arb(0));ql=[qlm.mid(),ql[0]]
            for k in R:SS[k]=[(a+(Y[j] if j!=5 else 0)).mid() for j,a in enumerate(kn[k])]
            x2n=Y[5].mid();prev=Xm;X.append([x.mid() for x in Xm])
        return X
    def rhopoly(N,X,tc,rh,inf=False):
        """series of rho from the series of X. finite: variable w, t=tc+rh*w ; inf: variable z"""
        K=len(X);out=[arb(0)]*K
        if not inf:
            for i,c in N.rho:
                # shift polynomial
                p=list(c);d=len(p)
                for a in range(d-1):
                    for b in range(d-2,a-1,-1):p[b]+=tc*p[b+1]
                r=arb(1)
                for a in range(d):p[a]=(p[a]*r).mid();r*=rh
                for k in range(K):
                    x=arb(0)
                    for a in range(min(d,k+1)):x+=p[a]*X[k-a][i]
                    out[k]+=x
            for f in (tc,tc+4,tc+4,tc+N.s+4):
                pr=arb(0);h=rh/f;e=1/f
                for k in range(K):pr=(out[k]*e-h*pr).mid();out[k]=pr
            return out
        # t^d/(t(t+4)^2(t+s+4)) = z^(4-d)/((1+4z)^2(1+(s+4)z))
        for i,c in N.rho:
            for d,a in enumerate(c):
                for k in range(K):
                    j=k-4+d
                    if 0<=j<K:out[k]+=a*X[j][i]
                    # d>4: j=k+(d-4) shift down
        # negative powers must cancel
        neg=[arb(0)]*3
        for i,c in N.rho:
            for d,a in enumerate(c):
                for k in range(-3,0):
                    j=k-4+d
                    if j>=0:neg[k]+=a*X[j][i]
        N.neg=max(abs(x) for x in neg);
        for f in (arb(4),arb(4),N.s+4):
            pr=arb(0)
            for k in range(K):pr=(out[k]-f*pr).mid();out[k]=pr
        return out[:K-4]
    # ---- Taylor panel at tc, scale rh
    def taylor(N,x0,tc,rh,K):
        s=N.s;D={k:1/(tc-p) for k,p in N.pt.items()};q={k:[arb(0)]*n for k in D};R=N.R
        l0=tc*tc+(8-2*s)*tc+(s+4)**2;l1=(2*tc+8-2*s)*rh;l2=rh*rh;ql=[arb(0),arb(0)]
        c0=[(j,c) for j,c in N.L0];c1={j:c for j,c in N.L1};A0=[(j,c+tc*c1.get(j,0)) for j,c in c0];A1=[(j,c*rh) for j,c in N.L1]
        X=[list(x0)];x=X[0];xp=[arb(0)]*n
        for k in range(K-1):
            y=[arb(0)]*n
            for nm in D:
                h=rh;v=q[nm];d=D[nm];w=[((a-h*b)*d).mid() for a,b in zip(x,v)];q[nm]=w
                for i,j,c in R[nm]:y[i]+=c*w[j]
            qn=((sum((c*x[j] for j,c in A0),arb(0))+sum((c*xp[j] for j,c in A1),arb(0))-l1*ql[0]-l2*ql[1])/l0).mid();ql=[qn,ql[0]]
            y[5]+=qn;y[6]+=x[5];xp=x;x=[(a*rh/(k+1)).mid() for a in y];X.append(x)
        return X
    # ---- Frobenius at t=s. X = sum d^k (u_k + ln(d) v_k), d=rh*w; columns of initial vectors
    def frob(N,x0,h2,rh,K):
        s=N.s;R=N.R;tc=s;D={k:1/(tc-p) for k,p in N.pt.items() if k!='s'}
        l0=tc*tc+(8-2*s)*tc+(s+4)**2;l1=(2*tc+8-2*s)*rh;l2=rh*rh
        c0=[(j,c) for j,c in N.L0];c1={j:c for j,c in N.L1};A0=[(j,c+tc*c1.get(j,0)) for j,c in c0];A1=[(j,c*rh) for j,c in N.L1]
        Rs=R['s'];rv=[arb(0)]*n
        for i,j,c in Rs:
            if j==4:rv[i]+=c       # column of x1: r * ell_4, ell_4=1
        el=[arb(0)]*n
        for i,j,c in Rs:
            if i==6:el[j]=c        # row 6: r_6=1
        res=[]
        def run(U0,force,src):
            pass
        q=[{k:[arb(0)]*n for k in D} for _ in (0,1)];ql=[[arb(0),arb(0)] for _ in (0,1)];XX=[[list(x0)],[[arb(0)]*n]];xp=[[arb(0)]*n]*2
        for k in range(1,K):
            ys=[]
            for a in (0,1):
                x=XX[a][-1];y=[arb(0)]*n
                for nm in D:
                    w=[((u-rh*b)*D[nm]).mid() for u,b in zip(x,q[a][nm])];q[a][nm]=w
                    for i,j,c in R[nm]:y[i]+=c*w[j]
                qn=((sum((c*x[j] for j,c in A0),arb(0))+sum((c*xp[a][j] for j,c in A1),arb(0))-l1*ql[a][0]-l2*ql[a][1])/l0).mid();ql[a]=[qn,ql[a][0]]
                y[5]+=qn;y[6]+=x[5];xp[a]=x;ys.append([(t*rh) for t in y])
            def inv(y):
                f=lin(el,y)/(k*(k-2));return [((a+0)/k+b*f).mid() for a,b in zip(y,rv)]
            if k!=2:
                v=inv(ys[1]);u=inv([a-b for a,b in zip(ys[0],v)])
            else:
                c=lin(el,ys[0])/2;v=[(c*r).mid() for r in rv];u=[((a-b)/2).mid() for a,b in zip(ys[0],v)]
                # particular solution of (2-Rs)u=y-v : ell(y-v)=0 -> u=(y-v)/2 ; add h2*r
                u=[(a+h2*r).mid() for a,r in zip(u,rv)]
            XX[0].append(u);XX[1].append(v)
        return XX,el,rv
def val(X,w):
    r=[arb(0)]*n
    for x in reversed(X):r=[(a*w+b).mid() for a,b in zip(r,x)]
    return r
def Rnum(X):
    """R(t)*t^2*... : numerator series pieces  R=(1/t)(-5/9+4 tau/3+E/3-2 tau E/3) handled as tau*(...)"""
def pmul(a,b,K):
    P=ctx.prec
    # Kronecker product of fixed point numbers would be used in the kernel; here arb_poly
    from flint import arb_poly
    r=arb_poly(a)*arb_poly(b);return [r[i].mid() for i in range(K)]
def node(s,dig,verb=False,guard=None,xk=None):
    ls=float(arb(s).log().mid());B=int(dig*3.3219)+20
    l2=abs(ls)*1.4427
    prec=B+80+int(guard if guard is not None else (5.2 if ls>0 else 3.2)*l2)
    N=Node(s,prec);s=N.s;K=B+12+int(xk if xk is not None else 1.45*l2)
    # infinity panel: |z|<=z1=1/(2.0 (s+4))
    t1=(2*(s+4)).mid();z1=(1/t1).mid();Xi=N.infinity(z1,K+8);rz=N.rhopoly(Xi,None,None,True)
    k=len(rz);tau=[x[1] for x in Xi][:k];g=[x[2] for x in Xi][:k];E1=[x[3] for x in Xi][:k]
    f9=arb(5)/9
    def Rs(E,one):   # z*(-5/9*one+4/3 z one +E/3-2/3 zE)
        c=[E[i]/3-(2*E[i-1]/3 if i else 0) for i in range(k)]
        if one:c[0]-=f9;c[1]+=arb(4)/3
        return [arb(0)]+c[:k-1]
    RA=pmul(Rs(E1,1),rz,k);RB=pmul(Rs(g,0),rz,k);L=t1.log();I=arb(0);zz=arb(1)
    for m in range(2,k):zz*=z1;I+=zz*(RA[m]/(m-1)+RB[m]*(L/(m-1)+arb(1)/(m-1)**2))
    x=val(Xi,z1);x[3]+=x[2]*L;x=[a.mid() for a in x];tot=K
    # panels: dl=t-s from t1-s down to dF
    d=(t1-s).mid();dF=min(2*float((s+1).sqrt()),float(s)/2)   # Frobenius radius min(4 sqrt(s+1), s), used at 1/2
    np_=0;w1=float(1);
    def dist(dc):  # distance of centre s+dc to singular points
        sf=float(s);return min(dc,sf+dc,math.hypot(dc+4,4*math.sqrt(sf)))
    info=[]
    while float(d)>dF*1.0000001:
        # one-sided panel: expansion at s+d, used down to half its radius
        r_=dist(float(d));d2=max(float(d)-r_/2,dF);rh=(d-arb(d2)).mid();d2=(d-rh).mid()
        X=N.taylor(x,(N.s+d).mid(),rh,K);tot+=K
        r=N.rhopoly(X,(N.s+d).mid(),rh);tau=[y[1] for y in X];E=[y[3] for y in X];tE=pmul(tau,E,K);R=[E[i]/3-2*tE[i]/3+4*tau[i]/3 for i in range(K)];R[0]-=f9;R=pmul(tau,R,K);F=pmul(R,r,K)
        I+=sum((F[m]*(-1)**m/(m+1) for m in range(K)),arb(0))*rh
        x=val(X,arb(-1));d=d2;np_+=1
    # Frobenius
    rh=(d*1).mid();ini=[];lab=[]
    el=None;XX,el,rv=N.frob([arb(0)]*n,arb(1),rh,K);cols=[(XX,arb(0))]
    free=[j for j in range(n) if j!=4]
    for j in free:
        v=[arb(0)]*n;v[j]=arb(1);v[4]=-el[j]/el[4];cols.append((N.frob(v,arb(0),rh,K)[0],None))
    ld=rh.log();MM=[]
    for XX,_ in cols:
        # variable w with t-s=rh*w, ln(t-s)-> we use ln w (scale absorbed): value at w=1
        MM.append(val(XX[0],arb(1)))
    A=arb_mat([[MM[j][i] for j in range(n)] for i in range(n)]);c=A.solve(arb_mat([[y] for y in x]));N.crad=max(float(c[i,0].rad()) for i in range(n));c=[c[i,0].mid() for i in range(n)]
    XF=[[ [sum((c[j]*cols[j][0][a][k][i] for j in range(n)),arb(0)).mid() for i in range(n)] for k in range(K)] for a in (0,1)]
    tot+=K
    ru=N.rhopoly(XF[0],s,rh);rl=N.rhopoly(XF[1],s,rh);tau=[y[1] for y in XF[0]];E=[y[3] for y in XF[0]];tE=pmul(tau,E,K);R=[E[i]/3-2*tE[i]/3+4*tau[i]/3 for i in range(K)];R[0]-=f9;R=pmul(tau,R,K)
    F=pmul(R,ru,K);FL=pmul(R,rl,K)
    I+=rh*sum((F[m]/(m+1)-FL[m]/(m+1)**2 for m in range(K)),arb(0))
    t=s;g=(1+4/t).sqrt();Es=2*g*(t.sqrt()/2).asinh();Rs_=((-f9+4/(3*t)+(1-2/t)*Es/3)/t).mid()
    if verb:print('s',s.str(6,radius=False),'panels',np_,'orders',tot,'prec',prec,'chk',N.chk.str(3,radius=False),'neg',N.neg.str(3,radius=False),'crad',N.crad,'G',I.mid().str(dig+3,radius=False),flush=True)
    return I.mid(),Rs_,tot,np_,XF,rh,c
