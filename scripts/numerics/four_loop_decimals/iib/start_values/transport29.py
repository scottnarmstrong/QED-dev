"""Taylor transport of the 29-component system (library)."""
import infinity_start as star, pickle, sys, time, math
from infinity_start import *
from flint import arb_series,arb_poly,acb_poly
prec=int(sys.argv[1]);K=int(sys.argv[2]);ctx.prec=prec
Mq,Gq=pickle.load(open('../telescope/sys29_a.pkl','rb'));keysW,W=pickle.load(open('../telescope/w_a.pkl','rb'))
import ratrec
fr=lambda c:arb(c.numerator)/arb(c.denominator)
from flint import nmod_poly
lp=lambda n,d:ratrec.liftpair(nmod_poly(n,ratrec.p),nmod_poly(d,ratrec.p))[:2]
W=[{k:tuple([fr(c) for c in z] for z in lp(n,d)) for k,(n,d) in x.items()} for x in W]
ev=lambda c,u:arb_poly(c)(u)
def start(s,dig):
    """Psi at s from one s-node"""
    rec=[];o=star.Node.rhopoly
    def rp(N,X,tc,rh,inf=False):
        rec.append((X,tc,rh,inf));return o(N,X,tc,rh,inf)
    star.Node.rhopoly=rp;G,Rr,_,_,XF,rh,c=node(s,dig);star.Node.rhopoly=o;ctx.prec=prec+60
    s=arb(s).mid();keys=sorted({k for w in W for k in w});out={k:arb(0) for k in keys};t1=(2*(s+4)).mid();L=t1.log()
    def comp(X,t,n,c):    # series of phi_c from states (t = series)
        S=lambda i:arb_series([x[i] for x in X],n)
        if c==0:return arb_series([1],n)
        if c==1:return t*S(2)
        if c==2:return S(3)/S(2)
        if c==3:return t*S(3)
        if c<10:return S(c)
        return t*S(3)*S(c-6)
    for idx,(X,tc,rh_,inf) in enumerate(rec):
        n=len(X);ctx.cap=n;w=arb_series([0,1],n)
        if inf:
            z=w;g=arb_series([x[2] for x in X],n);E1=arb_series([x[3] for x in X],n);S=lambda i:arb_series([x[i] for x in X],n)
            for (c,(kd,k,e)) in keys:
                # t*mon^{...}: mon = z^k * unit
                a={'0':arb(0),'4':arb(4),'q':s+4,'s':-s,'oo':arb(0)}[kd];un=(1/(1+a*z))**k if kd!='oo' else arb_series([1],n);v=k if kd!='oo' else -k
                # phi_c = z^vc (A0 + Lam A1)
                if c==0:vc,A0,A1=0,arb_series([1],n),None
                elif c==1:vc,A0,A1=-1,g,None
                elif c==2:vc,A0,A1=0,E1/g,arb_series([1],n)
                elif c==3:vc,A0,A1=-1,E1,g
                elif c<10:vc,A0,A1=0,S(c),None
                else:vc,A0,A1=-1,E1*S(c-6),g*S(c-6)
                for A,lg in ((A0,0),(A1,1)):
                    if A is None:continue
                    A=A*un
                    for m in range(n-1):
                        q=v+vc+m;co=A[m]             # integrand co*t^-q*Lam^lg
                        if q==1:out[c,(kd,k,e)]+=co*(-L if lg==0 else -L*L/2)
                        else:
                            r=1-q;P1=t1**r/r         # -[T^r/r] lower limit ; log: T^r(ln/r-1/r^2)
                            out[c,(kd,k,e)]-=co*(P1 if lg==0 else t1**r*(L/r-1/arb(r)**2))
            continue
        frob=idx>=len(rec)-2
        if idx==len(rec)-1:continue
        if not frob:
            t=tc+rh_*w
            for (c,(kd,k,e)) in keys:
                f=comp(X,t,n,c);b={'0':t,'4':t+4,'q':t+s+4,'s':t-s,'oo':arb_series([1],n)}[kd];f=f/b**k if kd!='oo' else f
                out[c,(kd,k,e)]+=rh_*sum((f[m]*(-1)**m/(m+1) for m in range(n)),arb(0))
        else:
            X1=rec[idx+1][0];t=s+rh_*w;E=arb_series([x[3] for x in X],n);lr=rh_.log()
            for (c,(kd,k,e)) in keys:
                f0=comp(X,t,n,c);f1=arb_series([0],n)
                if c>=4:f1=arb_series([x[c if c<10 else c-6] for x in X1],n)*(t*E if c>=10 else arb_series([1],n))
                if kd=='s':
                    assert k==1;out[c,(kd,k,e)]+=f0[0]*lr+sum((f0[m]/m-f1[m]/arb(m)**2 for m in range(1,n)),arb(0));continue
                b={'0':t,'4':t+4,'q':t+s+4,'oo':arb_series([1],n)}[kd];iv=arb_series([1],n)/b**k if kd!='oo' else arb_series([1],n);f0=f0*iv;f1=f1*iv
                out[c,(kd,k,e)]+=rh_*sum((f0[m]/(m+1)-f1[m]/arb(m+1)**2 for m in range(n)),arb(0))
    x=XF[0][0];lr=rh.log();q=(XF[0][2][4]-lr*XF[1][2][4])/rh**2;ell=2*(s.sqrt()/2).asinh();pi=[arb(1),x[5],x[6],x[7],x[8],x[9],q]
    return out,[a.mid() for a in pi+[a*ell for a in pi]],G
def psi(u,dig):
    s=((1-u)**2/u).mid();out,pi,G=start(s,dig);F=[sum((ev(n,u)/ev(d,u)*out[k] for k,(n,d) in w.items()),arb(0)).mid() for w in W];return F+pi,G
def readout(u,P):return sum((ev([fr(c) for c in n],u)/ev([fr(c) for c in d],u)*P[j] for j,(n,d) in Gq.items()),arb(0))
ENT=[(i,j,[fr(c) for c in n],[fr(c) for c in d]) for (i,j),(n,d) in Mq.items()];GEN=[(j,[fr(c) for c in n],[fr(c) for c in d]) for j,(n,d) in Gq.items()]
roots=set()
for _,_,_,d in ENT+[(0,j,n,d) for j,n,d in GEN]:
    if len(d)>1:
        for r in acb_poly(d).roots() if False else __import__('numpy').roots([float(c) for c in reversed(d)]):roots.add((round(r.real,9),round(r.imag,9)))
ex=[(0.,0.),(1.,0.),(-1.,0.),(0.,1.),(0.,-1.),(.5,3**.5/2),(.5,-3**.5/2),(-7+48**.5,0.),(-7-48**.5,0.),(.75,7**.5/4),(.75,-7**.5/4)]
bad=[r for r in roots if min(math.hypot(r[0]-a,r[1]-b) for a,b in ex)>.12];assert not bad,bad
roots=ex
def panel(u0,h,P):
    """Taylor at u0, value at u0+h, and int R G ds over the panel"""
    ctx.cap=K;w=arb_series([0,1],K);u=u0+h*w;jac=-(1-u*u)/(u*u)*h;sh=lambda c:arb_poly(c)(arb_poly([u0,h]))
    ser=lambda c:arb_series([sh(c)[i] for i in range(K)],K);cache={}
    A=[]
    for i,j,n,d in ENT:
        kd=tuple(map(str,d));
        if kd not in cache:cache[kd]=jac/ser(d)
        q=ser(n)*cache[kd];A.append((i,j,[q[m].mid() for m in range(K)]))
    X=[list(P)]
    for k in range(K-1):
        y=[arb(0)]*29
        for i,j,q in A:
            y[i]+=sum((q[m]*X[k-m][j] for m in range(k+1)),arb(0))
        X.append([(a/(k+1)).mid() for a in y])
    Xs=[arb_series([X[k][j] for k in range(K)],K) for j in range(29)];G=arb_series([0],K)
    for j,n,d in GEN:G=G+ser(n)/ser(d)*Xs[j]
    s=(1-u)**2/u;sg=(1-u*u)/u;E=sg*Xs[22]/s;R=(-arb(5)/9+4/(3*s)+(1-2/s)*E/3)/s;f=R*G*jac
    return [sum((X[k][j] for k in range(K)),arb(0)).mid() for j in range(29)],sum((f[m]/(m+1) for m in range(K)),arb(0)).mid()
