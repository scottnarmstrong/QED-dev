"""The numbers of one row of the test of the sum over the grid: precision, hints and bounds. Everything
is a hint or a claim which the kernel tests (rowCheck); the bounds come from Arb values of the
closed form with a margin, never from a published value. Writes no file (see grid_files.py)."""
import json,math
from flint import arb,ctx
from fractions import Fraction
import node_model as m, gauss_rules as rules
from node_model import R,Fail
BITS={6:104,9:120,12:128,15:136,18:144,20:152}
PMAX=336;PSTEP=16;EXMAX=320           # largest precision (Eval.largestBits) and its step; largest number of additional places of the table
SQ=8;GR=28;GS=24                      # squarings, additional places of ratio and scales
def lg2(x):return float(x.log()/arb(2).log())
def coefficients(r,w):
    """the coefficients (powers of M^2) of the table of the closed form for one shape; h = w (2 + r w)"""
    h=w*(2+r*w);pr=[r**0];ph=[h**0]
    for e in R.ent.values():
        for q in e:
            for a,b,c in q:
                while len(pr)<=a:pr.append(pr[-1]*r)
                while len(ph)<=b:ph.append(ph[-1]*h)
    return {k:[sum((c*pr[a]*ph[b] for a,b,c in q),arb(0)) for q in e] for k,e in R.ent.items()}
def closed(M,r,w,co):
    """R.closed with the coefficients `co` of the shape evaluated before"""
    rl=R.ratioLen(r,w);s=[M*q for q in rl];A=R.area(r,w)
    cs=[(rl[(i+1)%3]**2+rl[(i+2)%3]**2-rl[i]**2)/(2*rl[(i+1)%3]*rl[(i+2)%3]) for i in range(3)]
    al=[c.acos() for c in cs];dA=M**2*r*A.sqrt()/2;dc=[R.dec(q) for q in s];bu=[R.bub(q) for q in s]
    tri=sum(R.D(arb(1),2*al[i])-R.D(dc[i]**2,2*al[i]) for i in range(3))/dA
    def ang(i):
        z=dc[(i+1)%3]*dc[(i+2)%3];return (z*(1-cs[i]**2).sqrt()/(1+z*cs[i])).atan()/dA
    E=[2*dc[i]/s[i] for i in range(3)]+[ang(i) for i in range(3)];V=[tri,bu[0]/r**2,bu[1],bu[2]/(1+r*w)**2];S=M**2;tot=arb(0)
    for (i,j),e in co.items():
        v=arb(0)
        for q in reversed(e):v=q+S*v
        tot+=E[i]*v*(V[j] if j<4 else (1 if i<3 else M**2)/(r*(1+r*w))**2)
    fac=M**2/(48*R.PI*r*(1+r*w)*A*A.sqrt()*(A+(M*(1+r*w))**2)**2)
    return fac*tot,sum(R.pho(q) for q in s)
class Gen:
    def __init__(s,N,share='.05',grid=None):
        s.N=N;s.g=grid or json.load(open('grid%d.json'%N));s.bits=BITS[N];s.c={};ctx.prec=600
        s.h=Fraction(*s.g['step']);s.a,s.b=s.h.numerator,s.h.denominator
        s.cells=[]                      # (long,cut,ratioOrder,panel,order,first,count)
        for c in s.g['cells']:
            for lg in ((False,True) if c['cut'] else (False,)):
                s.cells.append((lg,c['cut'],c['long'] if lg else c['core'],c['panel'],c['order'],c['first'],c['count']))
        nodes=sum(c[2]*c[4]*c[6] for c in s.cells);assert nodes==s.g['nodes']
        s.budget=arb(share)*arb(10)**-N/nodes;s.Q=math.ceil(-lg2(s.budget))+6;s.O=s.Q+8;s.M=s.Q+20
    def ru(s,n):
        if n not in s.c:
            L=[]
            for x,w in rules.rule(n,s.bits):L+=[(0,2*w)] if x==0 else [(x,w),(-x,w)]
            s.c[n]=L;ctx.prec=600
        return s.c[n]
    def width(s,c):return c[4]
    def y(s,c,j):
        D=1<<s.bits;n=c[4];p=c[3]
        if p=='full':x,w=[q for q in s.ru(2*n) if q[0]>0][j];return (x,D),arb(w)/D
        x,w=s.ru(n)[j];k,p=p.split();p=int(p)
        if k=='step':return (3*D+2*x,D*5**(p+1)),2*arb(w)/D/5**(p+1)
        return (D+x,2*D*5**p),arb(w)/D/2/5**p
    def r(s,c,i):
        D=1<<s.bits;x,w=s.ru(c[2])[i];a=arb(-c[1]).exp()
        if not c[0]:return a*(D+x)/(2*D),a*w/(2*D)
        r=(-arb(c[1])*(D+x)/(2*D)).exp();return r,r*c[1]*w/(2*D)
    def norm(s,r,yy,co):
        m0=yy*yy;w=1-m0;c=1+r*w;f=(2-m0)*((2+r*w)**2-r*r);g=yy*f.sqrt();h=w*(2+r*w);S=1/(r*c*g**3)
        rf=[1/r**2,arb(1),1/c**2,1/c**2,1/(r*c)**2,1/r**2];cf=[2/(r*g),1/r**4,arb(1),1/c**4,1/(r*c)**2];big=0;fac=0
        for (i,j),e in R.ent.items():
            K=S*rf[i]*cf[j];fac=max(fac,lg2(K))
            for p in co[i,j]:
                v=abs(p*K)
                if v>0:big=max(big,lg2(v))
        return math.ceil(big+.01),fac
    def shape(s,c,i,j,probe=True):
        """needed P, additional places of the shape, n, fac, factor, value of the contribution"""
        r,u=s.r(c,i);y,v=s.y(c,j);yy=arb(y[0])/y[1];W=u*v*2*yy;ks=range(c[5],c[5]+c[6])
        co=coefficients(r,1-yy*yy);val=sum((lambda q:q[0]*q[1])(closed((arb(k*s.a)/s.b).exp(),r,1-yy*yy,co)) for k in ks)*W;P=ex=0
        if probe:
            kk=sorted({ks[0],ks[-1],ks[len(ks)//2]})
            def run(P,PT):
                S=m.shape(m.enc(r,PT),y,P,PT);w=0.
                for k in kk:
                    lo,hi=m.node(S,(k*s.a,s.b),None);w=max(w,float((hi-lo)*arb(2)**(S['sh']-P)/2*W*arb(s.a)/s.b/s.budget))
                return w
            for P in range(48,PMAX+8,8):
                try:e=run(P,P+EXMAX)
                except Fail:continue
                if e<=1:break
            else:raise Fail('more than %d bits'%PMAX)
            for ex in range(8,EXMAX+8,8):
                try:e=run(P,P+ex)
                except Fail:continue
                if e<=1.2:break
            else:raise Fail('more than %d additional places'%EXMAX)
        n,fac=s.norm(r,yy,co);return P,ex,n,fac,lg2(W/(48*arb.pi())),val
    def error(s,c,i,j,P,PT):
        """model: largest half width of the contribution of a node of the shape, in units of the budget of a node"""
        r,u=s.r(c,i);y,v=s.y(c,j);yy=arb(y[0])/y[1];W=u*v*2*yy*arb(s.a)/s.b/s.budget;ks=range(c[5],c[5]+c[6]);S=m.shape(m.enc(r,PT),y,P,PT)
        return max(float((lambda q:(q[1]-q[0])*arb(2)**(S['sh']-P)/2*W)(m.node(S,(k*s.a,s.b),None))) for k in {ks[0],ks[-1],ks[len(ks)//2]})
    def fit(s,c,i,js,P,ex,margin,aim=.3):
        """smallest P (multiple of 8) for which the sum of the errors of ALL shapes is below `aim` times the margin; returns P, predicted ratio"""
        def ratio(P):
            try:return sum(s.error(c,i,j,P,P+ex) for j in js)/len(js)/margin
            except Fail:return math.inf
        q=ratio(P)
        while q>aim and P<PMAX:P+=8;q=ratio(P)
        if q>.8:raise Fail('more than %d bits'%PMAX)      # the kernel would refuse the row
        while P>48 and q*256<aim*4:
            z=ratio(P-8)
            if z>aim:break
            P-=8;q=z
        return P,q
    def rowdata(s,p,i,j0,j1,probes=2,margin=6,dP=0):
        """the numbers of the test of the shapes j0 <= j < j1 of the row i of the piece p"""
        c=s.cells[p];pr={j0,j1-1}|{j0+(j1-1-j0)*k//max(probes-1,1) for k in range(probes)}
        L=[s.shape(c,i,j,j in pr) for j in range(j0,j1)]
        P=min(PMAX,max(l[0] for l in L)+dP);ex=max(l[1] for l in L);P,pred=s.fit(c,i,range(j0,j1),P,ex,margin);P=min(PMAX,-(-P//PSTEP)*PSTEP);D=P+ex+24;B=2*D+42
        W=max(4*P+64,B+max(max(D+math.ceil(l[3])-l[2]+4,8) for l in L));hints=0
        for q,l in enumerate(L):
            n=l[2];z=max(0,-math.floor(l[4]+n),s.Q-P);assert n<1024 and z<1024;hints|=(n|z<<10)<<20*(j0+q)
        X=max(P+GS,D+GR);am=max(float(2*abs(k)*s.h) for k in (c[5],c[5]+c[6]-1));am=max(am,c[1])/2**SQ;T=2
        while T*math.log2(1/am)+math.lgamma(T+1)/math.log(2)<X+2:T+=1
        S=sum(l[5] for l in L)*arb(2)**s.Q+(j1-j0)*2**s.O;mg=int(margin*float(s.budget*arb(s.b)/s.a*arb(2)**s.Q)*(j1-j0)*c[6])+2*(j1-j0)+2
        lo=int(S.floor().unique_fmpz())-mg;hi=lo+2*mg+1
        return dict(P=P,D=D,B=B,W=W,T=T,hints=hints,shapes=j1-j0,nodes=(j1-j0)*c[6],lo=lo,hi=hi,mg=mg,pred=round(pred,5))
    def orders(s):
        return sorted({c[2] for c in s.cells}|{2*c[4] if c[3]=='full' else c[4] for c in s.cells})
