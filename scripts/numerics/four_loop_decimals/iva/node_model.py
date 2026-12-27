"""Integer model of the evaluator which the Lean kernel runs (NodeShape.lean, NodeValue.lean): intervals
of natural numbers over 2^P with outward rounding. Transcendental functions are taken from Arb and
widened by the error units of the Lean functions. A lower end which would be negative where a
positive number is needed raises Fail. Used to choose precisions. Writes no file."""
import math
from flint import arb,acb,ctx
import closed_form as R
top=lambda i,j:(4 if i>2 else 3) if j<4 else 2          # exponent of t for the lowest power of M^2
LOG,ATN,ATS,BER,POL=10,6,4,256,64
class Fail(Exception):pass
ops=0
def cnt(n):
    global ops;ops+=n   # operation count, for timing estimates only
class I:
    __slots__=('a','b','P')
    def __init__(s,a,b,P):
        if a<0:a=0
        assert a<=b;s.a,s.b,s.P=a,b,P
    def __add__(s,o):cnt(2);return I(s.a+o.a,s.b+o.b,s.P)
    def __sub__(s,o):cnt(2);return I(s.a-o.b,s.b-o.a,s.P)            # true difference >= 0 is known
    def __mul__(s,o):
        cnt(5)
        return I(s.a*o.a>>s.P,(s.b*o.b>>s.P)+1,s.P)
    def __truediv__(s,o):
        cnt(5)
        if o.a<=0:raise Fail('div')
        return I((s.a<<s.P)//o.b,(s.b<<s.P)//o.a+1,s.P)
    def k(s,n):cnt(2);return I(s.a*n,s.b*n,s.P)
    def d(s,n):cnt(3);return I(s.a//n,s.b//n+1,s.P)
    def sh(s,n):cnt(3);return I(s.a<<n,s.b<<n,s.P) if n>=0 else I(s.a>>-n,(s.b>>-n)+1,s.P)
    def to(s,P):cnt(3);return I(s.a>>(s.P-P),(s.b>>(s.P-P))+1,P)
    def sq(s):return s*s
    def root(s):cnt(120);return I(math.isqrt(s.a<<s.P)-2,math.isqrt(s.b<<s.P)+2,s.P)
    def has(s,x):return bool(x>=arb(s.a)/arb(2)**s.P) and bool(x<=arb(s.b)/arb(2)**s.P)
def one(P):return I(1<<P,1<<P,P)
def enc(x,P,u=0):
    m=x*arb(2)**P;return I(int(m.floor().unique_fmpz())-u,int(m.floor().unique_fmpz())+1+u,P)
def ar(n,P):return arb(n)/arb(2)**P
def log512(x,P):
    if x.a<=0:raise Fail('log')
    cnt(60);return I(*(int((ar(v,P).log()*2**P+512*arb(2).log()*2**P).floor().unique_fmpz())+w for v,w in((x.a,-LOG),(x.b,LOG+1))),P)   # 512 log 2 + log x
def atanq(n,d,P):
    cnt(80)
    if d.a<=0:raise Fail('atan')
    f=lambda a,b:int(((arb(a)/b).atan()*2**P).floor().unique_fmpz())
    return I(f(n.a,d.b)-ATN,f(n.b,d.a)+1+ATN,P)
def imS(a,b,P):    # value at the lower ends of |a|, b, widened by the widths (Lipschitz constant 1) ; returns 8+Im S
    cnt(180);L=acb(ar(a.a,P),ar(b.a,P))
    s=acb(0);p=L*L*L;f=arb(6)
    for k in range(1,P//4+12):
        s+=acb(arb.bernoulli(2*k))*p/f;p=p*L*L;f=f*(2*k+2)*(2*k+3)
    w=BER+(a.b-a.a)+(b.b-b.a);v=int(((8+s.imag)*2**P).floor().unique_fmpz());return I(v-w,v+1+w,P)
def L512(P):return enc(512*arb(2).log(),P)
def dilog(v,l,th,sn,cs,neg,P):
    """8 + dilogAngle(v,th), 0<th<pi; cs=|cos th|, neg: cos th<0"""
    o=one(P);om=(o+v*cs) if neg else (o-v*cs);ns=v*sn;nn=om*om+ns*ns
    if nn.a>=1<<(P-2):
        b=atanq(ns,om,P);g=log512(nn,P);z=L512(P)
        if g.a>=z.b:a=(g-z).d(2);x=a;S=imS(x,b,P);r=S+b+l*b+(x*b).d(2)           # a = -x
        elif g.b<=z.a:x=(z-g).d(2);S=imS(x,b,P);r=S+b+l*b-(x*b).d(2)
        else:
            w=max(g.b-z.a,z.b-g.a);x=I(0,w,P);S=imS(x,b,P);r=S+b+l*b;e=(x*b).b;r=I(r.a-e,r.b+e,P)
        q=x*x+b*b
    else:
        g=log512(nn,P);x=(L512(P)-g).d(2);S=imS(l,th,P);r=S+th+x*th-(l*th).d(2);q=l*l+th*th
    if q.b>13<<(P-2):raise Fail('range')
    return r
BMAX=1+max(b for e in R.ent.values() for p in e for a,b,c in p);AMAX=1+max(a for e in R.ent.values() for p in e for a,b,c in p)
LAN=[(i,j,k) for i in range(6) for j in range(5) for k in range(len(R.ent[i,j]))]
def table(r,h,PT):
    """the 126 polynomials: signed enclosures (lo,hi) at PT bits; powers rounded down, one common error for each power of h"""
    o=one(PT);ra=[o];hb=[o]
    for _ in range(AMAX-1):ra.append(ra[-1]*r)
    for _ in range(BMAX-1):hb.append(hb[-1]*h)
    rho=max(x.b-x.a for x in ra);th=[(rho*x.b>>PT)+1+x.b-x.a for x in hb]
    cnt(6*(AMAX+BMAX));cnt(0)
    out={}
    for key in LAN:
        i,j,k=key;V=0;E=0
        for a,b,c in R.ent[i,j][k]:V+=c*((ra[a].a*hb[b].a)>>PT);E+=abs(c)*(th[b]+1)
        out[key]=(V-E,V+E)
    return out
def shape(r,y,P,PT,sh=None):
    """r: enclosure at PT bits; y=(n,d) exact"""
    yy=I((y[0]<<PT)//y[1],(y[0]<<PT)//y[1]+1,PT);o=one(PT);m=yy*yy;w=o-m;c=o+r*w;two=o+o
    f=(two+r*w).sq()-r*r;gg=(two-m)*f;g1=gg.root();h=w*(two+r*w)          # sqrt(delta)=y*g1
    er=PT-r.b.bit_length();ey=PT-yy.b.bit_length();rm=r.sh(er);gm=yy.sh(ey)*g1        # r=2^-er rm, g=2^-ey gm
    ir=o/rm;ic=o/c;ig=o/gm
    def pw(x,n):
        L=[o]
        for _ in range(n):L.append(L[-1]*x)
        return L
    Rp,Cp,Gp=pw(ir,7),pw(ic,7),pw(ig,4)
    ipi=enc(1/(48*arb.pi()),PT)
    rr=[2,0,0,0,2,2];rc=[0,0,2,2,2,0];cr=[1,4,0,0,2];cc=[0,0,0,4,2]
    tb=table(r,h,PT);T={};ex={}
    for i in range(6):
        for j in range(5):
            a=1+rr[i]+cr[j];b=1+rc[i]+cc[j];e=3+(j==0)
            K=Rp[a]*Cp[b]*Gp[e]*ipi
            if j==0:K=K.k(2)
            ex[i,j]=(K,a*er+e*ey)
    if sh is None:       # hint: from the size of the coefficients (computed outside, any value is sound)
        sh=max((max(abs(tb[i,j,k][0]),abs(tb[i,j,k][1]))*ex[i,j][0].b).bit_length()-2*PT+ex[i,j][1] for i,j,k in LAN)
    for (i,j,k) in LAN:
        K,e=ex[i,j];lo,hi=tb[i,j,k];d=PT-P+PT-(e-sh)                        # value*2^P = lo*K*2^(e-sh)/2^(2PT-P)
        s=lambda z:z>>d if d>=0 else z<<-d
        cnt(14)
        pos=I(s(max(lo,0)*K.a),s(max(hi,0)*K.b)+(hi>0),P);neg=I(s(max(-hi,0)*K.a),s(max(-lo,0)*K.b)+(lo<0),P)
        T[i,j,top(i,j)-k]=(pos,neg)
    D=[r,o,c];S=dict(P=P,sh=sh,T=T,d=[x.to(P) for x in D],c2=(c*c).to(P),de=(m*gg).to(P));ang=[];G0=[]
    g=yy*g1
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3;q=D[j]*D[k]
        nm=[(o+c*c)-r*r,(c*c+r*r),(o+r*r)][i];sub=[None,o,c*c][i]         # 2 d_j d_k cos alpha_i
        if i==0:ob=False;cc_=nm/q.k(2)
        elif nm.a>=sub.b:ob=False;cc_=(nm-sub)/q.k(2)
        elif nm.b<=sub.a:ob=True;cc_=(sub-nm)/q.k(2)
        else:raise Fail('right angle')
        # sin alpha without dividing small numbers: i=0: r g/(2c); i=1: g/(2c); i=2: g/2 ; from here on with P bits
        si=[(r*g)/c.k(2),g/c.k(2),g.d(2)][i].to(P);cc_=cc_.to(P)
        be=atanq(si,cc_,P);th=be.k(2);sn=(si*cc_).k(2);c1=cc_*cc_;s1=si*si
        if c1.a>=s1.b:ng=False;cs=c1-s1
        elif c1.b<=s1.a:ng=True;cs=s1-c1
        else:raise Fail('th = pi/2')
        ang.append(dict(ob=ob,th=th,sn=sn,cs=cs,ng=ng,si=si,co=cc_,
            qs=[(c*c).k(2)/ (rm*gm) ,(c*c).k(2)*rm/gm,rm.k(2)/gm][i],qe=[er+ey,ey-er,ey-er][i]))   # 2 (d_j d_k)^2/(r g) = qs * 2^qe
        G0.append((ob,dilog(one(P),I(0,0,P),th,sn,cs,ng,P)))
    S['ang']=ang;S['cl']=G0
    return S
def node(S,kh,scale):
    """one scale: kh=(numerator,denominator) of x = log M; returns signed enclosure (lo,hi) of closed*2^-sh at P bits"""
    P=S['P'];o=one(P);x=arb(kh[0])/kh[1];up=x>=0;d=S['d'];four=o.k(4)
    t=enc((-2*x).exp() if up else (2*x).exp(),P);M=None if up else enc(x.exp(),P)
    p=d if up else [q*M for q in d]
    rt=[(q*q+(t.k(4) if up else four)).root() for q in p]
    A=[p[i]+rt[i] for i in range(3)]
    if up:lt=enc(512*arb(2).log()+2*arb(2).log()-2*x+512*arb(2).log(),P)      # l = 2 log A - 2 log 2 + 2x
    else: lt=enc(1024*arb(2).log()+2*arb(2).log(),P)
    l=[log512(a,P).k(2)-lt for a in A]
    E=[p[i].k(4)/A[i] for i in range(3)];V=[l[i].k(2)*p[i]/rt[i] for i in range(3)]
    num=t.k(4) if up else four
    v=[num/(a*a) for a in A]
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3;a=S['ang'][i];z=num/(A[j]*A[k])
        ns=z*a['si'];dn=(o-z*a['co']) if a['ob'] else (o+z*a['co'])
        if dn.a<=0:raise Fail('dn')
        # s*atan(ns/dn)*2(dj dk)^2/(r g)
        X=ns/dn
        if X.b<=1<<(P-4):
            cnt(40);f=lambda q:int(((ar(q,P).atan()/ar(q,P))*2**P).floor().unique_fmpz()) if q else 1<<P
            at=I(f(X.b)-ATS,f(X.a)+1+ATS,P)
            # si*qs = 2 dj dk /2 ... : sin * 2(dj dk)^2/(r g) = dj dk
            base=(four/(A[j]*A[k])) if up else (t.k(4)/(A[j]*A[k]))          # s*z
            e=base*d[j]*d[k]/dn*at
        else:
            an=atanq(ns,dn,P);e=(an/t if up else an*t)*I(a['qs'].a>>(a['qs'].P-P),(a['qs'].b>>(a['qs'].P-P))+1,P);e=e.sh(a['qe'])
        E.append(e)
    pos=I(0,0,P);neg=I(0,0,P)
    for i in range(3):
        ob,c0=S['cl'][i];a=S['ang'][i];dv=dilog(v[i],l[i],a['th'],a['sn'],a['cs'],a['ng'],P)
        if ob:neg=neg+c0;pos=pos+dv
        else:pos=pos+c0;neg=neg+dv
    if pos.a<neg.b:raise Fail('G')
    G=pos-neg
    Vv=[G]+V+[o]
    W=I(0,0,P)
    for i in range(3):
        a=(p[i]*p[i])/t if up else p[i]*p[i]                 # Q^2
        if a.b<=1<<(P-2):
            cnt(100);f=lambda q:int((R.pho((ar(q,P)).sqrt())*2**P).floor().unique_fmpz()) if q else 0
            W=W+I(f(a.a)-POL,f(a.b)+1+POL,P)
        else:
            u=o/a if not up else t/(p[i]*p[i]);q=(rt[i]/p[i])*l[i]
            W=W+((u.k(4)+q)-(u*q).k(2)).d(3)-I((5<<P)//9,(5<<P)//9+1,P)
    pw=[o,t];
    for _ in range(3):pw.append(pw[-1]*t)
    if not up:pw=pw[::-1]
    sp=[0,0];sn=[0,0]
    cnt(5*4+25*2+6*2*4+20)
    for (i,j,e),(tp,tn) in S['T'].items():
        for u in (0,1):
            q=(E[i].a,E[i].b)[u]*(pw[e].a,pw[e].b)[u]*(Vv[j].a,Vv[j].b)[u]
            sp[u]+=(tp.a,tp.b)[u]*q;sn[u]+=(tn.a,tn.b)[u]*q
    sp=[sp[0]>>3*P,(sp[1]>>3*P)+40];sn=[sn[0]>>3*P,(sn[1]>>3*P)+40]           # packed products are cut: a few units
    dd=(t*S['de']+S['c2']) if up else (S['de']+t*S['c2'])
    f=W if up else (W/t)/t
    f=f/(dd*dd)
    lo,hi=sp[0]-sn[1],sp[1]-sn[0]
    return ((lo*f.a>>P) if lo>=0 else -((-lo*f.b>>P)+1)),((hi*f.b>>P)+1 if hi>=0 else -(-hi*f.a>>P))
