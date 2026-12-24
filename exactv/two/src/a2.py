"""glued a2 (SETE-A2-GLUING section 2, tables a2_tables.txt) in the format of SetEThmRDefs.
usage: a2.py glued|a|b out.json rays|-      (a: g^a, 5 variables;  b: g^b - J x F, 4 variables a0 a1 a3 a4 = b a f e, without phi;  glued: g^a + phi (g^b - J x F), phi=1/(1+a5)^2)
'-' as ray file: only the polynomials for the fan are written (out = polys file)."""
import sys,os,re,json,math
from fractions import Fraction as Fr
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); sys.path.insert(0,H+'/../../at')
from van import lead
from pol import pmul,padd
# polynomials in d: tuples of Fractions
def dm(a,b):
    r=[Fr(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def da(a,b): n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
class Dp:
    def __init__(s,c): s.c=c
    def __mul__(a,b): b=b if isinstance(b,Dp) else Dp([Fr(b)]); return Dp(dm(a.c,b.c))
    __rmul__=__mul__
    def __add__(a,b): b=b if isinstance(b,Dp) else Dp([Fr(b)]); return Dp(da(a.c,b.c))
    __radd__=__add__
    def __neg__(a): return a*-1
    def __sub__(a,b): return a+(b*-1)
    def __rsub__(a,b): return (a*-1)+b
    def __pow__(a,k):
        r=Dp([Fr(1)])
        for _ in range(k): r=r*a
        return r
d=Dp([Fr(0),Fr(1)])
def divN(c):
    """divide by N(d)=8(d-1)(d-2)"""
    c=[Fr(z) for z in c]
    for root in (1,2):
        q=[Fr(0)]*(len(c)-1); r=Fr(0)
        for i in range(len(c)-1,-1,-1):
            r=r*root+c[i]
            if i: q[i-1]=r
        assert r==0,'not divisible by (d-%d)'%root
        c=q or [Fr(0)]
    return Dp([z/8 for z in c])
def tables():
    P={};c={};I={};G={}; cur=None
    for l in open(H+'/../inp/a2_tables.txt'):
        l=l.rstrip(); ev=lambda s:divN((lambda v:v if isinstance(v,Dp) else Dp([Fr(v)]))(eval(s,{'d':d})).c if s!='0' else [0,0,0])
        if m:=re.match(r'P_(\d)(\d):  c = (.*)',l): cur=(int(m[1]),int(m[2])); c[cur]=ev(m[3]); P[cur]={}
        elif l.startswith('Ins('): cur='I'
        elif l.startswith('G (f2a)'): cur='G'
        elif m:=re.match(r'  r\^(\d) y\^(\d): (.*)',l): (I if cur=='I' else P[cur])[int(m[1]),int(m[2])]=ev(m[3])
        elif m:=re.match(r'  (\(.*?\)): (.*)',l): G[eval(m[1])]=ev(m[2])
        else: assert not l or l.startswith(('Poly','P_nm')),l
    return P,c,I,G
Pt,ct,It,Gt=tables()
kd,out,rf=sys.argv[1:4]; n=4 if kd=='b' else 5
var=lambda i:tuple(int(i==j) for j in range(n)); pv=lambda *l:{var(i):1 for i in l}; ONE={(0,)*n:1}
a0,a1,a3,a4=[pv(i) for i in range(4)]; a5=pv(4) if n==5 else None
ATO={}; ATN={}      # name -> (num,den)
def atom(k,a,b): ATO[k]=(a,b)
TT=[]
def add(name,U,ex,num): TT.append((name,U,ex,num))      # num: {((atom,power),..): Dp}
def mon(*l):
    r={}
    for a,k in l:
        if k: r[a]=r.get(a,0)+k
    return tuple(sorted(r.items()))
def mulm(P,Q):
    r={}
    for a,x in P.items():
        for b,y in Q.items(): k=mon(*a,*b); r[k]=r[k]+x*y if k in r else x*y
    return r
def addm(*L):
    r={}
    for P in L:
        for k,x in P.items(): r[k]=r[k]+x if k in r else x
    return r
sq=lambda p:pmul(p,p)
if n==5:
    S=padd(a0,a3); t=padd(a1,a4,a5); s1=padd(a1,a5); t1=padd(a0,a3,a4); U=padd(pmul(t,S),pmul(a4,s1))
    N0=padd(pmul(a3,t),pmul(a4,a1)); N1=padd(pmul(a5,t1),pmul(a4,a0)); F=padd(pmul(padd(a3,a4),N0),pmul(padd(a4,a5),N1))
    atom('r00',t,U); atom('-r01',a4,U); atom('r11',t1,U); atom('y0',N0,U); atom('y1',N1,U); atom('1/t',ONE,t); atom('y=a3/(a0+a3)',a3,S); atom("1/t'",ONE,t1); atom('a5/(a1+a5)',a5,s1)
    add('Xa',U,[(F,U)],{mon(('r00',k[0]),('-r01',k[1]),('r11',k[2]),('y0',k[3]),('y1',k[4])):c*(-1)**k[1] for k,c in Gt.items()})
    CA=((d-2)**2)*(d+2)*(d+4)*Fr(1,2)                    # C_A/N
    for nm,w,y,UU,ex in (('Aa','1/t','y=a3/(a0+a3)',pmul(S,t),[(sq(a3),S),(a1,ONE)]),('Ba',"1/t'",'a5/(a1+a5)',pmul(s1,t1),[(sq(a5),s1),(a0,ONE)])):
        add(nm,UU,ex,{mon((w,3),(y,1)):-CA,mon((w,3),(y,2)):CA*(d-2)*Fr(1,2)})
if kd!='a':
    S=padd(a0,a3); T=padd(a1,a4); UK=padd(pmul(S,T),pmul(a1,a4)); UF=pmul(S,T); NK=padd(pmul(a3,T),pmul(a1,a4)); Fn=padd(pmul(padd(a3,a4),NK),pmul(sq(a4),a0))
    atom('w=1/(a1+a4)',ONE,T); atom('x=a4/(a1+a4)',a4,T); atom('rK',T,UK); atom('yK',NK,UK); atom('rF=1/(a0+a3)',ONE,S); atom('y=a3/(a0+a3)',a3,S)
    if kd=='glued': atom('1/(1+a5)',ONE,padd(ONE,a5)); atom('a3/a5',a3,a5); pre=lambda k:{mon(('1/(1+a5)',2),('a3/a5' if k else '1/a5',1)):Dp([Fr(1)])}; atom('1/a5',ONE,a5)
    else: atom('1/a3',ONE,a3); pre=lambda k:{(() if k else mon(('1/a3',1))):Dp([Fr(1)])}
    w,x='w=1/(a1+a4)','x=a4/(a1+a4)'; one=Dp([Fr(1)]); K=('rK','yK'); FF=('rF=1/(a0+a3)','y=a3/(a0+a3)')
    Z=lambda P,ry:{mon((ry[0],i),(ry[1],j)):c for (i,j),c in P.items()}; D3={(1,0):d*Fr(1,2),(0,1):Dp([Fr(2)]),(0,2):Dp([Fr(-1)])}; wx=lambda i,j,c=one:{mon((w,i),(x,j)):c}
    exK=[(Fn,UK)]; exF=[(sq(a3),S),(sq(a4),T)]; exS=[(sq(a3),S),(a1,ONE)]; h=Fr(1,2)          # prefactor e f^2/2
    sc=lambda P,c:{k:v*c for k,v in P.items()}; b2=lambda P,c:mulm(sc(P,h*c),pre(1))
    rho=addm(wx(0,1,Dp([Fr(4)])),wx(0,2,2*(d-2)-2),wx(0,3,-(d-2))); fdw=addm(wx(1,0,Dp([Fr(2)])),wx(1,1,(d*d-4)*h))
    add('Xb',UK,exK,b2(addm(*[mulm(wx(*k),Z(P,K)) for k,P in Pt.items()]),1))
    add('AFb',UF,exF,b2(mulm(Z(It,FF),addm(rho,fdw)),-1))
    add('ASb',UF,exS,b2(addm(*[mulm(wx(*k),Z(P,FF)) for k,P in Pt.items() if k[0]==1],mulm(Z(It,FF),sc(fdw,-1))),-1))
    add('Db',UF,exF,b2(mulm(addm(*[wx(*k,c) for k,c in ct.items()]),Z(D3,FF)),-1))
    add('DAb',UF,exS,b2(mulm(addm(*[wx(*k,c) for k,c in ct.items() if k[0]==1]),Z(D3,FF)),1))
    f1={mon((FF[1],1)):Dp([Fr(4)]),mon((FF[1],2)):-2*(d-2)}      # script F without f r^p e^{-fy};  J without e w^p
    add('JF',UF,exF,mulm(mulm(sc(addm(wx(0,1,Dp([Fr(4)])),wx(0,2,d-2),wx(1,0,(d-2)**2*h)),-1),f1),pre(0)))
    add('JS',UF,exS,mulm(mulm(wx(1,0,(d-2)**2*h),f1),pre(0)))
nu=[1,1,3,2] if kd=='b' else [1,1,2,2,2]
key=lambda p:tuple(sorted(p.items())); P=[];AT=[];AN=[]
def pi(p):
    k=key(p); assert all(c>0 for c in p.values())
    if k not in P: P.append(k)
    return P.index(k)
def ai(a):
    if a not in AN: AN.append(a); AT.append((key(ATO[a][0]),pi(ATO[a][1])))
    return AN.index(a)
L=1; X=[]
for nm,UU,ex,num in TT:
    num={m:c for m,c in num.items() if any(c.c)}; L=math.lcm(L,*[z.denominator for c in num.values() for z in c.c])
for nm,UU,ex,num in TT:
    u=pi(UU); e=[[pi(a),pi(b)] for a,b in ex]; nn=[]
    for m,c in num.items():
        if any(c.c):
            z=[int(q*L) for q in c.c]
            while z[-1]==0: z.pop()
            nn.append([z,sorted([ai(a),k] for a,k in m)])
    X.append(dict(name=nm,u=u,ex=e,num=nn))
if rf=='-':
    F=set(P)
    for x in X:
        for a,b in x['ex']: F.add(key(padd(dict(P[a]),dict(P[b]))))
    F=sorted({tuple(sorted(e for e,_ in p)) for p in F if len(p)>1},key=lambda p:(len(p),p)); open(out,'w').write('%d %d\n'%(n,len(F))+''.join('%d %s\n'%(len(p),' '.join(' '.join(map(str,e)) for e in p)) for p in F)); print('fan polynomials',len(F)); sys.exit()
from tabs import rays
RR=rays(P,AT,X,n,rf)
json.dump(dict(family={'glued':'a2','a':'a2a','b':'a2b'}[kd],lines=['a0','a1','a3','a4']+(['a5'] if n==5 else []),scale=L,atomnames=AN,P=[[[list(e),c] for e,c in p] for p in P],atoms=[[[[list(e),c] for e,c in a],b] for a,b in AT],nu=nu,terms=X,rays=RR),open(out,'w'),separators=(',',':'))
print(kd,'scale',L,'#P',len(P),'#atoms',len(AT),'terms',[(x['name'],len(x['num'])) for x in X],'rays',len(RR),os.path.getsize(out),'bytes')
