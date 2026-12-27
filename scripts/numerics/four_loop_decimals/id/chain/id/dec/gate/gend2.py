"""Reads the Lean tables of the words with two photons and writes them as a C header."""
import re,sys,ast
MG=16
W='@W@/id/value/src/'
from fractions import Fraction
D=Fraction(sys.argv[1])
S=W
def load(path):
    s=open(path).read()
    s=re.sub(r'/-.*?-/','',s,flags=re.S)
    s=re.sub(r'--.*','',s)
    env={}
    parts=re.split(r'\n(?=(?:private |noncomputable )*def |theorem |end |lemma |private theorem )',s)
    for p in parts:
        m=re.match(r'(?:private |noncomputable )*def (\w+)\s*:(.*?):=(.*)',p,flags=re.S)
        if not m: continue
        name,typ,body=m.groups()
        if re.sub(r'\s+',' ',typ).strip() not in ('List (Poly)','List Poly','List (Poly × ℕ)','Term','Data','List (List ℤ × List (ℕ × ℕ))','List Term','List (List (List ℤ × List (ℕ × ℕ)))'): continue
        b=body.replace('⟨','(').replace('⟩',')').replace('++','+')
        b=' '.join(b.split())
        try: env[name]=eval(b,{},env)
        except Exception as e: print('skip',path[-20:],name,repr(e)[:80],file=sys.stderr)
    return env['data']
def pval(c,d=None):
    r=0; d=D
    for a in reversed(c): r=a+d*r
    return r
def deg(p,n):
    D={sum(m[0][:n]) for m in p}; assert len(D)==1,(D); return D.pop()
LOOPS={'T':3,'M':2,'Y':2}
def emit(name,data,n,hasy,out):
    P,atoms,nu,terms=data
    nn=n
    def yexp(p):
        if not hasy: return 0
        E={m[0][n] for m in p}; assert len(E)==1,(name,E); return E.pop()
    def poly(p):
        L=[]
        for m,c in p:
            f=[]
            for i,e in enumerate(m[:n]): f+=['x[%d]'%i]*e
            t='*'.join(f) if f else '1.0'
            if c!=1: t='%d.0*%s'%(c,t)
            L.append(t)
        return '+'.join(L)
    out.append('static void %s(const double*x,Res&r){'%name)
    used=set()
    body=[]
    for ti,(u,ex,num) in enumerate(terms):
        used.add(u)
        A=[];R=[]
        for a,b in ex:
            used|={a,b}
            assert yexp(P[b])==0
            y=yexp(P[a]); dg=deg(P[a],n)-deg(P[b],n)
            assert dg==1,(name,dg)
            (A if y==0 else R).append('p%d/p%d'%(a,b)); assert y in(0,2)
        groups={}
        for c,mon in num:
            v=pval(c)
            if v==0: continue
            y=0;dg=-2*deg(P[u],n)
            f=[]
            for a,e in mon:
                N,B=atoms[a]; used.add(B)
                y+=e*yexp(N); dg+=e*(deg(N,n)-deg(P[B],n)); f+=['a%d'%a]*e
            assert y%2==0
            groups.setdefault((y//2,dg),[]).append(('%.17g'%float(v) if not f else '%.17g*%s'%(float(v),'*'.join(f))))
        nudeg=sum(v-1 for v in nu[:n])
        assert not hasy or nu[n]==1
        assert deg(P[u],n)==LOOPS[name[0]],(name,deg(P[u],n))
        body.append('{double w=pow(p%d,-DD/2); r.A[%d]=%s; r.R[%d]=%s;'%(u,ti,'+'.join(A) or '0',ti,'+'.join(R) or '0'))
        ks={}
        for (k,dg),L in groups.items():
            g=n+dg+nudeg
            assert g>0 or (g==0 and not hasy),(name,ti,k,dg,g)
            j=len(ks); assert j<MG; ks[(k,g)]=j; assert k<5 and g<12
            body.append(' r.c[%d][%d]=w*(%s); r.k[%d][%d]=%d; r.g[%d][%d]=%d;'%(ti,j,'+'.join(L),ti,j,k,ti,j,g))
        body.append(' r.m[%d]=%d;}'%(ti,len(ks)))
        print(name,'term',ti,'powers of s: exponent of the scale',ks,file=sys.stderr)
    atused=sorted({int(z) for z in re.findall(r'\ba(\d+)\b','\n'.join(body))})
    for a in atused: used.add(atoms[a][1])
    for i in sorted(used): out.append(' double p%d=%s;'%(i,poly(P[i])))
    for a in atused: out.append(' double a%d=(%s)/p%d;'%(a,poly(atoms[a][0]),atoms[a][1]))
    pre=[]
    for i,v in enumerate(nu[:n]): pre+=['x[%d]'%i]*(v-1)
    out.append(' r.n=%d; r.pre=%s;'%(len(terms),'*'.join(pre) or '1.0'))
    out+=body; out.append('}')
two=['001122','001212','001221','010122','010212','011022','012012','012021']
one=['00113','00131','00311','01013','01031','01103','01130','01301','01310','03011','03101','03110']
out=['static const double DD=%.17g;'%float(D),'struct Res{int n;double pre;double A[8],R[8],c[8][16];int m[8],k[8][16],g[8][16];};']
for w in two: emit('T'+w,load(S+'ElectronTable%s.lean'%w),8,True,out)
for w in one: emit('M'+w,load(S+'ElectronMassTable%s.lean'%w),6,True,out)
emit('Y2a',load(W+'SetEThmRY2a.lean'),5,False,out)
emit('Y2b',load(W+'SetEThmRY2b.lean'),4,False,out)
cnt=[2,2,2,4,2,1,1,1]
out.append('struct Tab{const char*name;int dim;int kind;double w;void(*f)(const double*,Res&);};')
rows=['{"T%s",8,0,%d/48.0,T%s}'%(w,c,w) for w,c in zip(two,cnt)]+['{"M%s",6,1,1/12.0,M%s}'%(w,w) for w in one]+['{"Y2a",5,2,1/64.0,Y2a}','{"Y2b",4,2,1/64.0,Y2b}']
out.append('static Tab tabs[]={%s};'%',\n'.join(rows))
open('tabd.h','w').write('\n'.join(out)+'\n')
