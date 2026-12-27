"""Reads the Lean tables of the words with a mass insertion and writes them as a C header."""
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

import json,math,random
def pm(a,b):
    r={}
    for k,c in a:
        for l,e in b: t=tuple(x+y for x,y in zip(k,l)); r[t]=r.get(t,0)+c*e
    return [(k,c) for k,c in r.items() if c]
def loadj(w):
    J=json.load(open('md/q_%s.json'%w)); P=[[(tuple(m),c) for m,c in p] for p in J['P']]; T=[]
    for t in J['terms']:
        q=P[t['us'][0]]
        for u in t['us'][1:]: q=pm(q,P[u])
        P.append(q); T.append((len(P)-1,[tuple(x) for x in t['ex']],[([t['sign']*z for z in c],[tuple(x) for x in m]) for c,m in t['num']]))
    return P,[([(tuple(m),c) for m,c in N],b) for N,b in J['atoms']],J['nu'],T
def value(data,z,d):
    P,A,nu,T=data; ev=lambda p:sum(c*math.prod(x**e for x,e in zip(z,m)) for m,c in p); pv=[ev(p) for p in P]; av=[ev(n)/pv[b] for n,b in A]
    return [sum(pval(c,d)*math.prod(av[a]**k for a,k in m) for c,m in num)/pv[u]**2 for u,ex,num in T],[sum(pv[a]/pv[b] for a,b in ex) for u,ex,num in T]
one=['00113','00131','00311','01013','01031','01103','01130','01301','01310','03011','03101','03110']
random.seed(5); z=[Fraction(random.randint(1,9),random.randint(1,9)) for _ in range(7)]
for w in one:
    a,b=value(loadj(w),z,4),value(load(S+'ElectronMassTable%s.lean'%w),z,4); print(w,'equal to the Lean table at d = 4:',a==b, 'coefficient lists of the first entry',loadj(w)[3][0][2][0][0],file=sys.stdout)
out=['static const double DD=%.17g;'%float(D),'struct Res{int n;double pre;double A[8],R[8],c[8][16];int m[8],k[8][16],g[8][16];};']
for w in one: emit('M'+w,loadj(w),6,True,out)
out.append('struct Tab{const char*name;int dim;int kind;double w;void(*f)(const double*,Res&);};')
out.append('static Tab tabs[]={%s};'%',\n'.join('{"M%s",6,1,1/12.0,M%s}'%(w,w) for w in one))
open('tabm.h','w').write('\n'.join(out)+'\n')
