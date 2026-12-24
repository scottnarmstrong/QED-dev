"""Second program for (V). Input: densities.txt (text) and the ray list. Method: random alpha, random d mod p, truncated Laurent series in t. No import from ../work."""
import re,json,random,ast,sys
P=(1<<61)-1; NT=9
class S:                         # t^o * (c0 + c1 t + ...), c0 != 0 mod p, NT known coefficients; zero: c=None
    __slots__=('o','c')
    def __init__(s,o,c):
        k=0
        while k<len(c) and c[k]%P==0: k+=1
        if k==len(c): s.o=o+k; s.c=[]          # zero up to order o+k
        else: s.o=o+k; s.c=[x%P for x in c[k:]]
    def end(s): return s.o+len(s.c)
    def __add__(a,b):
        b=cv(b)
        if a.c==[] and a.o>=10**6: return b
        if b.c==[] and b.o>=10**6: return a
        lo=min(a.o,b.o); hi=min(a.end(),b.end())
        if hi<=lo: return S(lo,[]) if hi==lo else S(hi,[])
        r=[0]*(hi-lo)
        for x in (a,b):
            for i,z in enumerate(x.c):
                if x.o+i<hi: r[x.o+i-lo]+=z
        return S(lo,r)
    __radd__=__add__
    def __neg__(a): return S(a.o,[-x for x in a.c])
    def __sub__(a,b): return a+(-cv(b))
    def __rsub__(a,b): return cv(b)-a
    def __mul__(a,b):
        b=cv(b); n=min(len(a.c),len(b.c))
        if (a.c==[] and a.o>=10**6) or (b.c==[] and b.o>=10**6): return ZERO
        return S(a.o+b.o,[sum(a.c[j]*b.c[i-j] for j in range(i+1)) for i in range(n)])
    __rmul__=__mul__
    def inv(a):
        i0=pow(a.c[0],P-2,P); r=[i0]
        for n in range(1,len(a.c)): r.append(-i0*sum(a.c[j]*r[n-j] for j in range(1,n+1))%P)
        return S(-a.o,r)
    def __truediv__(a,b): return a*cv(b).inv()
    def __pow__(a,k):
        r=cv(1)
        for _ in range(k): r=r*a
        return r
ZERO=S(10**6,[])
def cv(x):
    if isinstance(x,S): return x
    return S(0,[x%P]+[0]*(NT-1)) if x%P else ZERO
def mono(c,o): return S(o,[c]+[0]*(NT-1))
def powd(a,d):                   # (a/leading)^(-d/2) as series starting with 1 : derivative recursion
    i0=pow(a.c[0],P-2,P); x=[z*i0%P for z in a.c]; q=-d*pow(2,P-2,P)%P; r=[1]
    for n in range(1,len(x)): r.append(sum((q*j-(n-j))*x[j]*r[n-j] for j in range(1,n+1))*pow(n,P-2,P)%P)
    return S(0,r)
def expm(a):                     # exp(-a), a of order >=1
    n=NT; x=[0]*n
    for i,z in enumerate(a.c):
        if a.o+i<n: x[a.o+i]=z
    r=[1]
    for k in range(1,n): r.append(-sum(j*x[j]*r[k-j] for j in range(1,k+1))*pow(k,P-2,P)%P)
    return S(0,r[:min(n,a.end() if a.c else n)])
num=re.compile(r'(?<![A-Za-z0-9_^*])(\d+)(?![A-Za-z0-9_])')
def expr(s):
    s=s.replace('^','**'); return compile(re.sub(r'(\*\*)?(?<![A-Za-z0-9_])(\d+)',lambda m:m.group(0) if m.group(1) else f'cv({m.group(2)})',s),'e','eval')
def load(fn):
    D={}; cur=None
    for l in open(fn):
        l=l.rstrip()
        if l.startswith('## '): cur=D.setdefault(l[3:],[]); continue
        if not l.strip() or cur is None: continue
        if not l.startswith(' '):
            m=re.match(r'(\S+) sign (-?1) c (\S+) nu (\{.*\})',l); cur.append(dict(name=m[1],sign=int(m[2]),c=m[3],nu=ast.literal_eval(m[4])))
        else:
            k,v=l.strip().split(':',1); v=v.strip()
            if k=='U': cur[-1]['U']=[expr(x) for x in v.split(' ; ')]
            if k=='E': cur[-1]['E']=[expr(x) for x in re.split(r'\) \+ \(',v)] if 0 else pieces(v)
            if k=='vars': cur[-1]['vars']={a:expr(b) for a,b in ast.literal_eval(v).items()}
            if k=='M': cur[-1]['M']=expr(v)
    return D
def pieces(v):                   # split at top level '+'
    r=[];dep=0;st=0
    for i,ch in enumerate(v):
        dep+=(ch=='(')-(ch==')')
        if ch=='+' and dep==0: r.append(v[st:i]); st=i+1
    r.append(v[st:]); return [expr(x.strip()) for x in r]
def test(T,ray,lines,rnd,drop=None,scale=None,top=0):
    al={l:rnd.randrange(1,P) for l in lines}; d=rnd.randrange(P); env={l:mono(al[l],ray[i]) for i,l in enumerate(lines)}; env['cv']=cv; cl={}; low=[]
    for z in T:
        if z['name']==drop: continue
        E=[eval(x,env) for x in z['E']]
        if any(e.o<0 for e in E): continue
        E=sum(E,ZERO); E0=E.c[0] if E.o==0 else 0; w=cv(z['sign'])*eval(expr(z['c']),env)
        if z['name']==scale: w=w*8/7
        lu=1;ou=0
        for u in z['U']: s=eval(u,env); lu=lu*s.c[0]%P; ou+=s.o; w=w*powd(s,d)
        e2=dict(env); e2['d']=cv(d); e2.update({a:eval(b,env) for a,b in z['vars'].items()}); w=w*eval(z['M'],e2)
        w=w*expm(E-cv(E0)); sh=sum(k*ray[lines.index(l)] for l,k in z['nu'].items())-2*ou
        for l,k in z['nu'].items(): w=w*cv(pow(al[l],k,P))
        assert w.end()+sh>top,(z['name'],'series too short',w.o,len(w.c),sh)
        g=cl.setdefault((lu,ou,E0),{})
        for i,x in enumerate(w.c):
            if w.o+i+sh<=top: g[w.o+i+sh]=(g.get(w.o+i+sh,0)+x)%P
        low.append(w.o+sh)
    bad=sorted({o for g in cl.values() for o,x in g.items() if x}); return bad,min(low,default=99)
def _safe(j):
    try: return job(j)
    except AssertionError: return j,'short'
def job(a):
    kind,nm,v,x,seed=a; rnd=random.Random(seed); T=DD[nm][0]; L=DD[nm][1]
    if kind=='drop': return a,bool(test(T,v,L,rnd,drop=x)[0])
    if kind=='scale': return a,bool(test(T,v,L,rnd,scale=x)[0])
    b,lo=test(T,v,L,rnd,top=x); return a,(b,lo)
if __name__=='__main__':
    import multiprocessing,collections; mp=multiprocessing.get_context('fork')
    D=load('../densities.txt'); J=json.load(open('../rays.json')); rnd=random.Random(20261224); DD={}; jobs=[]
    for nm,T in D.items():
        a,b=nm.split(); q=J[b+'_'+('t' if a=='j2' else 'S')]; L=q['lines']; R=q['rays']; DD[nm]=(T,L)
        for v in R:
            for _ in range(3): jobs.append(('V',nm,v,0,rnd.random()))
            jobs.append(('one',nm,v,1,rnd.random()))
            for z in T: jobs+= [('drop',nm,v,z['name'],rnd.random()),('scale',nm,v,z['name'],rnd.random())]
        n=0
        while n<60:
            c=rnd.choice(q['cones']); s=[rnd.randrange(0,2) for _ in c]
            if not 2<=sum(s)<=4: continue
            n+=1; jobs.append(('in',nm,[sum(a_*R[i][j] for a_,i in zip(s,c)) for j in range(len(L))],sum(s)-1,rnd.random()))
    res=collections.defaultdict(list); err=0
    with mp.Pool(20) as p:
        for a,r in p.imap_unordered(_safe,jobs,chunksize=4): res[a[1],a[0]].append((a,r))
    for nm in D:
        g=lambda k:res[nm,k]; V=g('V')
        print(nm,'terms',len(DD[nm][0]),'| (V) tests',len(V),'failures',sum(r!='short' and bool(r[0]) for _,r in V),'undecided',sum(r=='short' for _,r in V),'| rays with a term of order<=0:',len({str(a[2]) for a,r in V if r!='short' and r[1]<=0}),'| rays with order 1 nonzero:',sum(r!='short' and bool(r[0]) for _,r in g('one')),'| interior vectors',len(g('in')),'order below sum of coordinates',sum(r!='short' and bool(r[0]) for _,r in g('in')),'undecided',sum(r=='short' for _,r in g('in')))
        for k in ('drop','scale'):
            c=collections.Counter(); 
            for a,r in g(k): c[a[3]]+=(r is True)
            print('   ',k,{z['name']:c[z['name']] for z in DD[nm][0]},'undecided',sum(r=='short' for _,r in g(k)))
