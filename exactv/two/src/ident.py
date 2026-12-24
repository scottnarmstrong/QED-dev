"""(A) every term of the JSON = scale * sign * c * (term of densities.txt), exactly, d a variable.  usage: ident.py j2|y2 [ctrl]
Own reading of densities.txt (each printed quotient is substituted as a quotient of polynomials); no code of exp2.py is used."""
import json,re,sys,os,random
from flint import fmpq_mpoly_ctx,Ordering,fmpq
H=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'); kd=sys.argv[1]; J=json.load(open(sys.argv[2] if len(sys.argv)>2 and sys.argv[2].endswith('.json') else H+'/%sa.json'%kd)); LN=J['lines']; n=len(LN)
R=fmpq_mpoly_ctx.get(LN+['d'],Ordering.degrevlex); X=dict(zip(LN+['d'],R.gens())); one=R.constant(1); zero=R.constant(0)
class Q:   # quotient with factored denominator
    T={}
    def __init__(s,p,e=None): s.p=p; s.e=e or {}
    def __mul__(a,b): return Q(a.p*b.p,{k:a.e.get(k,0)+b.e.get(k,0) for k in {**a.e,**b.e}})
    def __add__(a,b):
        e={k:max(a.e.get(k,0),b.e.get(k,0)) for k in {**a.e,**b.e}}
        def up(x):
            p=x.p
            for k,v in e.items():
                if v>x.e.get(k,0): p*=Q.T[k]**(v-x.e.get(k,0))
            return p
        return Q(up(a)+up(b),e)
    def __pow__(a,k): return Q(a.p**k,{q:v*k for q,v in a.e.items()})
    def __sub__(a,b): return a+Q(-b.p,b.e)
def inv(p):
    if p==one: return Q(one)
    k=str(p); Q.T[k]=p; return Q(one,{k:1})
ev=lambda s:zero+eval(s.replace('^','**'),{'__builtins__':{}},X)
def quo(s):
    """num/den strings of the file: '(..)' or '(..)/(..)'"""
    if ')/(' in s: a,b=s.split(')/('); return Q(ev(a[1:]))*inv(ev(b[:-1]))
    return Q(ev(s))
def terms(sec):
    out=[]; B=open(H+'/inp/m3/densities.txt').read().split('## ')
    b=next(x for x in B if x.startswith(sec+'\n')).split('\n',1)[1]
    for m in re.finditer(r"^(\w+) sign (\S+) c (\S+) nu (.*?) *\n *U: *(.*?) *\n *E: *(.*?) *\n *vars: *(.*?) *\n *M: *(.*?) *$",b,re.M):
        nm,sg,c,nu,U,E,v,M=m.groups(); u=one
        for q in U.split(' ; '): u*=ev(q)
        e=Q(zero)
        for q in re.split(r"(?<=\)) \+ (?=\()",E): e=e+quo(q)
        out.append((nm,int(sg)*fmpq(*map(int,(c+'/1').split('/')[:2])),eval(nu),u,e,{k:quo(q) for k,q in eval(v).items()},M))
    return out
def value(M,v,pre):
    """M as printed: sum of monomials c*x^k*...; substituted"""
    r=Q(zero); s=M.replace(' - ',' + -'); by={}
    for t in s.split(' + '):
        c=fmpq(1); k={}; dp=0
        if t[0]=='-': c=-c; t=t[1:]
        for f in t.split('*'):
            b,_,e=f.partition('^'); e=int(e or 1)
            if b=='d': dp=e
            elif b in v: k[b]=e
            else: assert e==1; a,_,q=b.partition('/'); c*=fmpq(int(a),int(q or 1))
        by.setdefault(tuple(sorted(k.items())),{})[dp]=c
    for k,co in by.items():
        t=Q(sum((X['d']**j*z for j,z in co.items()),zero)*pre)
        for b,e in k: t=t*v[b]**e
        r=r+t
    return r
pol=lambda p:sum((R.from_dict({tuple(e)+(0,):c}) for e,c in p),zero)
def jterm(J,x):
    P=[pol(p) for p in J['P']]; u=P[x['u']]; e=Q(zero)
    for a,b in x['ex']: e=e+Q(P[a])*inv(P[b])
    at=[Q(pol(a))*inv(P[b]) for a,b in J['atoms']]; r=Q(zero)
    for co,m in x['num']:
        t=Q(sum((X['d']**j*z for j,z in enumerate(co)),zero))
        for a,k in m: t=t*at[a]**k
        r=r+t
    return u,e,r
def compare(J,T,names=None):
    bad=[]
    if [t[0] for t in T]!=[x['name'] for x in J['terms']]: return ['names']
    for t,x in zip(T,J['terms']):
        if names and x['name'] not in names: continue
        u,e,r=jterm(J,x)
        if [t[2][l] for l in LN]!=J['nu']: bad.append((x['name'],'nu'))
        if u!=t[3]: bad.append((x['name'],'U'))
        if (e-t[4]).p!=0: bad.append((x['name'],'E'))
        if (r-value(t[6],t[5],t[1]*J['scale'])).p!=0: bad.append((x['name'],'num'))
    return bad
if __name__=='__main__':
    T=terms(kd+' f2a'); b=compare(J,T); print(kd,'f2a: terms',len(T),'JSON = scale * densities.txt with scale',J['scale'],', d a variable:','EQUAL' if not b else b)
    if 'ctrl' in sys.argv:
        rnd=random.Random(3); hit={}
        for k in range(120):
            K=json.loads(json.dumps(J)); x=rnd.choice(K['terms']); kind=('coeff +1','sign of a monomial','monomial left out','atom exponent +1','atom exchanged','coefficient times (d-3)','exponent piece left out','U replaced','polynomial coefficient +1','atom numerator +monomial')[k%10]; nm=x['name']; m=rnd.choice(x['num'])
            if kind=='coeff +1': m[0][rnd.randrange(len(m[0]))]+=1
            elif kind=='sign of a monomial': m[0]=[-c for c in m[0]]
            elif kind=='monomial left out': x['num'].remove(m)
            elif kind=='atom exponent +1':
                if not m[1]: m[1]=[[0,1]]
                else: rnd.choice(m[1])[1]+=1
            elif kind=='atom exchanged': 
                if not m[1]: continue
                a=rnd.choice(m[1]); a[0]=(a[0]+1)%len(K['atoms'])
            elif kind=='coefficient times (d-3)': c=m[0]; m[0]=[(c[i-1] if i else 0)-3*(c[i] if i<len(c) else 0) for i in range(len(c)+1)]     # invisible at d=4
            elif kind=='exponent piece left out': x['ex'].pop()
            elif kind=='U replaced': x['u']=(x['u']+1)%len(K['P'])
            elif kind=='polynomial coefficient +1':
                i=rnd.choice([x['u']]+[q for e in x['ex'] for q in e]); rnd.choice(K['P'][i])[1]+=1
            else:
                if not m[1]: continue
                a=K['atoms'][rnd.choice(m[1])[0]]; a[0].append([[1]*n,1])
            z=hit.setdefault(kind,[0,0]); z[1]+=1; z[0]+=bool(compare(K,T,[nm]))
        print('controls (altered / found):',{k:'%d/%d'%tuple(v) for k,v in hit.items()})
