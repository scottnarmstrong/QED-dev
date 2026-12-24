"""Compare a density file in the format of SetEThmRDefs (Data) with fhSharp: exact, d symbolic, class by class, for any choice of atoms and any splitting of terms.
Usage: python3 cmp_h.py FILE [scale]    FILE: json with keys P, atoms, nu, terms (as f3i.json) or a Lean file with `def data : Data := <...>` ; scale: Data.dens = scale * fhSharp (default: key scale, else determined).
Method.  A class is (m1,m2) in {K,F,S}^2 = (U, exponent) as functions of alpha.  In class (m1,m2) use the coordinates W1 = a1+a4, x1 = a4/W1, W2 = a2+a5, x2 = a5/W2, R = a0+b, y = b/R with
b = a3 + sum over K-blocks of x(1-x)W.  All alpha are POLYNOMIALS in them (birational), so every atom N/P is a quotient of polynomials, and the class sums are compared as rational functions: no sampling.
Every data term must have U and exponent of one of the nine classes (identities of rational functions of alpha); otherwise it is reported as UNKNOWN CLASS and the file is rejected."""
import json,sys,re,ast,time
from lean_h import *
C=fmpq_mpoly_ctx.get(['W1','x1','W2','x2','R','y','d'],Ordering.degrevlex); W1,X1,W2,X2,R_,Y_,D_=C.gens(); c0,c1=C.constant(0),C.constant(1)
A=fmpq_mpoly_ctx.get(['a%d'%i for i in range(6)],Ordering.degrevlex); a=A.gens(); A0,A1=A.constant(0),A.constant(1)
CLS=[(p,q) for p in 'KFS' for q in 'KFS']; NU=[1,1,1,4,2,2]
def coords(m):
    b=Y_*R_; dl=c0
    if m[0]=='K': dl=dl+X1*(1-X1)*W1
    if m[1]=='K': dl=dl+X2*(1-X2)*W2
    return [(1-Y_)*R_,(1-X1)*W1,(1-X2)*W2,b-dl,X1*W1,X2*W2]
CO={m:coords(m) for m in CLS}
def inv_ok(m):
    """the coordinates invert the definition of the block variables"""
    q=CO[m]; dl=(X1*(1-X1)*W1 if m[0]=='K' else c0)+(X2*(1-X2)*W2 if m[1]=='K' else c0); return q[1]+q[4]==W1 and q[2]+q[5]==W2 and q[0]+q[3]+dl==R_ and q[3]+dl==Y_*R_ and q[4]==X1*W1
assert all(map(inv_ok,CLS))
class F:
    """quotient n/m of polynomials of the ring C, reduced"""
    __slots__=('n','m')
    def __init__(s,n,m=c1):
        g=n.gcd(m) if m!=1 else c1
        if g!=1: n,m=n//g,m//g
        s.n,s.m=n,m
    def __add__(s,o): return F(s.n+o.n,s.m) if s.m==o.m else F(s.n*o.m+o.n*s.m,s.m*o.m)
    def __mul__(s,o): return F(s.n*o.n,s.m*o.m)
    def __eq__(s,o): return s.n*o.m==o.n*s.m
def UE(m):
    """U and exponent of the class in the coordinates (fhU, fhE)"""
    E=Y_**2*R_+(X1**2*W1 if m[0]!='S' else (1-X1)*W1)+(X2**2*W2 if m[1]!='S' else (1-X2)*W2); return W1*W2*R_,E
def lean_class(P):
    """class numerator (object of lean_h) after the outer mean, as a quotient"""
    Q=mean(P); k1=k2=k3=0; T=[]
    for e,c in Q.to_dict().items():      # w1,x1,w2,x2,r,y,e1,e2,d ; w = 1/W, r = 1/R, e = x(1-x)W
        e=list(map(int,e)); T.append((e,c)); k1=max(k1,e[0]-e[6]); k2=max(k2,e[2]-e[7]); k3=max(k3,e[4])
    parts={}
    for e,c in T: parts.setdefault((e[6],e[7]),{})[(k1-e[0]+e[6],e[1],k2-e[2]+e[7],e[3],k3-e[4],e[5],e[8])]=c
    n=c0
    for (p,q),D in parts.items(): n=n+C.from_dict(D)*(X1*(1-X1))**p*(X2*(1-X2))**q
    return F(n,W1**k1*W2**k2*R_**k3)
def load(fn):
    s=open(fn).read()
    if fn.endswith('.lean'):
        i=re.search(r': (?:ThmR\.)?Data :=\s*',s).end(); assert s[i]=='⟨',"expected an anonymous constructor after `Data :=`"; k=0
        for j in range(i,len(s)):
            k+=(s[j]=='⟨')-(s[j]=='⟩')
            if k==0: break
        P,at,nu,tm=ast.literal_eval(re.sub(r'\s+',' ',s[i:j+1].replace('⟨','[').replace('⟩',']'))); return dict(P=P,atoms=at,nu=nu,terms=[dict(u=t[0],ex=t[1],num=t[2]) for t in tm])
    return json.load(open(fn))
def pol(p,ctx,v):
    n=len(v); D={}
    for e,c in p:
        e=list(e); assert not any(e[n:]),'variable beyond the parameters'
        k=tuple((e+[0]*n)[:n]); D[k]=D.get(k,0)+c
    return ctx.from_dict({k:fmpq(c) for k,c in D.items() if c})
def tree(L):
    L=list(L)
    while len(L)>1: L=[L[i]+L[i+1] if i+1<len(L) else L[i] for i in range(0,len(L),2)]
    return L[0] if L else c0
def term_value(num,at):
    """sum of coef(d) prod atoms^k as one quotient; the denominators are split into irreducible factors"""
    fac={}; dv={}
    for i in {i for _,m in num for i,k in m}:
        u,fs=at[i].m.factor(); v={}
        for f,k in fs:
            key=str(f); fac[key]=f; v[key]=v.get(key,0)+int(k)
        dv[i]=(at[i].n*(1/fmpq(u)),v)
    mx={}; rows=[]
    for co,m in num:
        v={}
        for i,k in m:
            for f,n in dv[i][1].items(): v[f]=v.get(f,0)+n*k
        rows.append(v)
        for f,n in v.items(): mx[f]=max(mx.get(f,0),n)
    pw={}
    def P(b,g,k):
        if (b,k) not in pw: pw[b,k]=g**k
        return pw[b,k]
    L=[]
    for (co,m),v in zip(num,rows):
        t=tree([fmpq(c)*D_**n for n,c in enumerate(co) if c])
        for i,k in m: t=t*P(('a',i),dv[i][0],k)
        for f,n in mx.items():
            if n>v.get(f,0): t=t*P(('f',f),fac[f],n-v.get(f,0))
        L.append(t)
    den=c1
    for f,n in mx.items(): den=den*fac[f]**n
    return F(tree(L),den)
def classify(J,t,PA,cache={}):
    """class of a data term, by its U and exponent as functions of alpha"""
    n=A0; m_=A1
    for i,j in t['ex']: n,m_=n*PA[j]+PA[i]*m_,m_*PA[j]
    for m in CLS:
        U,E=UE(m); q=CO[m]; u=PA[t['u']].compose(*q,ctx=C)
        if u==U and n.compose(*q,ctx=C)==E*m_.compose(*q,ctx=C): return m
    return None
def main(fn,scale=None,quiet=False):
    t0=time.time(); say=(lambda *k:None) if quiet else (lambda *k:print(*k,flush=True)); J=load(fn); PA=[pol(p,A,a) for p in J['P']]; scale=fmpq(scale) if scale is not None else (fmpq(J['scale']) if 'scale' in J else None)
    assert all(c>0 for p in PA for c in p.to_dict().values()),'P with a coefficient that is not positive'
    T=lean_terms(); L={m:lean_class(P) for m,P in total(T).items()}; pieces={(n,m):(sg,P) for n,(sg,o) in T.items() for m,P in o.items() if P!=0}; val={}; bad=[]; perterm=[]
    extra=[n-k for n,k in zip(J['nu'],NU)]; say('terms',len(J['terms']),'polynomials',len(PA),'atoms',len(J['atoms']),'nu',J['nu'],'' if not any(extra) else 'differs from fhNu: the factor prod alpha^(difference) is included')
    for k,t in enumerate(J['terms']):
        m=classify(J,t,PA)
        if m is None: bad.append(k); say('term',k,t.get('name',''),'UNKNOWN CLASS (U or exponent)'); continue
        q=CO[m]; at={i:F(pol(J['atoms'][i][0],A,a).compose(*q,ctx=C),PA[J['atoms'][i][1]].compose(*q,ctx=C)) for i in {i for _,z in t['num'] for i,_ in z}}; v=term_value(t['num'],at)
        for i,n in enumerate(extra):
            for _ in range(abs(n)): v=v*(F(q[i]) if n>0 else F(c1,q[i]))
        val.setdefault(m,[]).append(v); perterm.append((k,m,v))
    if scale is None:
        m=('K','K'); s=F(c0)
        for v in val.get(m,[]): s=s+v
        r=F(s.n*L[m].m,s.m*L[m].n); scale=r.n.leading_coefficient()/r.m.leading_coefficient() if r.n.is_constant() and r.m.is_constant() and r.n!=0 else fmpq(1); say('scale from class KK:',scale)
    ok=not bad
    for m in CLS:
        s=F(c0)
        for v in val.get(m,[]): s=s+v
        l=L.get(m,F(c0)); e=s==F(l.n*scale,l.m); ok&=e; say('class',''.join(m),'data terms',len(val.get(m,[])),'numerator terms',len(s.n),'EQUAL' if e else 'DIFFERENT: %d terms in the difference'%len((s.n*l.m-l.n*scale*s.m)))
    # which data terms are single Lean pieces, or sums of the pieces of a natural group
    grp={'C total':('C','CA','CB','CAB'),'C total + CD + CE':('C','CA','CB','CAB','CD','CE'),'AB - C total':('AB','C','CA','CB','CAB'),'AB, C, CD, CE (all)':('AB','C','CA','CB','CAB','CD','CE'),'CD + CE':('CD','CE'),'A + E':('A','E'),'B + D':('B','D')}; cand={}
    for (n,m),(sg,P) in pieces.items(): cand.setdefault(m,[]).append((n,lean_class(sg*P)))
    for g,ns in grp.items():
        for m,P in total(T,ns).items(): cand.setdefault(m,[]).append((g,lean_class(P)))
    for k,m,v in perterm:
        hit=[n for n,l in cand.get(m,[]) if v==F(l.n*scale,l.m)]; say('   data term',k,J['terms'][k].get('name',''),'class',''.join(m),'monomials',len(J['terms'][k]['num']),'=',hit[0] if hit else 'no single Lean piece (only the class sum counts)')
    say('RESULT',('Data.dens = %s * fhSharp, exactly'%scale) if ok else 'NOT EQUAL','|',round(time.time()-t0,1),'s'); return ok
if __name__=='__main__': sys.exit(0 if main(sys.argv[1],sys.argv[2] if len(sys.argv)>2 else None) else 1)
