"""(Copy of ../../lower/num2l.py.)  Own numerators of f1, f2a, f2b (F1, F2, self-energy; with unit mass insertions), d SYMBOLIC, exact.  Pure Clifford algebra.
Euclidean denominators K0=k0^2,K1=k1^2,D3=(p+k0)^2+1,D4=(p+k0+k1)^2+1,D5=(p+k1)^2+1, p^2=-1 (Euclid).  Each photon gives the factor -1 (g_ab, mostly minus)."""
import sys,os,functools,itertools
from flint import fmpq_mpoly_ctx,Ordering,fmpq
R=fmpq_mpoly_ctx.get(['d','K0','K1','D3','D4','D5'],Ordering.degrevlex); d,K0,K1,D3,D4,D5=R.gens(); ONE=R.constant(1); Z=R.constant(0); h=fmpq(1,2)
DEN={'0':K0,'1':K1,'3':D3,'4':D4,'5':D5}
# Minkowski products of p, 3=p+k0, 4=p+k0+k1, 5=p+k1
q2={'p':ONE,'3':1-D3,'4':1-D4,'5':1-D5}; k00=-K0; k11=-K1
dot={}
def sd(a,b,v): dot[a,b]=v; dot[b,a]=v
for a,v in q2.items(): sd(a,a,v)
pk0=(q2['3']-1-k00)*h; pk1=(q2['5']-1-k11)*h; k01=(q2['4']-1-k00-k11)*h-pk0-pk1
sd('p','3',1+pk0); sd('p','5',1+pk1); sd('p','4',1+pk0+pk1); sd('3','5',1+pk0+pk1+k01); sd('3','4',q2['3']+pk1+k01); sd('4','5',q2['5']+pk0+k01)
IDX='abcdefgxyzm'.replace('p','')
@functools.lru_cache(None)
def tr(s):
    n=len(s)
    if n%2: return Z
    if not n: return R.constant(4)
    pos={};b=None
    for i,t in enumerate(s):
        if t in IDX:
            if t in pos and (b is None or i-pos[t]<b[1]-b[0]): b=(pos[t],i)
            pos.setdefault(t,i)
    if b:
        A,X,B=s[:b[0]],s[b[0]+1:b[1]],s[b[1]+1:]; m=len(X); r=tr(A+X+B)*d*(-1)**m
        for k in range(m): r+=tr(A+X[k]+X[:k]+X[k+1:]+B)*2*(-1)**(m-1-k)
        return r
    return sum((dot[s[0],s[k]]*tr(s[1:k]+s[k+1:])*(-1)**(k-1) for k in range(1,n)),Z)
def ev(w):
    w=[t for t in w if t]; ix=[i for i,t in enumerate(w) if t[0]=='S']; r=Z
    for c in itertools.product((0,1),repeat=len(ix)):
        s='';k=0
        for t in w:
            if t[0]=='S':
                if c[k]: s+=t[1]
                k+=1
            else: s+=t
        r+=tr(s)
    return r
CH={'1a':(['x','3','x'],1),'2a':(['x','3','y','4','x','5','y'],2),'2b':(['x','3','y','4','y','3','x'],2)}
class Q(dict):      # sum of poly / prod D^n
    def put(s,n,v): s[n]=s.get(n,Z)+v
def exps(lines): return tuple(lines.count(c) for c in '01345')
def numer(g,kind,ins=0):
    """sum over positions of mu (kind t,p) and of ins unit mass insertions; result {denominator exponents (K0,K1,D3,D4,D5): polynomial}"""
    base,nph=CH[g]; ph=['0','1'][:nph]; out=Q(); sg=(-1)**nph
    words=[base]
    for _ in range(ins): words=[w[:i+1]+['']+w[i:] for w in words for i in range(1,len(w),2)]   # ordered insertion: every sequence q '' q ; each distinct placement counted once below
    words=[list(w) for w in sorted({tuple(w) for w in words})]
    def exp(ws):
        full=[]
        for w in ws:
            for i in range(1,len(w),2): full.append((w[:i+1]+['m']+w[i:],i+1))
        return full
    S=lambda w:['S'+t if t in '345' and t else t for t in w]
    if kind=='S':
        for w in words: out.put(exps(ph+[t for t in w if t and t in '345']),ev(['Sp']+S(w))*sg)
        return out
    # place mu into words WITHOUT insertion first, then insert, so that all relative orders occur once
    W=[]
    b=[(base[:i+1]+['m']+base[i:]) for i in range(1,len(base),2)]
    for _ in range(ins): b=[w[:i+1]+['']+w[i:] for w in b for i in range(1,len(w),2)]
    for w in sorted({tuple(w) for w in b}): W.append(list(w))
    for w in W:
        den=exps(ph+[t for t in w if t and t in '345']); j=w.index('m'); V=S(w)
        t1=ev(['Sp','m','Sp']+V)*sg
        if kind=='t': out.put(den,t1); continue
        def B(pre,al,post,x): return ev(pre+['m',al]+post+x)-ev(pre+[al,'m']+post+x)
        v=-(d-1)**2*t1
        t2=lambda al:B(['Sp'],al,[al],V)-B([al],al,['Sp'],V)
        v+=(t2('e')-t2('p'))*h*sg; out.put(den,v)
        for i in range(1,len(w),2):      # string is written left (outgoing) to right; incoming side = right of m
            t3=lambda al:B(['Sp'],al,['Sp'],V[:i]+[V[i],al,V[i]]+V[i+1:])
            x=(t3('e')-t3('p'))*h*sg; dn=list(den); dn['01345'.index(w[i])]+=1
            out.put(tuple(dn),-x if i>j else x)
    return out
def common(o):
    hi=[max(n[i] for n in o) for i in range(5)]; g=[K0,K1,D3,D4,D5]; r=Z
    for n,v in o.items():
        for i in range(5): v=v*g[i]**(hi[i]-n[i])
        r+=v
    # cancel common powers
    for i in range(5):
        while hi[i]>0 and r!=0:
            q,m=divmod(r,g[i])
            if m!=0: break
            r=q; hi[i]-=1
    return tuple(hi),r
