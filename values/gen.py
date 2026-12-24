"""Own natural Feynman densities (d=4) of F2 for a chain word, no label tables. python gen.py NAME -> table file.
F2 projector (Barbieri-Remiddi, zero momentum transfer): Tr{[g_mu-4p_mu p/-3p_mu]V^mu + (1/4)(p/+1)[g_mu,g_nu](p/+1)T^{mu nu}}, T=dV/dDelta, T by completing the square in Delta: slot momentum = y_e p + Z Delta + eta.
Vertex blocks only (families a,c,d,f; 2-loop 2a; 1-loop). Trace: Chisholm identities in d=4."""
import sys,itertools,functools
W={'1':[0,0],'2a':[0,1,0,1],'2b':[0,1,1,0],'a':[0,1,0,2,1,2],'c':[0,1,2,0,1,2],'d':[0,1,2,0,2,1],'f':[0,1,2,1,0,2]}
nm=sys.argv[1]; w=W[nm]; n=len(w)//2; ns=2*n-1
# momenta of segments; k_i = photon momentum taken by the electron, all in +, external p
seg=[]; op=set()
for v in w[:-1]:
    op^={v}; seg.append(tuple(int(i in op) for i in range(n)))
lines=sorted(set(seg),key=seg.index); ln=[lines.index(s) for s in seg]; NE=len(lines)
@functools.lru_cache(None)
def tr(word):
    """word: tuple of 'p' or integer index labels (each twice). trace/4 with p^2=1"""
    # reduce pp adjacent (cyclic)
    L=list(word)
    if len(L)%2: return 0
    if not L: return 1
    for i in range(len(L)):
        j=(i+1)%len(L)
        if L[i]==L[j] and len(L)>1:
            r=[x for k,x in enumerate(L) if k not in (i,j)]; return (1 if L[i]=='p' else 4)*tr(canon(r))
    # contract shortest index pair
    best=None; m=len(L)
    for a in {x for x in L if x!='p'}:
        i,j=[k for k,x in enumerate(L) if x==a]
        for s,l in ((i,j-i-1),(j,m-(j-i)-1)):
            if best is None or l<best[1]: best=(s,l)
    if best is None: return 1   # only p's, even: handled above
    s,l=best; M=L[s:]+L[:s]; S=M[1:1+l]; R=M[2+l:]
    if l%2: return -2*tr(canon(S[::-1]+R))
    b=S[-1]; Sp=S[:-1]; return 2*(tr(canon([b]+Sp+R))+tr(canon(Sp[::-1]+[b]+R)))
def canon(L):
    d={}; r=[]
    for x in L:
        if x=='p': r.append('p')
        else: r.append(d.setdefault(x,len(d)))
    return tuple(r)
def pairings(S):
    if not S: yield (); return
    a=S[0]
    yield from pairings(S[1:])
    for i in range(1,len(S)):
        for q in pairings(S[1:i]+S[i+1:]): yield ((a,S[i]),)+q
from fractions import Fraction as Fr
tab={}
def chain(tokens,pre,co,z=None):
    """tokens: list of vertex index or ('S',line); pre: list of (coef, prefix word); accumulates monomials: key=(ins count per line, ypow per line, pairs)"""
    pos=[i for i,t in enumerate(tokens) if isinstance(t,tuple)]; le={i:tokens[i][1] for i in pos}; cnt=[0]*NE
    for i in pos: cnt[le[i]]+=1
    if z is not None: cnt[z[1]]+=1
    for prs in pairings(pos):
        paired={i for q in prs for i in q}; free=[i for i in pos if i not in paired]; lab={}
        for zz,(i,j) in enumerate(prs): lab[i]=lab[j]=1000+zz
        for ch in itertools.product((0,1),repeat=len(free)):
            wd=[]; yp=[0]*NE; c={i:x for i,x in zip(free,ch)}
            for i,t in enumerate(tokens):
                if i in lab: wd.append(lab[i])
                elif i in c:
                    if c[i]: wd.append('p'); yp[le[i]]+=1
                else: wd.append(t)
            v=sum(cf*tr(canon(list(pw)+wd)) for cf,pw in pre if (len(pw)+len(wd))%2==0)
            if v: k=(tuple(cnt),tuple(yp),tuple(sorted(tuple(sorted((le[i],le[j]))) for i,j in prs)),z); tab[k]=tab.get(k,0)+co*v*(-1)**len(prs)
MU,NU=100,101
def build(s,ins):  # word with insertions: ins list of (segment, order) tokens in segment
    t=[]
    for i,v in enumerate(w):
        t.append(v)
        if i<ns:
            t.append(('S',ln[i]))
            for x in ins.get(i,[]): t+= [x,('S',ln[i])]
    return t
# V part: [g_mu - 4 p_mu p/ - 3 p_mu]: p_mu contracted into the chain => insertion 'p'
for s in range(ns):
    chain(build(s,{s:[MU]}),[(1,[MU])],Fr(1)); chain(build(s,{s:['p']}),[(-4,['p']),(-3,[])],Fr(1))
pj=[]
for a in ([],['p']):
    for b in ([],['p']): pj+=[(1,a+[MU,NU]+b),(-1,a+[NU,MU]+b)]
sb=[]   # per mu segment: mean sigma of each line
for s in range(ns):
    t=build(s,{s:[MU]}); mu=t.index(MU); sl=[i for i,x in enumerate(t) if isinstance(x,tuple)]
    sb.append([sum((1 if i<mu else -1) for i in sl if t[i][1]==l)/max(1,sum(1 for i in sl if t[i][1]==l)) for l in range(NE)])
    for i in sl: chain(t[:i]+[NU]+t[i+1:],pj,Fr(1,4),(s,t[i][1],1 if i<mu else -1))
tab={k:v for k,v in tab.items() if v}
print(nm,'segments',seg,'lines',lines,'monomials',len(tab),'words',tr.cache_info().currsize,file=sys.stderr)
# forests of vertex blocks: block = set of photons whose vertices with ONE extra... consecutive segments range
def blocks():
    r=[]
    for i in range(ns):
        for j in range(i+1,ns):       # segments i..j, vertices i..j+1
            if j-i+1==ns: continue
            vs=w[i:j+2]; full=[x for x in set(vs) if vs.count(x)==2]
            if 2*len(full)==len(vs)-1 and full:
                r.append((tuple(range(i,j+1)),frozenset(full)))
    return [b for b in r if len(b[0])==2*len(b[1])]
B=blocks(); print('vertex blocks (segments, photons)',B,file=sys.stderr)
fo=[()]
for k in (1,2,3):
    for c in itertools.combinations(B,k):
        if all(set(a[0])<set(b[0]) or set(b[0])<set(a[0]) or (not set(a[0])&set(b[0]) and not a[1]&b[1]) for a,b in itertools.combinations(c,2)): fo.append(c)
print('forests',len(fo),[[b[1] for b in f] for f in fo],file=sys.stderr)
out=[]; out.append(f'{n} {NE} {len(fo)}')
for l in lines: out.append(' '.join(map(str,l)))
for r in sb: out.append(' '.join(map(repr,r)))
for f in fo:
    lev=[]; phl=[]    # smallest block of each line/photon, 0 = outside
    order=sorted(range(len(f)),key=lambda q:-len(f[q][0]))
    fs=[f[q] for q in order]
    for l in range(NE):
        sg=[i for i in range(ns) if ln[i]==l]; q=0
        for z,b in enumerate(fs):
            if any(i in b[0] for i in sg): assert all(i in b[0] for i in sg); q=z+1
        lev.append(q)
    for g in range(n):
        q=0
        for z,b in enumerate(fs):
            if g in b[1]: q=z+1
        phl.append(q)
    # momentum of a line at level q: only photons of level q
    T=[(c,y,p,z,v) for (c,y,p,z),v in tab.items() if (z is None or lev[z[1]]==0) and all((c[l]==1 or False) and y[l]==0 for l in range(NE) if lev[l]) and all(lev[a]==lev[b] for a,b in p) and all(sum((a==l)+(b==l) for a,b in p)==1 for l in range(NE) if lev[l])]
    out.append(f'{(-1)**len(f)} {len(T)} '+' '.join(map(str,lev))+' '+' '.join(map(str,phl)))
    for c,y,p,z,v in T: out.append(' '.join(map(str,c))+' '+' '.join(map(str,y))+f' {len(p)} '+' '.join(f'{a} {b}' for a,b in p)+(' -1 0 0' if z is None else ' %d %d %d'%z)+f' {float(v)!r}')
open(f'T_{nm}.txt','w').write('\n'.join(out)+'\n')
