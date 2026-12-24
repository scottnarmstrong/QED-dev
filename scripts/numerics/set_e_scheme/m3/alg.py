"""M3: own d-dimensional traces and Gaussian means for the two-loop chains f2a (crossed), f2b (rainbow).
Euclidean denominators: K0=k0^2, K1=k1^2, D3:(p+k0)^2+1, D5:(p+k1)^2+1, D4:(p+k0+k1)^2+1, p^2=-1 (Euclid)."""
from flint import fmpq_mpoly_ctx, Ordering, fmpq
import functools, itertools
names=['K0','K1','D3','D4','D5','s00','s01','s11','p0','p1','y0','y1','r00','r01','r11','d']
C=fmpq_mpoly_ctx.get(names,Ordering.degrevlex); G=dict(zip(names,C.gens())); g=lambda n:G[n]
ONE=C.constant(1); ZERO=C.constant(0); d=G['d']; H2=fmpq(1,2)
# Minkowski scalar products (p^2=1) of the line momenta in terms of the denominators
K0,K1,D3,D4,D5=(G[n] for n in names[:5])
dot={}
def setd(a,b,v): dot[a,b]=v; dot[b,a]=v
setd('p','p',ONE); setd('3','3',1-D3); setd('5','5',1-D5); setd('4','4',1-D4)
setd('3','p',(1-D3+1+K0)*H2); setd('5','p',(1-D5+1+K1)*H2)
# q4=q3+q5-p
q35=((1-D4)-(1-D3)-(1-D5)-1+2*dot['3','p']+2*dot['5','p'])*H2; setd('3','5',q35)
setd('4','p',dot['3','p']+dot['5','p']-1); setd('4','3',dot['3','3']+q35-dot['3','p']); setd('4','5',dot['5','5']+q35-dot['5','p'])
@functools.lru_cache(None)
def trace(s):
    """trace (normalised tr 1=4) of a tuple of tokens: vectors 'p','3','4','5' and paired indices (lower-case greek letters)"""
    n=len(s)
    if n%2: return ZERO
    if n==0: return C.constant(4)
    # contracted pair: closest (cyclically inside the tuple)
    pos={}; best=None
    for i,t in enumerate(s):
        if t in 'abm':
            if t in pos:
                if best is None or i-pos[t]<best[1]-best[0]: best=(pos[t],i)
            else: pos[t]=i
    if best:
        i,j=best; X=s[i+1:j]; m=len(X); pre,post=s[:i],s[j+1:]
        r=trace(pre+X+post)*d*(-1)**m
        for k in range(m): r+=trace(pre+(X[k],)+X[:k]+X[k+1:]+post)*2*(-1)**(m-1-k)
        return r
    r=ZERO
    for k in range(1,n): r+=dot[s[0],s[k]]*trace(s[1:k]+s[k+1:])*(-1)**(k-1)
    return r
def chain(toks):
    """toks: list; 'H' = p-slash+1, ('S',q) = q-slash+1, other strings literal, '1' identity; returns trace"""
    opts=[]
    for t in toks:
        if t=='H': opts.append((('p',),()))
        elif isinstance(t,tuple): opts.append(((t[1],),()))
        elif t=='1': opts.append(((),))
        else: opts.append(((t,),))
    r=ZERO
    for c in itertools.product(*opts): r+=trace(tuple(x for y in c for x in y))
    return r
S=lambda q:('S',q)
def ins(chainl,q):  # insertion of external gamma_mu on line q
    i=chainl.index(S(q)); return chainl[:i+1]+['m']+chainl[i:]
def lam(P,L):  # Minkowski denominators P^2-1=-D: one factor -1 per propagator line; photon 1/k^2=-1/K
    return P*(-1)**L
def F1_2a():
    c=['a',S('3'),'b',S('4'),'a',S('5'),'b']; N=ZERO
    D={'3':D3,'4':D4,'5':D5}
    for q in '345':
        t=chain(['H','m','H']+ins(c,q)); 
        N+=t*functools.reduce(lambda x,y:x*y,[D[z] for z in '345' if z!=q])
    return N   # parent (K0,K1,D3,D4,D5)=(1,1,2,2,2)
def F1_2b(mass=False):
    # rainbow: a 3 b 4 b 3 a ; parent (1,1,3,2) in (K0,K1,D3,D4); D5 = irreducible
    c=['a',S('3'),'b',S('4'),'b',S('3'),'a']; N=ZERO
    a1=['a',S('3'),'m',S('3'),'b',S('4'),'b',S('3'),'a']; a2=['a',S('3'),'b',S('4'),'b',S('3'),'m',S('3'),'a']; a3=['a',S('3'),'b',S('4'),'m',S('4'),'b',S('3'),'a']
    pre=['H','m','H']
    return (chain(pre+a1)+chain(pre+a2))*D4+chain(pre+a3)*D3
def S_2a(): return chain(['H','a',S('3'),'b',S('4'),'a',S('5'),'b'])       # parent (1,1,1,1,1)
def S_2b(): return chain(['H','a',S('3'),'b',S('4'),'b',S('3'),'a'])*D4    # parent (1,1,2,2)
# one-loop chains with unit insertion ( A contracted to a unit matrix )
def F1_ins():  # parent (K0,D3)=(1,3)
    pre=['H','m','H']; return chain(pre+['a',S('3'),'m',S('3'),'1',S('3'),'a'])+chain(pre+['a',S('3'),'1',S('3'),'m',S('3'),'a'])
def F1_G():    # no insertion, (1,2)
    return chain(['H','m','H','a',S('3'),'m',S('3'),'a'])
def S_ins(): return chain(['H','a',S('3'),'1',S('3'),'a'])                  # (1,2)
def S_G(): return chain(['H','a',S('3'),'a'])                               # (1,1)
