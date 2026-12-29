"""regions.py LIST.ix OUT : behaviour of the functions at z -> -infinity from the regions of the integral (own program; growth.py of pilot3/set3 is not used).
F(z) = integral over four Euclidean loop momenta with electron mass 1 and p^2 = |z| =: t. Scaling all momenta by |p|: F = t^w Phi(1/t), w = 8 - sum(nu) + n, n = number of factors v.w (0, 1, 2).
Region S: the loop momenta of a flat S of the lines are soft (size of the mass), all others of size |p|. A line of S must be soft, so p does not lie in the span of S. S gains t^deg(S),
   deg(S) = sum of nu over S - 2 rank(S) - (number of soft vectors among the 2n vectors of the numerator)/2.          (S empty: 0)
Scales between mass and |p|: the exponent is linear along every chain of flats, so |F| <= const t^(w+a) (log t)^l, a = max deg(S), l = longest chain of flats that all have the maximal degree.
If a is half an odd integer, |F| <= t^(w+a) log^l together with integer powers of 1/t in the expansion gives floor(a); l is then counted over the flats with the same floor.
Test of the input on the way: deg(S) < 0 for every S of photon lines only (soft beyond the mass) and for the ultraviolet side.
OUT: k w a number l | host:mask kind powers numerator | free of p | the flats of maximal degree (masks), smallest and largest rank.   F = O(x^k log^l), x = -1/z, k = -w - floor(a)"""
import sys,re
from fractions import Fraction as Fr
T=open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/fourloop/traces/hosts.map')).read().split(); NF,L,N,n0=map(int,T[:4]); H=[]; q=4
for f in range(NF):
    D=[T[q+N*i:q+N*(i+1)] for i in range(N)]; q+=N*N; con=T[q:q+n0]; q+=n0; ls=[]
    # line = k^2 form: products k_i k_j (i<=j) in the order 00 01 02 03 11 .. 33, then k_i p
    pr=[(i,j) for i in range(4) for j in range(i,4)]
    for a in range(n0):
        c=[int(x) for x in D[a]]; m=[[0]*5 for _ in range(5)]
        for (i,j),x in zip(pr,c):
            m[i][j]+=x
            if i!=j: m[j][i]=m[i][j]
        i0=next(i for i in range(4) if m[i][i]); v=[1 if j==i0 else m[i0][j]//2 for j in range(4)]+[c[10+i0]//2]
        assert all(m[i][j]==(v[i]*v[j] if i==j else 2*v[i]*v[j]) for i in range(4) for j in range(4)) and all(c[10+i]==2*v[i]*v[4] for i in range(4))
        ls.append(tuple(v))
    H.append((ls,[int(x.split(':')[0]) for x in con]))
def red(v,B):
    v=list(v)
    for p,b in B:
        if v[p]: x=v[p]; v=[y-x*z for y,z in zip(v,b)]
    return v
def add(B,v):
    v=red(v,B); p=next((i for i,x in enumerate(v) if x),None)
    if p is None: return B
    x=Fr(v[p]); v=[y/x for y in v]; return [(r,[y-b[p]*z for y,z in zip(b,v)]) for r,b in B]+[(p,v)]
inn=lambda v,B: not any(red(v,B))
P=(0,0,0,0,1); FL={}
def flats(f,mask):
    """all flats S of the lines of the sector with p not in the span: (mask of the lines, basis)"""
    if (f,mask) in FL: return FL[f,mask]
    on=[a for a in range(n0) if mask>>a&1]; ls=H[f][0]; out={0:[]}; new=[0]
    while new:
        nx=[]
        for S in new:
            for a in on:
                if S>>a&1: continue
                B=add(out[S],ls[a])
                if inn(P,B): continue
                S2=sum(1<<b for b in on if inn(ls[b],B))
                if S2 not in out: out[S2]=B; nx.append(S2)
        new=nx
    FL[f,mask]=out; return out
vec=lambda s: tuple(int(x) for x in re.findall(r'[+-]\d|0',s))+(0,)
def study(t):
    f,mask,kind=int(t[2]),int(t[3]),t[4]; nu=[int(x) for x in t[6].split(',')]; assert mask==sum(1<<a for a in range(n0) if nu[a]>0) and min(nu)>=0
    n={'0':0,'C':1,'Q':2}[kind]; V=[vec(x) for x in t[7].split('.')]*n if n else []; w=8-sum(nu)+n; on=[a for a in range(n0) if nu[a]>0]; R={}
    for S,B in flats(f,mask).items(): R[S]=Fr(sum(nu[a] for a in on if S>>a&1)-2*len(B))-Fr(sum(inn(v,B) for v in V),2)
    a=max(R.values()); A=a.numerator//a.denominator; top=sorted((S for S in R if R[S].numerator//R[S].denominator==A),key=lambda S:bin(S).count('1')); ch={}
    for S in top: ch[S]=1+max((ch[X] for X in ch if X&S==X),default=0)
    l=max(ch.values())-1; ph=max((R[S] for S in R if S and all(H[f][1][b]==0 for b in on if S>>b&1)),default=Fr(-1))
    # ultraviolet: lines outside a flat G of the vectors without p are hard, G stays: degree of the rest = 2(4-rank G) + hard numerator vectors/2 - sum nu outside
    full=[]; 
    for a_ in on: full=add(full,H[f][0][a_][:4]+(0,))
    free=not any(inn(P,B2) for B2 in [allB(f,mask)]); rk=sorted(len(flats(f,mask)[S]) for S in top); return dict(k=-w-A,w=w,a=A,l=l,half=a!=A,top=top,rk=(rk[0],rk[-1]),free=free,ph=ph)
AB={}
def allB(f,mask):
    if (f,mask) not in AB:
        B=[]
        for a in range(n0):
            if mask>>a&1: B=add(B,H[f][0][a])
        AB[f,mask]=B
    return AB[f,mask]
if __name__=='__main__':
    Ls=[l.split() for l in open(sys.argv[1])]; o=open(sys.argv[2],'w'); X=[]
    for t in Ls:
        r=study(t); X.append(r); assert r['ph']<0,(t,r['ph'])
        o.write('%d %d %d %s %d | %s:%s %s %s %s | %s | %s | %d %d\n'%(r['k'],r['w'],r['a'],t[0],r['l'],t[2],t[3],t[4],t[6],t[7],'free' if r['free'] else ('half' if r['half'] else '-'),','.join(map(str,r['top'][:12])),*r['rk']))
    from collections import Counter
    print('functions',len(X),'k',sorted(Counter(r['k'] for r in X).items()),'logs',sorted(Counter(r['l'] for r in X).items()),'half-integer degree',sum(r['half'] for r in X),'free of p',sum(r['free'] for r in X))
