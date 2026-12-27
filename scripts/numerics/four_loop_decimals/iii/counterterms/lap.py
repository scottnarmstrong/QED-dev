"""The relations of the factors (integration by parts, changes of the momenta), the vanishing labels, the order of the
labels and the masters."""
import sys,random,itertools,time
from targets import *
p=(1<<61)-1; random.seed(5); D0,T0=random.randrange(p),random.randrange(p)
def ev(q): return sum(c*pow(D0,a,p)*pow(T0,b,p) for (a,b),c in q.items())%p
def iszero(M,k,n,memo={}):
    I=tuple(i for i in range(M.S[k][0]) if n[i]>0); key=(id(M),k,I)
    if key not in memo:
        V=M.S[k][2]; L=M.L; z=rank([V[i][2][:L] for i in I])<L if I else True
        if not z:
            for i in I:
                if V[i][:2]==(0,0) and rank([V[j][2][:L] for j in I if j!=i])<L: z=True
        memo[key]=z
    return memo[key]
def seeds(M,k,dots,num):
    N,Mm,_=M.S[k]; K=N+Mm
    for r in range(M.L,N+1):
        for I in itertools.combinations(range(N),r):
            n0=[int(i in I) for i in range(K)]
            if iszero(M,k,n0): continue
            rest=[i for i in range(K) if i not in I]
            for a in range((dots if r>M.L or M.L==1 else 4)+1):
                for c in itertools.combinations_with_replacement(I,a):
                    for b in range(num+1 if rest else 1):
                        for e in itertools.combinations_with_replacement(rest,b):
                            n=list(n0)
                            for x in c: n[x]+=1
                            for x in e: n[x]-=1
                            yield tuple(n)
def order(M):
    def key(l):
        k,n=l; N=M.S[k][0]; pos=[x for x in n[:N] if x>0]; I=tuple(int(x>0) for x in n[:N]); dots=sum(pos)-len(pos); num=-sum(x for x in n if x<0)
        return (len(pos),PRI.get(k,k),I,dots+num,num,dots,max(pos,default=0),n)
    return key
PRI={0:1,3:0,1:2,2:3,4:0,5:1}
def relations(M,secs,dots,num,links):
    out=[]
    for k in secs:
        for n in seeds(M,k,dots,num):
            for i in range(M.L):
                for j in range(M.L+1): out.append((('ibp',k,n,i,j),{(k,x):p for x,p in M.ibp(k,n,i,j).items()}))
            for k1,k2,full in links:
                if k1!=k: continue
                for ri,(r,I) in enumerate(routes(M,k1,k2)):
                    if any(n[h]>0 for h in range(M.nv(k1)) if r[0][h][0]=='l'): continue
                    if any(x[0]=='l' and False for x in r[0]): continue
                    im={(k2,x):p for x,p in M.image(r,k1,k2,n).items()}
                    M.ad2(im,(k,n),{(0,0):-1}); im={x:p for x,p in im.items() if p}
                    if im: out.append((('sym',k1,k2,ri,n),im))
    return out
def ad2(o,l,p):
    q=o.setdefault(l,{})
    for m,c in p.items():
        q[m]=q.get(m,0)+c
        if not q[m]: del q[m]
Model.ad2=staticmethod(ad2)
_r={}
def routes(M,k1,k2):
    """routes of the Lean format: every line of k2 comes from a line of k1"""
    if (id(M),k1,k2) not in _r:
        o=[]
        for I in itertools.combinations(range(M.S[k1][0]),M.S[k2][0]):
            seen=set()
            for r in M.route(k1,k2,I):
                key=repr([x if x[0]=='k' else x for x in r[0]])
                if key in seen: continue
                seen.add(key)
                if k1==k2 and all(x==('k',h) for h,x in enumerate(r[0]) if h<M.S[k1][0]): continue
                o.append((r,I))
        _r[id(M),k1,k2]=o
    return _r[id(M),k1,k2]
PM=[(1,(0,0,3,0,3)),(1,(0,0,3,3,0)),(1,(0,0,0,3,3)),(1,(3,0,0,0,3)),(1,(3,0,0,3,0)),(1,(1,0,2,0,3)),(1,(1,0,2,3,0)),(1,(0,0,2,2,1)),(1,(2,0,0,2,1)),(1,(2,1,0,2,0)),(1,(3,1,0,2,0)),(1,(2,1,0,3,0)),(1,(1,0,1,2,1))]
P0=[(0,(0,0,3,0,3)),(0,(0,0,3,3,0)),(0,(1,1,0,1,0)),(0,(0,0,2,2,1))]
def pkey(M,pm):
    k0=order(M); ix={l:i for i,l in enumerate(pm)}
    return lambda l:(0,ix[l]) if l in ix else (1,)+k0(l)
DER={'dV':(1,(3,0,0,2,1)),'dM8':(1,(2,0,1,2,1)),'dS312':(1,(4,1,0,2,0)),'dS213':(1,(3,1,0,3,0))}
SIDES=(('M',(4,5,1,2),((2,1,1),(1,4,0),(2,5,0),(1,1,0),(4,4,0),(5,5,0)),PM),('0',(3,0),((0,3,0),(0,0,0),(3,3,0)),P0))
