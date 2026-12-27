"""One- and two-loop factors of the counterterms: sectors as in Num/Ct/Sectors.lean, relations, routes, vanishing labels.
Values with positive denominators, no signs (Prob.val). Coefficients: polynomials in d and T."""
import itertools
from fractions import Fraction as Fr
from functools import lru_cache
ONE=(1,[(2,0,[(0,0,[1,0]),(1,0,[1,1])]),(2,0,[(0,1,[1,0]),(1,0,[1,1])])])
P5=[[1,0,0],[0,1,0],[1,0,1],[1,1,1],[0,1,1]]; Q5=P5[:4]+[[1,1,0]]
TWO=(2,[(5,0,[(int(i>1),int(m==i+1),P5[i]) for i in range(5)]) for m in range(3)]+[(4,1,[(int(i in(2,3)),int(m==i+1),Q5[i]) for i in range(5)]) for m in range(3)])
def solve(cols,rhs):
    """one solution of sum c_i col_i = rhs, or None"""
    n=len(cols); A=[[Fr(c[r]) for c in cols]+[Fr(rhs[r])] for r in range(len(rhs))]; piv=[]; r=0
    for c in range(n):
        p=next((t for t in range(r,len(A)) if A[t][c]),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]; z=A[r][c]; A[r]=[x/z for x in A[r]]
        for t in range(len(A)):
            if t!=r and A[t][c]: y=A[t][c]; A[t]=[a-y*b for a,b in zip(A[t],A[r])]
        piv.append(c); r+=1
    if any(x[-1] for x in A[r:]): return None
    o=[Fr(0)]*n
    for t,c in enumerate(piv): o[c]=A[t][-1]
    return o
class Model:
    def __init__(s,data): s.L,s.S=data; s.R=range(s.L+1); s.eq=[(a,b) for a in s.R for b in s.R if a<=b]
    def nv(s,k): return s.S[k][0]+s.S[k][1]
    def mat(s,u): return [[2*u[a]*u[b] for b in s.R] for a in s.R]
    def form(s,X,k,us,a0,b0):
        """X (matrix, twice) and the constant a0+b0 T as a linear form of the variables us of sector k: (cs,e,m0,m1)"""
        Ms=[s.mat(u) for u in us]; E=[[2*(a==b==s.L) for b in s.R] for a in s.R]
        c=solve([[M[a][b] for a,b in s.eq] for M in Ms+[E]],[X[a][b] for a,b in s.eq])
        if c is None: return None
        assert all(x.denominator==1 for x in c),c; c=[int(x) for x in c]; V=s.S[k][2]
        return ([(b,x) for b,x in enumerate(c[:-1]) if x],c[-1],a0-sum(x*V[b][0] for b,x in enumerate(c[:-1])),b0-sum(x*V[b][1] for b,x in enumerate(c[:-1])))
    @lru_cache(None)
    def mov(s,k,i,j):
        V=s.S[k][2]; o=[]
        for a_,b_,u in V:
            M=s.mat(u); X=[[(M[a][i] if b==j else 0)+(M[i][b] if a==j else 0) for b in s.R] for a in s.R]
            l=s.form(X,k,[v[2] for v in V],0,0); assert l is not None; o.append(l)
        return o
    def ibp(s,k,n,i,j):
        """{label: {(deg d,deg T):c}}"""
        o={}
        for h,l in enumerate(s.mov(k,i,j)):
            if n[h]:
                m=list(n); m[h]+=1; s.app(o,l,tuple(m),{(0,0):n[h]})
        if i==j: s.ad(o,n,{(1,0):-1})
        return {x:p for x,p in o.items() if p}
    @staticmethod
    def ad(o,n,p):
        q=o.setdefault(tuple(n),{})
        for m,c in p.items():
            q[m]=q.get(m,0)+c
            if not q[m]: del q[m]
    def app(s,o,l,n,p):
        cs,e,m0,m1=l
        for b,c in cs: m=list(n); m[b]-=1; s.ad(o,m,{x:c*y for x,y in p.items()})
        c0=-e+m0       # external square -1
        if c0: s.ad(o,n,{x:c0*y for x,y in p.items()})
        if m1: s.ad(o,n,{(x[0],x[1]+1):m1*y for x,y in p.items()})
    @lru_cache(None)
    def route(s,k,k2,I,full=False):
        """changes of the momenta which map the lines I of k to the lines of k2; yields (es,src,A,B,pul)"""
        out=[]; V,W=s.S[k][2],s.S[k2][2]; n2=s.S[k2][0]; L=s.L
        # u'_b A = +- u_h ; A = [[*],[0,ex]]
        for J in itertools.permutations(range(n2),len(I)):
            if any(V[h][:2]!=W[b][:2] for h,b in zip(I,J)): continue
            yield_=[]
            for sg in itertools.product((1,-1),repeat=len(I)):
                for ex in (1,-1):
                    # unknown rows A_a (a<L), entries over all columns: linear system
                    rows=[]; ok=True; A=[]
                    for c in s.R:
                        eqs=[W[b][2][:L] for b in J]; rh=[g*V[h][2][c]-(ex*W[b][2][L] if c==L else 0) for g,h,b in zip(sg,I,J)]
                        x=solve([[r[a] for r in eqs] for a in range(L)],rh)
                        if x is None: ok=False; break
                        A.append(x)
                    if not ok or any(x.denominator!=1 for r in A for x in r): continue
                    M=[[int(A[c][a]) for c in s.R] for a in range(L)]+[[0]*L+[ex]]
                    yield_.append(M)
            for M in yield_: out.append((J,M))
        res=[]
        for J,M in out:
            L_=[r[:L] for r in M[:L]]; D=L_[0][0] if L==1 else L_[0][0]*L_[1][1]-L_[0][1]*L_[1][0]
            if D not in (1,-1): continue
            B=[[D]] if L==1 else [[D*L_[1][1],-D*L_[0][1]],[-D*L_[1][0],D*L_[0][0]]]
            pul=[[sum(w[2][a]*M[a][j] for a in s.R) for j in s.R] for w in W]; es=[]
            for h,v in enumerate(V):
                if h in I: es.append(('k',J[I.index(h)])); continue
                l=s.form(s.mat(v[2]),k2,pul,v[0],v[1])
                if l is None: break
                es.append(('l',l))
            else: res.append((es,[I[J.index(b)] if b in J else None for b in range(n2)],M,B,pul))
        return res
    def image(s,r,k,k2,n):
        """label n of k under the route: combination of labels of k2"""
        es,src=r[0],r[1]; m=[0]*s.nv(k2); o=None
        for h,x in enumerate(es):
            if x[0]=='k': m[x[1]]=n[h]
        o={tuple(m):{(0,0):1}}
        for h,x in enumerate(es):
            if x[0]=='l':
                assert n[h]<=0
                for _ in range(-n[h]):
                    q={}
                    for z,p in o.items(): s.app(q,x[1],z,p)
                    o=q
        return {x:p for x,p in o.items() if p}
def rank(vs):
    A=[list(map(Fr,v)) for v in vs]; r=0
    for c in range(len(A[0]) if A else 0):
        p=next((t for t in range(r,len(A)) if A[t][c]),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]
        for t in range(r+1,len(A)):
            y=A[t][c]/A[r][c]; A[t]=[a-y*b for a,b in zip(A[t],A[r])]
        r+=1
    return r
