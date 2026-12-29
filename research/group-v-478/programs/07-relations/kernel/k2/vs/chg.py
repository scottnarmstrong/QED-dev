"""chg.py : changes of the momenta (Chg of QED/DimReg/GaussCert/Exchange.lean) from a map file (ad3.map, hM.map).
Format of the file: 'NF L N n0', NF hosts (N rows of the products of the momenta, n0 constants a:b), then for each sector
'host mask host1 mask1 k' and k + 1 maps with L*L numbers X and L numbers x (k_i -> sum X_ij k_j + x_i p).
Problem: p^2 = s0 + s1 t (default p^2 = -t, that is prob of the hosts); the constant of a line is a + b t.
As a program: chg.py MAP [first count] prints the number of the maps and tests them."""
import sys,math
from fractions import Fraction as Fr
def inv(A):
    n=len(A); A=[[Fr(x) for x in r]+[Fr(i==j) for j in range(n)] for i,r in enumerate(A)]
    for i in range(n):
        p=next(r for r in range(i,n) if A[r][i]); A[p],A[i]=A[i],A[p]; q=1/A[i][i]; A[i]=[x*q for x in A[i]]
        for r in range(n):
            if r!=i and A[r][i]: g=A[r][i]; A[r]=[x-g*y for x,y in zip(A[r],A[i])]
    return [r[n:] for r in A]
class Maps:
    def __init__(s,fn,s0=0,s1=-1):
        t=iter(open(fn).read().split()); NF,L,N,n0=[int(next(t)) for _ in range(4)]; s.L,s.N,s.n0,s.s0,s.s1=L,N,n0,s0,s1
        s.ix={}; pr=[(p,q) for p in range(L) for q in range(p,L)]
        for i,(p,q) in enumerate(pr): s.ix[p,q]=s.ix[q,p]=i
        for p in range(L): s.ix[p,L]=s.ix[L,p]=len(pr)+p
        s.F=[]; s.co=[]
        for _ in range(NF):
            s.F.append([[Fr(next(t)) for _ in range(N)] for _ in range(N)]); m=[next(t) for _ in range(n0)]
            s.co.append([tuple(map(int,(x.split(':') if ':' in x else ('1','0')))) for x in m]+[(0,0)]*(N-n0))
        s.S={}
        for f1 in t:
            s_,f0,t_,k=[int(next(t)) for _ in range(4)]; s.S[int(f1),s_]=(f0,t_,[[Fr(next(t)) for _ in range(L*(L+1))] for _ in range(k+1)])
        s.B=[inv(D) for D in s.F]
    def mats(s,f):
        """the symmetric matrices 2 * (form) of the variables, as Var.mat"""
        o=[]
        for a in range(s.N):
            M=[[Fr(0)]*(s.L+1) for _ in range(s.L+1)]
            for (p,q),k in s.ix.items():
                if p<=q:
                    if p==q: M[p][p]+=2*s.F[f][a][k]
                    else: M[p][q]+=s.F[f][a][k]; M[q][p]+=s.F[f][a][k]
            # external square: a line (q + p)^2 contains p^2
            o.append(M)
        return o
    def lin(s,f,Q):
        """coefficients of the variables of the family f for the quadratic form with the upper coefficients Q[p,q], without p^2"""
        x=[Fr(0)]*s.N
        for (p,q),c in Q.items():
            if (p,q)==(s.L,s.L) or not c: continue
            for m,b in enumerate(s.B[f][s.ix[p,q]]): x[m]+=c*b
        return x
    def chg(s,f1,mask1,which,ext):
        """ext[f][a]: coefficient of p^2 in the variable a of the family f (from the linear forms). which = 0: the map to the other sector, i > 0: symmetries"""
        L,N=s.L,s.N; f0,mask0,ms=s.S[f1,mask1]; v=ms[which]
        if which: f0,mask0=f1,mask1
        X=[v[i*L:(i+1)*L]+[v[L*L+i]] for i in range(L)]+[[Fr(0)]*L+[Fr(1)]]; Y=inv(X); assert all(z.denominator==1 for r in X+Y for z in r)
        rows=[]
        for a in range(N):
            Q={}
            for (p,q),k in s.ix.items():
                if p>q: continue
                c=s.F[f1][a][k]
                if c:
                    for x in range(L+1):
                        for y in range(L+1): z=(min(x,y),max(x,y)); Q[z]=Q.get(z,0)+c*X[p][x]*X[q][y]
            Q[L,L]=Q.get((L,L),0)+ext[f1][a]; x=s.lin(f0,Q); e=Q[L,L]-sum(x[m]*ext[f0][m] for m in range(N))
            # form = sum x_m var_m + e p^2 ; constants: D a = sum x_m a_m + c0 - e s0
            ca,cb=s.co[f1][a]; c0=ca+e*0-sum(x[m]*s.co[f0][m][0] for m in range(N)); c1=cb-sum(x[m]*s.co[f0][m][1] for m in range(N))
            rows.append((x,e,c0,c1))
        ls=[]
        for a in range(s.n0):
            if mask1>>a&1:
                x,e,c0,c1=rows[a]; b=[m for m in range(N) if x[m]]; assert len(b)==1 and x[b[0]]==1 and not e and not c0 and not c1,(f1,mask1,which,a,x,e,c0,c1); ls.append((a,b[0]))
        dn=1; gs=[]
        for a in range(N):
            if any(a==w[0] for w in ls): gs.append(None); continue
            x,e,c0,c1=rows[a]
            # Var: D w.a + g s0 = c0' + sum x a ; mat: sum x mat + 2 g E_LL = D pulled mat -> g = e
            gs.append((e,[(0,c0+e*s.s0),(1,c1+e*s.s1)]+[(m+2,x[m]) for m in range(N)]))
            for z in [e]+[y for _,y in gs[-1][1]]: dn=dn*z.denominator//math.gcd(dn,z.denominator)
        G=[(0,[]) if g is None else (int(g[0]*dn),[(i,int(y*dn)) for i,y in g[1] if y]) for g in gs]
        return dict(k=f1,k2=f0,X=[[int(z) for z in r] for r in X],Y=[[int(z) for z in r] for r in Y],ls=ls,D=dn,gs=G)
def span(us,L):
    """rows C and E with C us = E 1 for the loop parts us of the lines"""
    pick=[]; M=[]
    for i,u in enumerate(us):
        T=M+[[Fr(x) for x in u[:L]]]; R=[r[:] for r in T]; rk=0
        for c in range(L):
            p=next((r for r in range(rk,len(R)) if R[r][c]),None)
            if p is None: continue
            R[p],R[rk]=R[rk],R[p]
            for r in range(len(R)):
                if r!=rk and R[r][c]: g=R[r][c]/R[rk][c]; R[r]=[x-g*y for x,y in zip(R[r],R[rk])]
            rk+=1
        if rk==len(T): M=T; pick.append(i)
        if len(pick)==L: break
    assert len(pick)==L; I=inv(M); E=1
    for r in I:
        for z in r: E=E*z.denominator//math.gcd(E,z.denominator)
    C=[[0]*len(us) for _ in range(L)]
    for a in range(L):
        for j,i in enumerate(pick): C[a][i]=int(I[a][j]*E)
    return E,C
def hosts(fn):
    """linear forms u, v of the variables from the Lean file of the hosts: H[f][a] = (a, b, u, v)"""
    import re
    s=open(fn).read(); H=[]
    for m in re.finditer(r'def host(\d+) : Sec := ⟨\d+, \d+, \[(.*?)\]⟩\n',s,re.S):
        H.append([(int(x[0]),int(x[1]),list(map(int,x[2].split(','))),list(map(int,x[3].split(',')))) for x in re.findall(r'⟨(-?\d+), (-?\d+), \[([^\]]*)\], \[([^\]]*)\]⟩',m[2])]); assert int(m[1])==len(H)-1
    return H
def lean(c):
    l=lambda r:'['+', '.join(map(str,r))+']'
    return f"⟨{c['k']}, {c['k2']}, {l(map(l,c['X']))}, {l(map(l,c['Y']))}, {l('(%d, %d)'%w for w in c['ls'])}, {c['E']}, {l(map(l,c['C']))}, {c['D']}, {l('(%d, %s)'%(e,l('(%d, %d)'%u for u in g)) for e,g in c['gs'])}⟩"
def make(M,H):
    L=M.L; M.co=[[(w[0],w[1]) for w in h] for h in H]; ext=[[Fr(w[2][L]*w[3][L]) for w in h] for h in H]
    def f(f1,mask,which=0):
        c=M.chg(f1,mask,which,ext); c['E'],c['C']=span([H[c['k2']][b][2] for _,b in c['ls']],L); return c
    return f
if __name__=='__main__':
    # chg.py MAP HOSTS.lean : all maps of the file, count, those that fail
    M=Maps(sys.argv[1]); mk=make(M,hosts(sys.argv[2])); ok=[0,0]; bad=[]; D=set(); hm=0
    for (f,s),(f0,t0,ms) in M.S.items():
        for w in range(len(ms)):
            if w==0 and (f,s)==(f0,t0): continue
            try: c=mk(f,s,w); ok[w>0]+=1; D.add(c['D'])
            except AssertionError as e: bad.append((f,s,w,str(e)[:200]))
    print('sectors',len(M.S),'maps to other sectors',ok[0],'symmetries',ok[1],'common denominators',sorted(D),'refused',len(bad)); print(*bad[:5],sep='\n')
