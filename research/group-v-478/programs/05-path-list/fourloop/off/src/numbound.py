"""numbound.py MAP INDEX NPROC [KINDS]: is every convergent label with a product numerator bounded by finitely many labels without numerators?
INDEX lines: id, lines, host, sector mask, kind, name (all powers 1), or id, lines, host, sector mask, kind, dots, powers, name (kind Q: (u.v)^2); kinds 0: 1, C: u.v, A: (u.v)(w.z), B: Gram determinant G(u,v); u = coefficients +1000 .. or p.
Bounds on the shell (REPORT.md, lemma 4): a vector factor v costs (sum_{a in C} c_a^2/x_a)^(1/2) for every circuit C that represents v;
G(u,v) costs sum_{a<b in C} (minor_ab)^2/(x_a x_b) for every independent set C whose span contains u and v; the factor p costs nothing; G(u,p) costs one square of u.
Geometric means over the sets with free shares: linear program for the largest smallest slack. A positive slack gives the rate (1-z)^a for small a as well."""
import sys,re,time
from bounds import rows,circuits,rank,combinations,linprog
from collections import Counter
from fractions import Fraction as Fr
class Host4:
    def __init__(s,lines,L): s.L=L; s.lines=lines; s.n0=s.N=len(lines); s.fc={}
    def flats(s,sec):
        if sec not in s.fc: s.fc[sec]=_F.flats(s,sec)
        return s.fc[sec]
from fam import Fam as _F
def readmap(fn):
    t=open(fn).read().split(); NF,L,N,n0=map(int,t[:4]); i=4; out=[]; ix={}; k=0
    for a in range(L):
        for b in range(a,L): ix[a,b]=k; k+=1
    for a in range(L): ix[a,L]=k; k+=1
    for f in range(NF):
        D=[[int(x) for x in t[i+N*a:i+N*a+N]] for a in range(N)]; i+=N*N; c=[tuple(int(y) for y in x.split(':')) for x in t[i:i+n0]]; i+=n0; ls=[]
        for a in range(n0):
            v=[0]*L; i0=next(q for q in range(L) if D[a][ix[q,q]]); v[i0]=1
            for j in range(L):
                if j!=i0: v[j]=D[a][ix[min(i0,j),max(i0,j)]]//2
            ls.append((tuple(v),D[a][ix[i0,L]]//2,c[a][0]))
        out.append(Host4(ls,L))
    return out,L
def solve(vs,v):
    """coefficients of v in the independent vectors vs"""
    n=len(vs); M=[[Fr(vs[c][r]) for c in range(n)]+[Fr(v[r])] for r in range(len(v))]; k=0
    for c in range(n):
        p=next(r for r in range(k,len(M)) if M[r][c]); M[k],M[p]=M[p],M[k]; q=M[k][c]; M[k]=[x/q for x in M[k]]
        for r in range(len(M)):
            if r!=k and M[r][c]: g=M[r][c]; M[r]=[x-g*y for x,y in zip(M[r],M[k])]
        k+=1
    return [M[r][n] for r in range(n)]
def vec_opts(F,on,v): return [[(a,) for a in c] for c in circuits(F,on,v)]
def gram_opts(F,on,u,v):
    """for every minimal independent set spanning u and v: the pairs with a nonzero minor"""
    C=[]
    for r in range(2,F.L+1):
        for c in combinations(on,r):
            vs=[F.lines[a][0] for a in c]
            if rank(vs)<r or rank(vs+[u])>r or rank(vs+[v])>r or any(set(q)<=set(c) for q,_ in C): continue
            cu,cv=solve(vs,u),solve(vs,v); C.append((c,[(c[i],c[j]) for i in range(r) for j in range(i+1,r) if cu[i]*cv[j]!=cu[j]*cv[i]]))
    return [m for c,m in C]
def program(R,on,nu,facs):
    """facs: (options, weight); an option is a list of monomials (tuples of lines), each monomial = product of 1/x_a"""
    idx=[(i,o) for i,(op,w) in enumerate(facs) for o in op]; n=len(idx); S=set()
    for r,c0 in R:
        base=sum(w*nu[a] for a,w in r.items())+c0; S.add((tuple(max(sum(r.get(a,0.) for a in mo) for mo in o) for i,o in idx),base))
    for a in on: S.add((tuple(float(max(sum(q==a for q in mo) for mo in o)) for i,o in idx),nu[a]))
    if n==0: return min(b for _,b in S),{}
    S=sorted(S); s=linprog([0.]*n+[-1.],A_ub=[list(x)+[1.] for x,b in S],b_ub=[b for x,b in S],A_eq=[[1. if i==q else 0. for i,o in idx]+[0.] for q in range(len(facs))],b_eq=[w for op,w in facs],bounds=[(0,None)]*n+[(None,None)])
    return -s.fun,{k:s.x[k] for k in range(n) if s.x[k]>1e-9}
def parse(tok,L): 
    if tok=='p': return None
    v=[]; i=0
    while i<len(tok):
        if tok[i]=='0': v.append(0); i+=1
        else: v.append(int(tok[i:i+2])); i+=2
    assert len(v)==L; return tuple(v)
def work(job):
    f,mask,kind,name,pw=job; F=HS[f]; on=[a for a in range(F.n0) if mask>>a&1]; 
    if (f,mask) not in RC: RC[f,mask]=rows(F,mask)[1]
    R=RC[f,mask]; L=F.L; toks=[[parse(t,L) for t in q.split('.')] for q in re.sub(r'[G()]','',name).split('*')] if kind!='0' else []
    if kind=='Q': toks=toks*2
    def vo(v):
        k=(f,mask,v)
        if k not in OC: OC[k]=vec_opts(F,on,v)
        return OC[k]
    def go(u,v):
        k=(f,mask,u,v)
        if k not in OC: OC[k]=gram_opts(F,on,u,v)
        return OC[k]
    if kind=='B':
        u,v=toks[0]; fa=[(vo(u if v is None else v),1.)] if None in (u,v) else [(go(u,v),1.)]
    else: fa=[(vo(v),.5) for q in toks for v in q if v is not None]
    s,x=program(R,on,{a:float(pw[a]) if pw else 1. for a in on},fa); return job,s,len(x)
RC={}; OC={}
if __name__=='__main__':
    import multiprocessing as mp
    t0=time.time(); HS,L=readmap(sys.argv[1]); kinds=sys.argv[4] if len(sys.argv)>4 else '0CBAQ'; jobs=[]
    for l in open(sys.argv[2]):
        t=l.split(); 
        if t[4] in kinds: jobs.append((int(t[2]),int(t[3]),t[4],t[5],None) if len(t)==6 else (int(t[2]),int(t[3]),t[4],t[7],tuple(int(x) for x in t[6].split(','))))
    jobs.sort(key=lambda j:j[:2]); C=Counter(); bad=[]; lo={}; sq=Counter()
    with mp.get_context('fork').Pool(int(sys.argv[3])) as p:
        for (f,m,k,nm,pw),s,n in p.imap(work,jobs,chunksize=64):
            ok=s>1e-7; C[bin(m).count('1'),k,ok]+=1; lo[k]=min(lo.get(k,9),s) if ok else lo.get(k,9); a=nm.split('*')
            if k=='A' and a[0]==a[1]: sq[f,ok]+=1
            if not ok: bad.append((f,k,nm,round(s,4),m,pw))
    print('labels',len(jobs),'| (kind, bounded):',sorted(C.items()),'| smallest positive slack',{k:round(v,4) for k,v in lo.items()},'| %.0f s'%(time.time()-t0))
    print('squares (u.v)^2 by host',sorted(sq.items())); print('not bounded',len(bad),Counter((b[0],b[1]) for b in bad).most_common(20),bad[:12])
