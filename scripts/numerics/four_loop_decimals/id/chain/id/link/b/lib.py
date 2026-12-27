"""Symbolic helpers for the one-photon loop."""
import re,sys,math,random
from fractions import Fraction as Q
from collections import defaultdict
H='@W@/id/link/'; sys.path.insert(0,H); sys.dont_write_bytecode=True
from g1forest import forests
CL=('001122','001212','001221','010122','010212','011022','012012','012021')
def table(w):
    t=open(H+'kernel/crit_%s.lean'%w).read(); D={}
    lit=lambda s: eval(s.replace('⟨','(').replace('⟩',')').replace('\n',' '),{},{})
    for m in re.finditer(r'def ((?:polys|ats|num)\w*) : List \([^\n]*\) :=\n(.*?)(?=\ndef )',t,re.S): D[m[1]]=lit(m[2].strip())
    join=lambda p:[x for i in range(len([k for k in D if re.fullmatch(p+r'_\d+',k)])) for x in D[f'{p}_{i}']]
    m=re.search(r'def data : Data := ⟨polys, ats, (\[[^\]]*\]), (\[.*\])⟩\n',t)
    return join('polys'),join('ats'),[(int(a),lit(ex),join('num'+i)) for a,ex,i in re.findall(r'⟨(\d+), (\[[^\]]*\]), num(\d+)⟩',m[2])]
TB={w:table(w) for w in CL}; FO={w:forests(tuple(map(int,w))) for w in CL}
for w in CL: assert len(TB[w][2])==len(FO[w]),(w,len(TB[w][2]),len(FO[w]))
def val(w,i,t,al,y,signed=True):
    """term i of the table without exp: (value at d=4 with U^-2, exponent)"""
    P,A,T=TB[w]; z=[Q(x) for x in list(t)+list(al)+[y]]; ev=lambda p:sum(c*math.prod(x**e for x,e in zip(z,m)) for m,c in p)
    pv=[ev(p) for p in P]; av=[ev(n)/pv[d] for n,d in A]; u,ex,num=T[i]
    return sum(sum(c*4**k for k,c in enumerate(cf))*math.prod(av[a]**k for a,k in m) for cf,m in num)/pv[u]**2, sum(pv[a]/pv[b] for a,b in ex)
def inv(A):
    n=len(A); M=[[*map(Q,r),*[Q(i==j) for j in range(n)]] for i,r in enumerate(A)]; det=Q(1)
    for c in range(n):
        p=next(r for r in range(c,n) if M[r][c])
        if p!=c: M[c],M[p]=M[p],M[c]; det=-det
        det*=M[c][c]; M[c]=[x/M[c][c] for x in M[c]]
        for r in range(n):
            if r!=c: M[r]=[x-M[r][c]*q for x,q in zip(M[r],M[c])]
    return det,[r[n:] for r in M]
def wick(pairs,cov,mean):
    n=len(pairs); lab=[x for p in pairs for x in p]; res=[Q(0)]*4
    def rec(free,con,v):
        if not v: return
        if not free:
            seen=set(); cyc=0; k=0
            for a in range(2*n):
                if a in seen: continue
                comp=set(); st=[a]
                while st:
                    b=st.pop()
                    if b in comp: continue
                    comp.add(b); st.append(b^1)
                    if b in con: st.append(con[b])
                seen|=comp
                if all(b in con for b in comp): cyc+=1
                else: k+=1
            res[k]+=v*4**cyc; return
        a=free[0]; rec(free[1:],con,v*mean[lab[a]])
        for b in free[1:]:
            c=dict(con); c[a]=b; c[b]=a; rec([x for x in free[1:] if x!=b],c,v*cov[lab[a]][lab[b]])
    rec(list(range(2*n)),{},Q(1)); return res
WT={}
L=[l.split() for l in open(H+'tables.txt')]; pos=0
while pos<len(L):
    n,k=map(int,L[pos]); pos+=1
    for _ in range(k):
        nt=int(L[pos+1+2*n][0]); W=tuple(map(int,L[pos])); WT[W[1:]]=[(int(r[0]),[(int(r[2+2*q]),int(r[3+2*q])) for q in range(int(r[1]))]) for r in L[pos+2+2*n:pos+2+2*n+nt]]; pos+=2+2*n+nt
e=open('@W@/repo/QED/FourLoop/SetOneD/ElectronTable.lean').read(); i=e.index('def matchings'); MT=eval(e[e.index(':= [',i)+3:e.index('\n\n',i)].replace('\n',' '))
t=open(H+'kernel/massTable.lean.txt').read(); MD=eval(t[t.index('[\n',t.index('def massData')):t.index('/-- The number of a vertex')].replace('\n',' '))
for w,c in MD:
    m=len(w)+1; B=[P for P in MT if all(p<m and q<m for p,q in P)]; assert len(B)==len(c); WT[tuple(w)]=[(x,P) for x,P in zip(c,B) if x]
def curve(w,t,al):
    """word w (without the first leg); t: photon parameters; U, R, n_0..n_3 at mass 1 without exp(-sum al)"""
    W=(0,)+tuple(w); m=len(W); ph=sorted({c for c in w if c in (1,2)}); assert len(al)==m and len(t)==len(ph)
    row=[[1]+[int(W[:i+1].count(c)==1) for c in ph] for i in range(m)]; ext=[int(W[:i+1].count(0)==1) for i in range(m)]; N=len(ph)+1; al=[Q(a) for a in al]
    A=[[sum(a*r[i]*r[j] for a,r in zip(al,row))+(Q(t[i-1]) if i==j and i else 0) for j in range(N)] for i in range(N)]; U,B=inv(A); h=[sum(a*e_*r[i] for a,e_,r in zip(al,ext,row)) for i in range(N)]
    b=[sum(B[i][j]*h[j] for j in range(N)) for i in range(N)]; R=sum(a*e_ for a,e_ in zip(al,ext))-sum(x*z for x,z in zip(h,b))
    cov=[[sum(p[i]*B[i][j]*q[j] for i in range(N) for j in range(N))/2 for q in row] for p in row]; mean=[e_-sum(p[i]*b[i] for i in range(N)) for e_,p in zip(ext,row)]
    n=[Q(0)]*4
    for c,P in WT[tuple(w)]:
        for k,x in enumerate(wick(P,cov,mean)): n[k]+=c*x
    return U,R,n
def second(w,t,al,s):
    """8 * second derivative in s of U^-2 exp(-s R) sum n_k s^k, without the exponential; and s R + sum al"""
    U,R,n=curve(w,t,al); s=Q(s)
    return 8*sum(c*((k*(k-1)*s**(k-2) if k>1 else 0)-(2*R*k*s**(k-1) if k else 0)+R*R*s**k) for k,c in enumerate(n))/U**2, sum(map(Q,al))+s*R
rnd=random.Random(3); rq=lambda:Q(rnd.randint(1,9),rnd.randint(1,9))
