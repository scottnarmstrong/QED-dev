"""Matches the generated atoms with the terms of ElectronTable.lean."""
import re,sys; from collections import defaultdict
from sym import TB,CL
E=open('@W@/repo/QED/FourLoop/SetOneD/ElectronTable.lean').read()
def blk(name): s=E.split('def '+name)[1]; return eval(s[s.index(':= [')+3:].split('\n\n')[0].split('/--')[0])
MT=blk('matchings'); TD={tuple(a):b for a,b in blk('traceData')}
def padd(a,b,s=1):
    r=defaultdict(int,a)
    for k,c in b.items(): r[k]+=s*c
    return {k:c for k,c in r.items() if c}
def pmul(a,b):
    r=defaultdict(int)
    for k,c in a.items():
        for l,e in b.items(): r[tuple(x+y for x,y in zip(k,l))]+=c*e
    return {k:c for k,c in r.items() if c}
var=lambda i:{tuple(int(j==i) for j in range(9)):1}
def P2(p):
    r=defaultdict(int)
    for m,c in p: r[tuple(list(m)+[0]*(9-len(m)))]+=c
    return {k:c for k,c in r.items() if c}
def geo(w):
    op=lambda i,c:int(w[:i+1].count(c)==1)
    L=[[1,op(i,'1'),op(i,'2')] for i in range(6)]+[[0,1,0],[0,0,1]]; e=[int('0' not in w[1:i+1]) for i in range(6)]
    v=[var(2+i) for i in range(6)]+[var(0),var(1)]
    A=[[{} for _ in range(3)] for _ in range(3)]; h=[{} for _ in range(3)]; J={}
    for i in range(8):
        for a in range(3):
            for b in range(3): A[a][b]=padd(A[a][b],v[i],L[i][a]*L[i][b])
            if i<6: h[a]=padd(h[a],v[i],L[i][a]*e[i])
        if i<6: J=padd(J,v[i],e[i])
    adj=[[padd(pmul(A[(b+1)%3][(a+1)%3],A[(b+2)%3][(a+2)%3]),pmul(A[(b+1)%3][(a+2)%3],A[(b+2)%3][(a+1)%3]),-1) for b in range(3)] for a in range(3)]
    U={}
    for b in range(3): U=padd(U,pmul(A[0][b],adj[b][0]))
    cov=[[{} for _ in range(6)] for _ in range(6)]; mean=[pmul(U,{(0,)*9:e[i]}) if e[i] else {} for i in range(6)]; R=pmul(J,U)
    for a in range(3):
        for b in range(3):
            ah=pmul(adj[a][b],h[b]); R=padd(R,pmul(ah,h[a]),-1)
            for i in range(6):
                mean[i]=padd(mean[i],ah,-L[i][a])
                for j in range(6): cov[i][j]=padd(cov[i][j],adj[a][b],L[i][a]*L[j][b])
    return U,cov,mean,R
miss=[]
def find(w):
    P,A,T=TB[w]; U,cov,mean,R=geo(w); N=[(P2(n),P2(P[b])) for n,b in A]
    def look(q):
        if not q: return (0,0)
        for a,(n,d) in enumerate(N):
            if d==U and n==q: return (1,a)
            if d==U and n=={k:-c for k,c in q.items()}: return (-1,a)
        miss.append(w); return None
    sv=[a for a,(n,d) in enumerate(N) if n==var(8) and d=={(0,)*9:1}]
    return [[look(cov[i][j]) for j in range(6)] for i in range(6)],[look(m) for m in mean],sv[0],look(R),T[0],U==P2(P[T[0][0]])
def sp(w):
    C,m,sv,R,T0,ok=find(w); assert ok and R[0]==1; R=R[1]; cnt=0; D=defaultdict(int)
    mul=lambda *f:[(a[0]*b[0],a[1]+b[1]) for a in f[0] for b in mul(*f[1:])] if f else [(1,())]
    k=lambda n,p:[(n*c,v) for c,v in p]
    c=lambda i,j:[(C[i][j][0],(C[i][j][1],))] if C[i][j][0] else []
    M=lambda i:[(m[i][0],(m[i][1],))] if m[i][0] else []
    def coeff(P):
        a=[k(2,c(*p)) for p in P]; b=[mul(M(p[0]),M(p[1])) for p in P]
        F=lambda p,q:mul(c(p[0],q[0]),c(p[1],q[1]))+mul(c(p[0],q[1]),c(p[1],q[0]))
        G=lambda p,q:sum([mul(c(p[x],q[y]),M(p[1-x]),M(q[1-y])) for x in (0,1) for y in (0,1)],[])
        ch=lambda p,q,r:sum([mul(c(p[x],q[y])+[],M(p[1-x]),c(q[1-y],r[z]),M(r[1-z])) for x in (0,1) for y in (0,1) for z in (0,1)],[])
        ci=lambda p,q,r:sum([mul(c(p[x],q[y]),c(q[1-y],r[z]),c(r[1-z],p[1-x])) for x in (0,1) for y in (0,1) for z in (0,1)],[])
        n=len(P)
        if n==0: return [[(8,())],[],[],[]]
        if n==1: return [k(8,a[0]),k(8,b[0]),[],[]]
        if n==2: return [k(8,mul(*a)+F(*P)),k(8,mul(a[0],b[1])+mul(b[0],a[1]))+k(4,G(*P)),k(8,mul(*b)),[]]
        S=[(0,1,2),(0,2,1),(1,2,0)]
        return [k(8,mul(*a)+sum([mul(F(P[x],P[y]),a[z]) for x,y,z in S],[]))+k(4,ci(*P)),
          k(8,sum([mul(a[x],a[y],b[z])+mul(F(P[x],P[y]),b[z]) for x,y,z in S],[]))+k(4,sum([mul(G(P[x],P[y]),a[z]) for x,y,z in S],[]))+k(2,ch(P[0],P[1],P[2])+ch(P[1],P[0],P[2])+ch(P[0],P[2],P[1])),
          k(8,sum([mul(b[x],b[y],a[z]) for x,y,z in S],[]))+k(4,sum([mul(G(P[x],P[y]),b[z]) for x,y,z in S],[])),k(8,mul(*b))]
    for t,P in zip(TD[tuple(int(x) for x in w[1:])],MT):
        if not t: continue
        for n,q in enumerate(coeff(P)):
            for x,v in q:
                cnt+=1
                D[tuple(sorted(v+(R,R)+(sv,)*(2*n)))]+=t*x
                if n: D[tuple(sorted(v+(R,)+(sv,)*(2*n-2)))]-=2*n*t*x
                if n>1: D[tuple(sorted(v+(sv,)*(2*n-4)))]+=n*(n-1)*t*x
    D={k:c for k,c in D.items() if c}; O=defaultdict(int)
    for cf,mm in T0[2]: O[tuple(sorted(sum([(a,)*e for a,e in mm],())))]+=sum(x*4**i for i,x in enumerate(cf))
    O={k:c for k,c in O.items() if c}
    global last; last=(D,O)
    return D==O,cnt,len(D),len(O),len(T0[2])
if __name__=='__main__':
    for w in CL: print(w,sp(w))
    from collections import Counter; print(Counter(miss))
    for w in CL: print(w,find(w)[:5][0:4])
