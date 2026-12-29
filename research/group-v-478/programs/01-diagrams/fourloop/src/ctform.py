"""The renormalized series b = P(L,R,X;M_L,M_R)/(1+C(L,R,X;M_L,M_R)), M_q = 1 - Sigma_q(1,M_q), written again from the statement (not from stages.py).
Names: ('P',i,j,k,l,r), ('C',i,j,k,l,r), ('S',side,n,j). Monomial = sorted tuple of names."""
from collections import defaultdict
def gr(m): return sum(x[2] if x[0]=='S' else x[1]+x[2]+x[3] for x in m)
def mulp(a,b,n):
    r=defaultdict(int)
    for x,c in a.items():
        for y,e in b.items():
            if gr(x)+gr(y)<=n: r[tuple(sorted(x+y,key=str))]+=c*e
    return {k:v for k,v in r.items() if v}
def addp(*t):
    r=defaultdict(int)
    for c,p in t:
        for k,v in p.items(): r[k]+=c*v
    return {k:v for k,v in r.items() if v}
def series(n):
    one={():1}
    def hmass(q):
        h={}
        for _ in range(n):   # h = -sum_{m,j} S_mj h^j
            new={}
            for m in range(1,n+1):
                pw=one
                for j in range(0,n+1-m):
                    new=addp((1,new),(-1,mulp({(('S',q,m,j),):1},pw,n))); pw=mulp(pw,h,n)
            h=new
        return h
    hL,hR=hmass('L'),hmass('R')
    def dressed(K):
        r={}
        for i in range(n+1):
            for j in range(n+1-i):
                for k in range(1,n+1-i-j):
                    pl=one
                    for l in range(n+1-i-j-k):
                        pr=one
                        for s in range(n+1-i-j-k-l):
                            r=addp((1,r),(1,mulp({((K,i,j,k,l,s),):1},mulp(pl,pr,n),n))); pr=mulp(pr,hR,n)
                        pl=mulp(pl,hL,n)
        return r
    P,C=dressed('P'),dressed('C'); b=P; t=P
    for _ in range(n): t=addp((-1,mulp(t,C,n))); b=addp((1,b),(1,t))
    return {m:c for m,c in b.items() if gr(m)==n}
def tri(m):
    a=[0,0,0]
    for x in m:
        if x[0]=='S': a[0 if x[1]=='L' else 1]+=x[2]
        else:
            for t in range(3): a[t]+=x[1+t]
    return tuple(a)
SET={(1,0):1,(2,0):2,(1,1):3,(2,1):4,(3,0):5,(4,0):6}
def setof(m): i,j,k=tri(m); return SET[k,min(i,j)]
if __name__=='__main__':
    b=series(4); A={}
    for l in open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/link/p1/stages.tsv')).read().split('\n')[1:]:
        if not l: continue
        s,L,R,X,c,f=l.split('\t'); m=[]
        for x in f.split():
            m.append(('S',x[1],int(x[2]),int(x[3])) if x[0]=='S' else (x[0],*map(int,x[1:])))
        m=tuple(sorted(m,key=str)); A[m]=int(c); assert setof(m)==int(s) and tri(m)==(int(L),int(R),int(X))
    print('own series',len(b),'stages.tsv',len(A),'equal',A==b); print('three loops',len(series(3)),'two',len(series(2)))
