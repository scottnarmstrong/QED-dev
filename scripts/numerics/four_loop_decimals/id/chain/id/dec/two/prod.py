"""Which labels are products of lower loops (prod.json)."""
import json,itertools
B='@W@/id/dec/'
S3={x['k']:(x['lines'],x['aux']) for x in json.load(open(B+'pilot/all.json'))['sectors']}; S2={x['k']:(x['lines'],x['aux']) for x in json.load(open(B+'two/two.json'))['sectors']}
S1={0:([[1,[1,-1]],[1,[1,0]]],[]),1:([[1,[1,0]]],[])}; SE={1:S1,2:S2,3:S3}
def split(L,k,k1):
    ln,ds=SE[L][k]; l1,d1=SE[L-1][k1]
    for k0,(m,v) in enumerate(ln):
        for j0 in range(L):
            if m!=1 or v!=[int(a==j0) for a in range(L+1)] or any(w[1][j0] for i,w in enumerate(ln) if i!=k0): continue
            rest=[j for j in range(L) if j!=j0]
            for e in itertools.permutations(rest):
                ex=list(e)+[L]; up=lambda w:[next((w[a] for a in range(L) if ex[a]==j),0) for j in range(L+1)]
                f=[next((i for i,x in enumerate(ln) if i!=k0 and x==[m1,up(w)]),None) for m1,w in l1]
                if None in f or sorted(f+[k0])!=list(range(len(ln))): continue
                g=[next((i for i,x in enumerate(ds) if sorted(x)==sorted([ex[a],ex[b]])),None) for a,b in d1]
                if None in g: continue
                yield k0,j0,list(e),f,g
def line(up,lo):
    (L,k,e),(L1,k1,e1)=up,lo; n=len(SE[L][k][0]); n1=len(SE[L1][k1][0]); assert L==L1+1
    for k0,j0,ee,f,g in split(L,k,k1):
        if all(e[f[a]]==e1[a] for a in range(n1)) and all(e[n+g[a]]==e1[n1+a] for a in range(len(g))) and all(e[n+i]==0 for i in range(len(SE[L][k][1])) if i not in g): return [list(up),k0,j0,list(lo),ee,f,g]
    raise Exception((up,lo))
o=lambda *x:list(x)+[0]*(9-len(x)); t=lambda *x:list(x)+[0]*(5-len(x))
P=[line((2,6,t(1,1,1)),(1,0,[1,1])),line((2,6,t(1,2,1)),(1,0,[1,2])),line((2,6,t(2,2,1)),(1,0,[2,2])),line((2,4,t(1,3)),(1,1,[3])),
   line((3,0,o(1,1,1)),(2,4,t(1,1))),line((3,3,o(1,1,1,1)),(2,5,t(1,1,1))),line((3,3,o(1,1,1,2)),(2,5,t(1,1,2))),line((3,5,o(1,1,1,1)),(2,6,t(1,1,1))),line((3,18,o(1,1,1,1,1)),(2,7,t(1,1,1,1)))]
for x in P: print(x)
json.dump(dict(about=__doc__,lines=P),open(B+'two/prod.json','w'))
