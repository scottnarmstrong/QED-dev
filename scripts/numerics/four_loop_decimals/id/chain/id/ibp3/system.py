"""The system of differential equations in s of the three-loop master integrals."""
import store
from inspectde import *
from math import comb
def raw(L):
    t,A=get(L)
    F={i:load(a) for i,a in store.load(open(f'start{L}.json','r')).items()}
    return t,A,F
def val(x,a):
    return min(m[a] for m in x.monoms())
def triples(x):
    return x.compose(4-2*d,s)
def diff(x,h):
    return (val(x,0)-val(h,0),val(x,1)-val(h,1))
def grad(L,report=False):
    t,A,F=raw(L)
    T={i:({j:triples(x) for j,x in r.items()},triples(h)) for i,(r,h) in (A|{None:t}).items()}
    g={i:[0,0] for i in T}
    for _ in range(50):
        old=str(g)
        for i,(r,h) in T.items():
            for j,x in r.items():
                for b,v in enumerate(diff(x,h)):
                    g[i][b]=max(g[i][b],g[j][b]-v)
        if old==str(g):break
    if report:
        for i,G in g.items():print(desc(i) if i else 'trace',G)
    return g,T,F
if __name__=='__main__':grad(3,True)
def ds(L):
    g,T,F=grad(L)
    B={}
    for i,(r,h) in T.items():
        a,b=g[i]
        r={j:x*(d**(a+4)*s**(b+4))//(d**g[j][0]*s**g[j][1]) for j,x in r.items()}
        h=h*d**4*s**4
        G=d**val(h,0)*s**val(h,1)
        assert all((x//G)*G==x for x in r.values())
        r={j:x//G for j,x in r.items()};h=h//G
        if i and b:add(r,i,2*b*h)
        B[i]=r,h
    return g,B,F
def det(A):
    if len(A)==1:return A[0][0]
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in A[1:]]) for i,x in enumerate(A[0]))
def solve(A,b):
    h=det(A)
    if len(A)==1:return [b[0]/h]
    return [det([r[:i]+[x]+r[i+1:] for r,x in zip(A,b)])/h for i in range(len(A))]
def bys(V,x):
    b=[0]*(int(x.degrees()[1])+1)
    for (a,n),c in x.to_dict().items():b[n]+=int(c)*V**a
    return b
def rat(V,x):
    return sum(c*V**a for (a,n),c in x.to_dict().items())
def vac(V,initial,i,G,extra):
    r,h=initial[i]
    return sum(extra[j[0]]*rat(V,triples(x)) for j,x in r.items()) * V**(G[i][0]) /rat(V,triples(h))
def blocks(B):
    return [list(v) for k,v in it.groupby((i for i in B if i),key=lambda i:i[0])]
def series(L,N,V,extra,offset=0,report=False):
    g,B,F=ds(L)
    R={i:({j:bys(V,x) for j,x in r.items()},bys(V,h)) for i,(r,h) in B.items()}
    out={}
    for ids in blocks(B)+[[None]]:
        b=g[ids[0]][1]
        for i in ids:out[i]=[]
        for n in range(N+1+b if ids==[None] else N+4):
            if ids!=[None] and n==0:
                y=[vac(V,F,i,g,extra) if g[i][1]==0 else V*0 for i in ids]
            else:
                M=[];v=[]
                for i in ids:
                    r,h=R[i]
                    M.append([((2*n if i else 1)*h[0] if i==j else 0)-r.get(j,[0])[0] for j in ids])
                    x=sum(a*out[j][n-l] for j,p in r.items() for l,a in enumerate(p) if l<=n and a and (l or j not in ids))
                    x-=sum(a*(2*(n-l) if i else 1)*out[i][n-l] for l,a in enumerate(h) if l<=n and a and l)
                    v.append(x)
                try:y=solve(M,v)
                except Exception:
                    print('det',fmt(ids),n,det(M));raise
            for i,x in zip(ids,y):out[i].append(x)
        if report:
            print([desc(i) if i else 'trace' for i in ids], [out[i][-1].prec for i in ids])
    return out[None][g[None][1]:],g[None][0],out
