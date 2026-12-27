# assembles the global connection and target from solver outputs (one point). numbers: Laurent in q, as (int numerator, v, digits)
import pickle,sys,collections
q=32749
loc,image,G,bad=pickle.load(open('glue.pkl','rb')); TAGS=sorted(loc)
class X:
    __slots__=('u','v','a')   # value u*q^v, known up to O(q^a), u integer
    def __init__(s,u,v,a):
        if a<=v: u=0;v=a
        else: u%=q**(a-v)
        while u and u%q==0: u//=q;v+=1
        if not u: v=a
        s.u,s.v,s.a=u,v,a
    def __add__(s,o):
        a=min(s.a,o.a);v=min(s.v,o.v); return X(s.u*q**(s.v-v)+o.u*q**(o.v-v),v,a)
    def __neg__(s): return X(-s.u,s.v,s.a)
    def __mul__(s,o):
        return X(s.u*o.u,s.v+o.v,min(s.a+o.v,o.a+s.v))
    def inv(s): n=s.a-s.v; return X(pow(s.u,-1,q**n),-s.v,n-s.v)
    def dig(s,k): 
        assert k<s.a,'precision'
        return s.u//q**(k-s.v)%q if k>=s.v else 0
INF=80; LOW=[]
def I(n): return X(n,0,INF)
Z=X(0,INF,INF)
def parse(l):
    w=l.split(); d={}
    for a in w[1:]:
        m,v,r,u=a.split(':'); d[tuple(map(int,m.split(',')))]=X(int(u),int(v),int(v)+int(r)); 
        if int(r)<3: LOW.append((w[0],m,v,r))
    return w[0],d
def load(ext,k=0):
    out={}
    for t in TAGS:
        L=[l for l in open(t+ext) if l.startswith(('TARGET','W'))]; n=[i for i,l in enumerate(L) if l.startswith('TARGET')]+[None]
        out[t]=dict(parse(l) for l in L[n[k]:n[k+1]])
    return out
gi={g:i for i,g in enumerate(G)}
inv3=I(3).inv(); TT=[None]
def globalize(D,T):
    TT[0]=I(T)
    memo={}
    def conv(t,m):   # local master -> {global index: X}
        if (t,m) in gi: return {gi[t,m]:I(1)}
        if (t,m) in memo: return memo[t,m]
        if (t,m) not in image:
            # the integral with a numerator in family i0, by the symmetry of the three electrons
            m2,r2,l2=pickle.load(open('extra.pkl','rb')); W=dict(D['i0']['W'+','.join(map(str,m2))]); al=W.pop(m)
            o=lin(r2,D[r2]['W'+','.join(map(str,l2))]); rest=lin('i0',W); f=al.inv()
            for g,e in rest.items(): o[g]=o[g]+(-e) if g in o else -e
            memo[t,m]={g:e*f for g,e in o.items()}; return memo[t,m]
        r,l=image[t,m]
        memo[t,m]=lin(r,{l:I(1)} if (r,l) in gi else D[r]['W'+','.join(map(str,l))]) if (r,l)!=(t,m) else None
        return memo[t,m]
    def lin(t,d):
        o={}
        for m,c in d.items():
            for g,e in conv(t,m).items(): o[g]=o[g]+c*e if g in o else c*e
        return o
    globalize.conv=conv
    A={}
    for (r,m),i in gi.items():
        ph=int(r[1])
        if m[ph]<=0: continue
        l=tuple(x+(k==ph) for k,x in enumerate(m)); w='W'+','.join(map(str,l))
        for j,e in lin(r,D[r][w]).items(): A[i,j]=e*I(m[ph])
    c={t:lin(t,D[t]['TARGET']) for t in TAGS}
    return A,c
