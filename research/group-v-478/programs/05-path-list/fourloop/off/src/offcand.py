"""offcand.py OUT EXTRA FIRSTID [KINDS] [SECFILE]: labels that converge for z<1 (power counting), sectors of w/secs3.txt; mass^2 of the electrons = M (symbol, power b), p^2=-1.
kinds 0: 1, C: u.v, Q: (u.v)^2, G: Gram(u,v), u,v loop parts of the 11 lines. Photon powers 1. Dots from the first value with a label up to EXTRA more.
OUT.ix: id lines host mask kind dots powers name shell(1: converges at z=1 too)"""
import sys; sys.path.insert(0,((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/pilot3/src')); sys.path.insert(0,'src')
from cand import readmap,cwr,combinations
from fractions import Fraction as Fr
import cand
def rk(vs):
    """rank of integer vectors"""
    A=[list(v) for v in vs]; r=0
    for c in range(len(A[0]) if A else 0):
        p=next((i for i in range(r,len(A)) if A[i][c]),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]
        for i in range(r+1,len(A)):
            if A[i][c]: x,y=A[r][c],A[i][c]; A[i]=[a*x-b*y for a,b in zip(A[i],A[r])]
        r+=1
    return r
class S:
    """regions of a sector: hard flats (outside lines, 2(L-r), vectors in the span) and soft photon sets"""
    def __init__(s,H,mask,vs):
        L=H.L; s.H=H; s.on=[a for a in range(H.n0) if mask>>a&1]; vec=lambda a:H.lines[a][0]; s.vs=vs; ph=[a for a in s.on if a<L]; s.el=[a for a in s.on if a>=L]
        s.fl=[]; s.so=[]; seen=set()
        for r in range(L):
            for c in combinations(s.on,r):
                b=[vec(a) for a in c]
                if r and rk(b)<r: continue
                cl=tuple(a for a in s.on if r and rk(b+[vec(a)])==r)
                if cl in seen: continue
                seen.add(cl); s.fl.append(([a for a in s.on if a not in cl],2*(L-r),[0 if (r and rk(b+[v])==r) else 1 for v in vs]))
        seen=set()
        for r in range(1,len(ph)+1):
            for c in combinations(ph,r):
                b=[vec(a) for a in c]; cl=tuple(a for a in s.on if rk(b+[vec(a)])==r)
                if cl in seen: continue
                seen.add(cl); s.so.append(([a for a in cl if a<L],[a for a in cl if a>=L],4*r,[1 if rk(b+[v])==r else 0 for v in vs]))
        # subsets of photons only; for a pair of vectors (Gram) the dimension of the span outside is needed
        s.pair={}
    def ok(s,nu,fac,shell):
        """fac: indices of vector factors"""
        for out,n,w in s.fl:
            if 2*(sum(nu[a] for a in out)-n)-sum(w[i] for i in fac)<=0: return False
        for p,e,n,w in s.so:
            if n-2*sum(nu[a] for a in p)-(sum(nu[a] for a in e) if shell else 0)+sum(w[i] for i in fac)<=0: return False
        return True
def vectors(H):
    vs=[]
    for l in range(H.n0):
        v=tuple(H.lines[l][0]); q=next(x for x in v if x); v=tuple(int(x/q) for x in v)
        if v not in vs: vs.append(v)
    return vs
nm=lambda v:''.join('%+d'%c if c else '0' for c in v)
class Expand:
    """numerators as labels, coefficients polynomials in M"""
    def __init__(s,H):
        s.H=H; N=H.N; s.lin=[]
        # invariant k = sum B[k][a] (D_a - c_a), c_a=M-1 for the electrons
        for k in range(N):
            r={a:{0:Fr(x)} for a,x in enumerate(H.B[k]) if x}; c=sum(Fr(x) for a,x in enumerate(H.B[k]) if x and H.L<=a<H.n0)
            if c: r[N]={0:c,1:-c}
            s.lin.append(r)
    def dot(s,u,v):
        r={}; H=s.H
        for i in range(H.L):
            for j in range(H.L):
                c=u[i]*v[j]
                if c:
                    for a,p in s.lin[H.ix[min(i,j),max(i,j)]].items():
                        q=r.setdefault(a,{})
                        for b,x in p.items(): q[b]=q.get(b,0)+c*x
        return r
    def num(s,kind,u=None,v=None):
        """dict tuple of lowered lines -> polynomial in M"""
        N=s.H.N
        def mul(x,y,out,sg=1):
            for a,p in x.items():
                for b,q in y.items():
                    k=tuple(sorted(t for t in (a,b) if t<N)); o=out.setdefault(k,{})
                    for i,c in p.items():
                        for j,d in q.items(): o[i+j]=o.get(i+j,0)+sg*c*d
        one={N:{0:Fr(1)}}; out={}
        if kind=='0': mul(one,one,out)
        elif kind=='C': mul(s.dot(u,v),one,out)
        elif kind=='Q': d=s.dot(u,v); mul(d,d,out)
        elif kind=='G': d=s.dot(u,v); mul(s.dot(u,u),s.dot(v,v),out); mul(d,d,out,-1)
        return out
    def write(s,fo,tid,f,nu,num,scale=1):
        for k,p in num.items():
            e=list(nu)
            for a in k: e[a]-=1
            t=[(b,c*scale) for b,c in sorted(p.items()) if c]
            if t: print(tid,f,*e,len(t),*('0 %d %s'%x for x in t),file=fo)
def work(a):
    f,m,extra,kinds=a; H=HS[f]; vs=vectors(H); R=S(H,m,vs); n=len(vs); W=[('0',())] if '0' in kinds else []
    for i in range(n):
        for j in range(i,n):
            if 'C' in kinds: W.append(('C',(i,j)))
            if 'Q' in kinds: W.append(('Q',(i,j,i,j)))
    base=[0]*H.N; res=[]; first=None
    for l in R.on: base[l]=1
    for k in range(0,13):
        if first is not None and k>first+extra: break
        for c in cwr(R.el,k):
            nu=list(base)
            for l in c: nu[l]+=1
            for kind,fac in W:
                if R.ok(nu,fac,False):
                    if first is None: first=k
                    res.append((k,kind,tuple(nu),fac[:2],int(R.ok(nu,fac,True))))
    return a,first,res
if __name__=='__main__':
    import multiprocessing as mp; from collections import Counter
    out,extra,tid=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); kinds=sys.argv[4] if len(sys.argv)>4 else '0CQ'; sf=sys.argv[5] if len(sys.argv)>5 else 'w/secs3.txt'
    HS,rec,_=readmap('w/hosts.map'); todo=[(*map(int,l.split()),extra,kinds) for l in open(sf)]; st=Counter(); nf=Counter(); X={}; none=[]
    with mp.get_context('fork').Pool(12) as p, open(out,'w') as fo, open(out+'.ix','w') as fi:
        for (f,m,_,_),first,res in p.imap(work,todo):
            t=bin(m).count('1'); nf[t,first]+=1; H=HS[f]; vs=vectors(H)
            if f not in X: X[f]=Expand(H)
            if first is None: none.append((f,m))
            for k,kind,nu,fac,sh in res:
                st[t,kind,sh]+=1; u,v=(vs[fac[0]],vs[fac[1]]) if fac else (None,None)
                X[f].write(fo,tid,f,nu,X[f].num(kind,u,v)); print(tid,t,f,m,kind,k,','.join(map(str,nu)),nm(u)+'.'+nm(v) if fac else '1',sh,file=fi); tid+=1
    print('labels',sum(st.values()),'(lines, kind, also on shell)',sorted(st.items())); print('(lines, first dots): sectors',sorted(nf.items(),key=str),'without',none[:10])
