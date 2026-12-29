"""cand.py : convergent labels (on shell, d=4) of the canonical sectors of hosts.map, with numerators of degree 0 and 1 in the scalar products.
Power counting with linear conditions on the numerator N = sum Q_ij ki.kj + sum l_i ki.p + c (Euclid, p^2=-1):
 hard, flat C of rank r: g = sum of powers outside C - 2(L-r); g<=0 nothing, g=1: Q=0 on H x H (H = momenta where the forms of C vanish), g>=2 free.
 soft, photons A of rank r: s = 4r - 2 photons - electrons in the span; s>0 free, s=0: N vanishes at order 0, s=-1: N vanishes at orders 0 and 1, less: nothing."""
import sys
from fractions import Fraction as Fr
from itertools import combinations, combinations_with_replacement as cwr
def rref(rows,n):
    rows=[list(map(Fr,r)) for r in rows]; piv=[]; k=0
    for c in range(n):
        p=next((r for r in range(k,len(rows)) if rows[r][c]),None)
        if p is None: continue
        rows[k],rows[p]=rows[p],rows[k]; q=rows[k][c]; rows[k]=[x/q for x in rows[k]]
        for r in range(len(rows)):
            if r!=k and rows[r][c]: g=rows[r][c]; rows[r]=[x-g*y for x,y in zip(rows[r],rows[k])]
        piv.append(c); k+=1
    return rows[:k],piv
def null(rows,n):
    R,piv=rref(rows,n); free=[c for c in range(n) if c not in piv]; out=[]
    for f in free:
        v=[Fr(0)]*n; v[f]=Fr(1)
        for r,c in zip(R,piv): v[c]=-r[f]
        out.append(v)
    return out
rank=lambda rows,n:len(rref(rows,n)[1]) if rows else 0
class Host:
    def __init__(s,D,const,L,N,n0):
        s.L,s.N,s.n0=L,N,n0; s.D=D; ix={}; k=0
        for i in range(L):
            for j in range(i,L): ix[i,j]=k; k+=1
        for i in range(L): ix[i,L]=k; k+=1
        s.ix=ix; s.lines=[]
        for a in range(n0):
            v=[0]*L; i0=next(i for i in range(L) if D[a][ix[i,i]]); v[i0]=1
            for j in range(L):
                if j!=i0: v[j]=D[a][ix[min(i0,j),max(i0,j)]]//2
            e=D[a][ix[i0,L]]//2; m=const[a]; assert all(D[a][ix[i,j]]==v[i]*v[j]*(1 if i==j else 2) for i in range(L) for j in range(i,L)) and all(D[a][ix[i,L]]==2*v[i]*e for i in range(L))
            s.lines.append((tuple(v),e,m))
        # invariants (N) in terms of D and 1 ; const of D_a on shell is m - e^2
        s.c=[Fr(m[0]-m[1]) for m in const]+[Fr(0)]*(N-n0)
        A=[list(map(Fr,D[a]))+[Fr(int(a==b)) for b in range(N)] for a in range(N)]; R,piv=rref(A,N); assert piv==list(range(N)); s.B=[r[N:] for r in R]
    def expand(s,q):
        """q: N coefficients of the invariants and the constant -> coefficients of D_a and the constant"""
        r=[Fr(0)]*(s.N+1); r[s.N]=q[s.N]
        for k in range(s.N):
            if q[k]:
                for a in range(s.N):
                    w=q[k]*s.B[k][a]
                    if w: r[a]+=w; r[s.N]-=w*s.c[a]
        return r
    def invform(s,a):
        """D_a as vector in invariants + constant"""
        return [Fr(x) for x in s.D[a]]+[s.c[a]]
class SecT:
    """tests of one sector"""
    def __init__(s,H,mask):
        s.H=H; L=H.L; s.on=[a for a in range(H.n0) if mask>>a&1]; s.ph=[a for a in s.on if H.lines[a][1]==0 and H.lines[a][2][0]==0]; s.el=[a for a in s.on if a not in s.ph]
        vec=lambda a:H.lines[a][0]; n=H.N+1; ix=H.ix
        def quad(h,g): # Q(h,g) as linear form
            r=[Fr(0)]*n
            for i in range(L):
                for j in range(i,L): r[ix[i,j]]=Fr(h[i]*g[j]+h[j]*g[i],2) if i!=j else h[i]*g[i]
            return r
        def lin(h):
            r=[Fr(0)]*n
            for i in range(L): r[ix[i,L]]=Fr(h[i])
            return r
        one=[Fr(0)]*n; one[-1]=Fr(1)
        fl={}
        for r in range(L):
            for c in combinations(s.on,r):
                vs=[vec(a) for a in c]
                if r and rank(vs,L)<r: continue
                cl=tuple(a for a in s.on if r and rank(vs+[vec(a)],L)==r)
                if cl in fl: continue
                Hs=null(vs,L) if r else [[Fr(int(i==j)) for j in range(L)] for i in range(L)]
                fl[cl]=(r,[quad(Hs[i],Hs[j]) for i in range(len(Hs)) for j in range(i,len(Hs))])
        s.fl=[(tuple(a for a in s.on if a not in cl),2*(L-r),q) for cl,(r,q) in fl.items()]
        so={}
        for r in range(1,len(s.ph)+1):
            for c in combinations(s.ph,r):
                vs=[vec(a) for a in c]
                if rank(vs,L)<r: continue
                cl=tuple(a for a in s.on if rank(vs+[vec(a)],L)==r)
                if cl in so: continue
                Hs=null(vs,L) if r<L else []
                R,piv=rref(vs,L); K=[[Fr(int(j==p)) for j in range(L)] for p in piv]  # complement of H
                z0=[quad(Hs[i],Hs[j]) for i in range(len(Hs)) for j in range(i,len(Hs))]+[lin(h) for h in Hs]+[one]
                z1=[lin(k) for k in K]+[quad(h,k) for h in Hs for k in K]
                so[cl]=(r,z0,z1)
        s.so=[(tuple(a for a in cl if a in s.ph),tuple(a for a in cl if a in s.el),4*r,z0,z0+z1) for cl,(r,z0,z1) in so.items()]
    def status(s,nu):
        """None: nothing converges; else the list of linear conditions on the numerator"""
        co=[]
        for out,n,q in s.fl:
            g=sum(nu[a] for a in out)-n
            if g<=0: return None
            if g==1: co+=q
        for ph,el,n,z0,z1 in s.so:
            g=n-2*sum(nu[a] for a in ph)-sum(nu[a] for a in el)
            if g<=-2: return None
            if g==0: co+=z0
            elif g==-1: co+=z1
        return co
    def conv0(s,nu):
        return all(sum(nu[a] for a in out)>n for out,n,q in s.fl) and all(n>2*sum(nu[a] for a in ph)+sum(nu[a] for a in el) for ph,el,n,_,_ in s.so)
def readmap(fn):
    t=open(fn).read().split(); NF,L,N,n0=map(int,t[:4]); i=4; Hs=[]
    for f in range(NF):
        D=[[int(x) for x in t[i+N*a:i+N*a+N]] for a in range(N)]; i+=N*N; c=[tuple(int(y) for y in x.split(':')) for x in t[i:i+n0]]; i+=n0; Hs.append(Host(D,c,L,N,n0))
    rec=[]
    while i<len(t):
        a,b,c,d,k=map(int,t[i:i+5]); X=[t[i+5+g*L*(L+1):i+5+(g+1)*L*(L+1)] for g in range(k+1)]; i+=5+(k+1)*L*(L+1); rec.append((a,b,c,d,X))
    return Hs,rec,(NF,L,N,n0)
def cands(H,mask,extra,num,maxdots,photonmax=2):
    """dots: all with total <= dmin+extra; yields (kind, nu, [(coef D.., const)])"""
    S=SecT(H,mask); N=H.N; n0=H.n0; res=[]; base=[0]*N
    for a in S.on: base[a]=1
    if not S.on: return res
    def dots(lines,k):
        for c in cwr(lines,k):
            nu=list(base)
            for a in c: nu[a]+=1
            yield tuple(nu)
    dmin=None
    for k in range(maxdots+1):
        if dmin is not None and k>dmin+extra: break
        for nu in dots(S.el,k):
            if S.conv0(nu):
                if dmin is None: dmin=k
                res.append((0,nu,None))
    if num:
        n=N+1; d1=None
        for k in range(maxdots+1):
            if d1 is not None and k>d1+extra: break
            for nu in dots(S.on if photonmax>1 else S.el,k):
                if any(nu[a]>photonmax for a in S.ph): continue
                co=S.status(nu)
                if co is None: continue
                W=null(co,n) if co else [[Fr(int(i==j)) for j in range(n)] for i in range(n)]
                if not W: continue
                if d1 is None: d1=k
                # known: 1 and D_a with convergent lower labels
                kn=[]
                if S.conv0(nu): kn.append([Fr(0)]*N+[Fr(1)])
                for a in S.on:
                    if nu[a]>1 or True:
                        m=list(nu); m[a]-=1
                        if m[a]==0:
                            sm=mask&~(1<<a); ok=False
                            if rank([H.lines[b][0] for b in S.on if b!=a],H.L)==H.L: ok=SecT_cached(H,sm).conv0(m)
                        else: ok=S.conv0(m)
                        if ok: kn.append(H.invform(a))
                R=[r for r in kn]; rk=rank(R,n) if R else 0
                for w in W:
                    if rank(R+[w],n)>rk: R.append(w); rk+=1; res.append((1,nu,H.expand(w)))
    return res
_c={}
def SecT_cached(H,m):
    k=(id(H),m)
    if k not in _c: _c[k]=SecT(H,m)
    return _c[k]
def lines_of(tid,f,H,c):
    kind,nu,q=c
    if kind==0: return ['%d %d %s 1 0 0 1'%(tid,f,' '.join(map(str,nu)))]
    o=[]
    for a in range(H.N):
        if q[a]: m=list(nu); m[a]-=1; o.append('%d %d %s 1 0 0 %s'%(tid,f,' '.join(map(str,m)),q[a]))
    if q[H.N]: o.append('%d %d %s 1 0 0 %s'%(tid,f,' '.join(map(str,nu)),q[H.N]))
    return o
def work(a):
    f,m,extra,num,maxdots,phm=a; return a,cands(HS[f],m,extra,num,maxdots,phm)
if __name__=='__main__':
    import multiprocessing as mpp; Pool=mpp.get_context("fork").Pool
    mp,out,lo,extra,num,maxdots,phm,nproc=sys.argv[1],sys.argv[2],*map(int,sys.argv[3:9])
    HS,rec,(NF,L,N,n0)=readmap(mp); reps=sorted({(c,d) for a,b,c,d,X in rec},key=lambda x:(-bin(x[1]).count('1'),x))
    todo=[(f,m,extra,num,maxdots,phm) for f,m in reps if bin(m).count('1')>=lo]
    from collections import Counter
    st=Counter(); tid=int(sys.argv[9]) if len(sys.argv)>9 else 10; no=[]
    with Pool(nproc) as p, open(out,'w') as fo, open(out+'.ix','w') as fi:
        for a,cs in p.imap(work,todo):
            f,m=a[:2]; t=bin(m).count('1')
            if not any(c[0]==0 for c in cs): no.append((t,f,m,sum(1 for c in cs)))
            for c in cs:
                st[t,c[0]]+=1
                for l in lines_of(tid,f,HS[f],c): print(l,file=fo)
                print(tid,t,f,m,c[0],','.join(map(str,c[1])),'' if c[0]==0 else ';'.join(map(str,c[2])),file=fi); tid+=1
    print('candidates by (lines, numerators)',sorted(st.items())); print('sectors',len(todo),'without a convergent label free of numerators',len(no),Counter(x[0] for x in no),'of these without any',sum(x[3]==0 for x in no))
