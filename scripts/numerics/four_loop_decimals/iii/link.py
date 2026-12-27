"""Data that link a compact certificate to a sector of `prob` (theorem solves_sector): moves, symmetries, zeros.
usage: link.py WIRE TEMPLATES SECTOR            (as a module: link(c, k) for c = emit.Cert)
Everything is checked here with the same conditions as in Lean (Mov.ok, relOk, Perm.ok, pairOk, Zer.ok, zeroOk, rowOk)."""
import sys,itertools
from fractions import Fraction as Fr
pass
from exist import sectors,li
R4=range(4);S0,S1=-1,0
def mat(v): u,w=v[2],v[3]; return [[u[a]*w[b]+w[a]*u[b] for b in R4] for a in R4]
def gauss(A):
    """row reduction over Q of an augmented matrix; the unique solution"""
    n=len(A[0])-1;A=[[Fr(x) for x in r] for r in A];r=0
    for c in range(n):
        p=next((t for t in range(r,len(A)) if A[t][c]),None);assert p is not None
        A[r],A[p]=A[p],A[r];z=A[r][c];A[r]=[x/z for x in A[r]]
        for t in range(len(A)):
            if t!=r and A[t][c]:y=A[t][c];A[t]=[a-y*b for a,b in zip(A[t],A[r])]
        r+=1
    assert all(not any(x for x in q) for q in A[n:]);return [A[t][n] for t in range(n)]
def moves(S):
    N,M,V=S;Ms=[mat(v) for v in V];out=[]
    for i in range(3):
        for j in range(4):
            ls=[]
            for h in range(N+M):
                X=[[(Ms[h][a][i] if b==j else 0)+(Ms[h][i][b] if a==j else 0) for b in R4] for a in R4]
                s=gauss([[m[a][b] for m in Ms]+[2*(a==b==3),X[a][b]] for a in R4 for b in range(a,4)])
                assert all(x.denominator==1 for x in s);s=[int(x) for x in s]
                cs=[(b,c) for b,c in enumerate(s[:-1]) if c]
                ls.append((cs,s[-1],-sum(c*V[b][0] for b,c in cs),-sum(c*V[b][1] for b,c in cs)))
            out.append((i,j,ls))
    return out
def terms(m):
    """Mov.terms as a dictionary {(shift, variable, component): coefficient}"""
    i,j,ls=m;o={}
    def add(sh,v,c,x):
        k=(tuple(sh),v,c);o[k]=o.get(k,0)+x
    e=lambda h:[int(a==h) for a in range(9)]
    if i==j:add([0]*9,1,9,-1)
    for h,(cs,ex,m0,m1) in enumerate(ls):
        add(e(h),0,h,-(ex*S0+m0));add(e(h),2,h,-(ex*S1+m1))
        for u,c in cs:add([a-b for a,b in zip(e(h),e(u))],0,h,c)
    return {k:v for k,v in o.items() if v}
def templ(c,op):
    o={}
    for q,sh,l in c.T:
        if q==op:
            for v,j,x in l:k=(tuple(sh),v,j);o[k]=o.get(k,0)+x
    return {k:v for k,v in o.items() if v}
def det(M):return M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])
def adj(M):
    C=lambda a,b:(-1)**(a+b)*(lambda r,s:M[r[0]][s[0]]*M[r[1]][s[1]]-M[r[0]][s[1]]*M[r[1]][s[0]])([x for x in range(3) if x!=b],[x for x in range(3) if x!=a])
    return [[C(a,b) for b in range(3)] for a in range(3)]
def span(us):
    for c in itertools.combinations(range(len(us)),3):
        A=[us[i][:3] for i in c];D=det(A)
        if D:J=adj(A);return D,[[J[a][c.index(i)] if i in c else 0 for i in range(len(us))] for a in range(3)]
    return None
def perm(S,a,b):
    """lines (source, target) and matrix A with u_source = +- u_target A, for the labels a, b"""
    N,M,V=S;src=[h for h in range(9) if a[h]>0];dst=[h for h in range(9) if b[h]>0]
    assert max(src+dst)<N and len(src)==len(dst) and all(a[h]==0 for h in range(9) if h not in src) and all(b[h]==0 for h in range(9) if h not in dst),(a,b)
    u=lambda h:list(V[h][2])
    for B in itertools.combinations(src,3):
        if det([u(h)[:3] for h in B]):break
    else:raise Exception('no span')
    for im in itertools.permutations(dst,3):
        if any(a[s]!=b[t] or V[s][:2]!=V[t][:2] for s,t in zip(B,im)):continue
        T=[u(t)[:3] for t in im];D=det(T)
        if not D:continue
        J=adj(T)
        for ex in (1,-1):
            for sg in itertools.product((1,-1),repeat=3):
                r=[[s*u(h)[j]-(ex*u(t)[3] if j==3 else 0) for j in R4] for s,h,t in zip(sg,B,im)]
                A=[[Fr(sum(J[x][y]*r[y][j] for y in range(3)),D) for j in R4] for x in range(3)]
                if any(x.denominator!=1 for q in A for x in q):continue
                A=[[int(x) for x in q] for q in A]+[[0,0,0,ex]];E=det([q[:3] for q in A[:3]])
                if abs(E)!=1:continue
                free=list(dst);prs=[]
                for h in src:
                    for t in free:
                        w=[sum(u(t)[x]*A[x][j] for x in R4) for j in R4]
                        if a[h]==b[t] and V[h][:2]==V[t][:2] and (w==u(h) or w==[-x for x in u(h)]):prs.append((h,t));free.remove(t);break
                    else:break
                if len(prs)==len(src):
                    B_=[[E*x for x in q] for q in adj([q[:3] for q in A[:3]])]
                    return tuple(prs),A,B_
    raise Exception(('no symmetry',a,b))
def rank(us):
    A=[[Fr(x) for x in u[:3]] for u in us];r=0
    for c in range(3):
        p=next((t for t in range(r,len(A)) if A[t][c]),None)
        if p is None:continue
        A[r],A[p]=A[p],A[r]
        for t in range(r+1,len(A)):y=A[t][c]/A[r][c];A[t]=[a-y*b for a,b in zip(A[t],A[r])]
        r+=1
    return r
def zer(S,z):
    """i, J, rest, w for the mask z: the powers with a bit in z are at most 0"""
    N,M,V=S;neg=[h for h in range(9) if h>=N or z>>(4*h+3)&1];pos=[h for h in range(9) if h not in neg]
    for i in list(pos)+[h for h in neg if h<N]:
        if i in pos and (V[i][0] or V[i][1]):continue
        J=[h for h in pos if h!=i]
        if rank([V[h][2] for h in J])>2:continue
        for x in range(N):
            if x!=i and x not in J and rank([V[h][2] for h in J])<2 and rank([V[h][2] for h in J+[x]])>rank([V[h][2] for h in J]):J.append(x)
        us=[V[h][2] for h in [i]+J]
        if rank(us)<3 or rank(us[1:])!=2:continue
        a,b=next((a,b) for a in us[1:] for b in us[1:] if rank([a,b])==2)
        w=[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
        assert any(w) and all(sum(p*q for p,q in zip(t,w))==0 for t in us[1:])
        rest=[h for h in neg if h not in J and h!=i]+([i] if i in neg else [])
        D,C=span(us);return i,J,sorted(rest),w,D,C
    raise Exception(('not a zero',z,pos))
def link(c,k):
    S=sectors()[k];N=S[0];assert N+S[1]==9;lim=1<<36
    mv=[];
    T={o:templ(c,o) for o in sorted({t[0] for t in c.T})}
    for m in moves(S):
        t=terms(m);s=[(o,e) for o in T for e in (1,-1) if T[o]=={a:e*x for a,x in t.items()}];assert len(s)==1,(m[:2],s)
        mv.append((*s[0],m))
    mops={o for o,_,_ in mv};sy={}
    for w in c.rows:
        o=w//lim;n=[(w>>4*i&15)-6 for i in range(9)];assert all(x<=0 for x in n[N:])
        if o<2 or o in mops:continue
        t=T[o];assert len(t)==2 and t[(0,)*9,0,9]==1;d=next(key[0] for key in t if any(key[0]));assert t[d,0,9]==-1 and sum(d)==0
        n2=[a+b for a,b in zip(n,d)];prs,A,B=perm(S,n,n2)
        sy.setdefault((prs,str(A)),(prs,A,B,[]))[3].append((w,sum((x+6)<<4*i for i,x in enumerate(n2))+k*lim))
    zr=[(z,zer(S,z)) for z in c.zs]
    return S,mv,list(sy.values()),zr
linS=lambda l:f"⟨{li(f'({b}, {x})' for b,x in l[0])}, {l[1]}, {l[2]}, {l[3]}⟩"
ll=lambda M:li(map(li,M))
def texts(k,S,mv,sy,zr):
    V=S[2]
    a=[f'({o}, {s}, ⟨{k}, {i}, {j}, {li(map(linS,ls))}⟩)' for o,s,(i,j,ls) in mv]
    b=[]
    for prs,A,B,rows in sy:
        D,C=span([V[x][2] for x,_ in prs]);D2,C2=span([V[x][2] for _,x in prs])
        b.append(f"(⟨{k}, {k}, {li(f'({x}, {y})' for x,y in prs)}, {ll(A)}, {ll(B)}, ({D}, {D2}), ({ll(C)}, {ll(C2)})⟩, {li(f'({x}, {y})' for x,y in rows)})")
    z=[f'⟨{k}, {i}, {li(J)}, {li(rest)}, {li(w)}, {D}, {ll(C)}⟩' for _,(i,J,rest,w,D,C) in zr]
    return a,b,z
if __name__=='__main__':
    from emit import Cert
    c=Cert(sys.argv[1],sys.argv[2]);k=int(sys.argv[3]);S,mv,sy,zr=link(c,k)
    print('moves',[(o,s,m[0],m[1]) for o,s,m in mv]);print('symmetries',len(sy),'rows',sum(len(x[3]) for x in sy));print('zeros',len(zr),[hex(z) for z,_ in zr])
    print(len(c.rows),'rows')
