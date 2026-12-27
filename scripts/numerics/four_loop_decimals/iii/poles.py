"""Bounds for the poles at d = 4 of the labels of sectors of group III, by classes of faces with common tables.

usage: poles.py NAME     NAME = PoleAll, PoleBGHJ or PoleKey
Writes OUT/NAME/{Cone*,Table*,Sector*}.lean. Which labels occur is read from the files NAME of the
repository (the tables tL of the classes and the faces of the sectors); everything else is computed:
the facets of the cones, the certificates that they are complete, and the orders of the poles.
"""
import itertools,math,os,re,sys,textwrap
from collections import Counter,defaultdict
from functools import lru_cache
import numpy as np
from scipy.spatial import ConvexHull
import paths
def facets(E):
    """facets of the convex hull of the points E (integers): primitive (mu,m), <mu,a> >= m"""
    E=np.array(sorted(E));n=E.shape[1]
    if n==1:lo,hi=E.min(),E.max();return [((1,),int(lo)),((-1,),int(-hi))]
    H=ConvexHull(E,qhull_options='Qt' if n<5 else 'Qx Qt');r=set()
    for e in H.equations:
        v=-e[:-1];k=np.abs(v)[np.abs(v)>1e-9].min();ok=False
        for q in range(1,13):
            w=v/k*q;i=np.rint(w)
            if np.abs(w-i).max()<1e-6:ok=True;break
        assert ok,v
        mu=[int(t) for t in i];g=math.gcd(*mu);mu=tuple(t//g for t in mu);m=int((E@np.array(mu)).min())
        assert np.linalg.matrix_rank(E[E@np.array(mu)==m]-E[E@np.array(mu)==m][0])==n-1
        r.add((mu,m))
    return sorted(r)
def make(inc):
    @lru_cache(None)
    def B(v):
        bad=[j for j,t in enumerate(v) if t<=0]
        if not bad:return 0
        best=99
        # try first the rows below zero, which cost nothing
        for j in sorted(bad,key=lambda j:v[j]==0):
            c=(v[j]==0);w=0
            for a in inc:
                if a[j]>0:
                    w=max(w,B(tuple(min(p+q,1) for p,q in zip(v,a))))
                    if c+w>=best:break
            best=min(best,c+w)
            if best==0 or best==lower(v):break
        return best
    def lower(v):return 1 if all(t>=0 for t in v) and any(t==0 for t in v) else 0
    return B
def li(l):return '['+', '.join(map(str,l))+']'
def wrap(s,n=96):
    out=[];cur=''
    for w in s.split(' '):
        if len(cur)+len(w)+1>n:out.append(cur);cur=w
        else:cur=(cur+' '+w) if cur else w
    return '\n  '.join(out+[cur])
def dot(u,v):return sum(a*b for a,b in zip(u,v))
def cert(n,Lp,ex,U):
    """ex: exponents, U: rows (mu,-m). Returns the rows with the start rows added, and the steps."""
    e=lambda j,k=1:tuple(k if i==j else 0 for i in range(n))
    u0=[tuple([-1]*n+[Lp])]+[e(i)+(0,) for i in range(n)];V=[tuple([0]*n+[1])]+[e(i,Lp)+(1,) for i in range(n)]
    US=list(u0);steps=[];rest=[u for u in U if u not in u0]
    Z={v:frozenset(k for k,u in enumerate(US) if dot(u,v)==0) for v in V}
    while rest:
        # the row that makes the fewest new vectors
        best=min(rest,key=lambda p:sum(dot(p,v)>0 for v in V)*sum(dot(p,v)<0 for v in V));rest.remove(best);p=best;k=len(US);W=[]
        P=[v for v in V if dot(p,v)>0];M=[v for v in V if dot(p,v)<0]
        for a in P:
            for b in M:
                c=Z[a]&Z[b]
                if len(c)<n-1 or any(v!=a and v!=b and c<=Z[v] for v in V):continue
                x,y=dot(p,a),-dot(p,b);w=[y*s+x*t for s,t in zip(a,b)];g=math.gcd(*w);W.append(tuple(t//g for t in w))
        W=sorted(set(W));US.append(p);steps.append((p,W));V=[v for v in V if dot(p,v)>=0]+W
        Z={v:frozenset(k for k,u in enumerate(US) if dot(u,v)==0) for v in V}
    T={tuple(a)+(1,) for a in ex}
    assert set(V)<=T,(len(set(V)-T),list(set(V)-T)[:3]);return u0,steps,V
sys.setrecursionlimit(1000000)
SRC=paths.SRC/'Sectors.lean'
fams='abcdghij'
def sectors():
    t=open(SRC).read();t=t[t.index('def prob'):];t=t[t.index('⟨3, -1, 0, [')+len('⟨3, -1, 0, ['):];t=t[:t.index(']⟩]⟩\n')+2] if ']⟩]⟩\n' in t else t
    t=' '.join(t.split());out=[]
    for m in re.finditer(r'⟨(\d+), (\d+), \[(⟨.*?\]⟩)\]⟩',t):
        vs=re.findall(r'⟨(-?\d+), (-?\d+), \[([-\d, ]+)\], \[([-\d, ]+)\]⟩',m.group(3))
        out.append((int(m.group(1)),int(m.group(2)),[(int(a),int(b),eval('['+u+']'),eval('['+v+']')) for a,b,u,v in vs]))
    return out
def SQ():
    # the sectors 31, 32 of `square` (Num/PoleSquare.lean): the sectors 25, 26 with squares in place of the two products
    S=sectors();return [(S[k][0],S[k][1],S[k][2][:7]+[(0,0,[1,0,0,0],[1,0,0,0])]*2) for k in (25,26)] if len(S)==31 else []
prb=lambda k:'square' if k>=31 else 'prob'
def cod9(a):return sum(x*16**i for i,x in enumerate(a))
def nl(x):return f'(nat_lit {x})'
def enc(l):
    r=0
    for d in reversed(l):assert 0<=d<8,l;r=r*16+d
    return r
def tab(items):
    items=sorted(items)
    def go(a,b):
        if a>=b:return '.leaf'
        m=(a+b)//2;return f'(.node {go(a,m)} {nl(items[m][0])} {nl(items[m][1])} {go(m+1,b)})'
    return go(0,len(items))
# polynomials as dict exponent -> integer
def mul(p,q):
    r=defaultdict(int)
    for a,c in p.items():
        for b,e in q.items():r[tuple(x+y for x,y in zip(a,b))]+=c*e
    return {a:c for a,c in r.items() if c}
def add(p,q,s=1):
    r=defaultdict(int,p)
    for b,e in q.items():r[b]+=s*e
    return {a:c for a,c in r.items() if c}
def det(M):
    if not M:return {(0,)*9:1}
    r={}
    for j in range(len(M)):
        if M[0][j]:r=add(r,mul(M[0][j],det([[x for i,x in enumerate(l) if i!=j] for l in M[1:]])),(-1)**j)
    return r
def tau(sec,s0,s1):
    n,m,V=sec;K=n+m;e=lambda h:tuple(int(i==h) for i in range(K));assert K==9 and all(u==v for _,_,u,v in V)
    M=[[{e(h):V[h][2][i]*V[h][2][j] for h in range(K) if V[h][2][i]*V[h][2][j]} for j in range(4)] for i in range(4)]
    U=det([l[:3] for l in M[:3]]);W=det(M)
    A=add(mul({e(h):V[h][0] for h in range(K) if V[h][0]},U),W,s0);B=add(mul({e(h):V[h][1] for h in range(K) if V[h][1]},U),W,s1)
    return U,{a:(A.get(a,0),B.get(a,0)) for a in sorted(set(A)|set(B))}
def tables(k,X,L):
    n=len(k[0]);E=list(k);fa=facets(E);deg=((-1,)*n,-4);rows=[u for u in fa if u!=deg and u[1]!=0]
    inc=sorted(set(tuple(sum(p*q for p,q in zip(mu,a))-m for mu,m in rows) for a in E));P={};B=make(inc)
    EX=sorted({(e,tuple(sum(p*q for p,q in zip(mu,a))-m for mu,m in rows)) for e,a in X})
    w=[max([0]+[-(q[i]//e) for e,q in EX]) for i in range(len(rows))];Q={}
    def addP(v):
        if v in P:return P[v][0]
        bad_=[j for j,t in enumerate(v) if t<=0]
        if not bad_:P[v]=(0,None);return 0
        b=None
        for j in sorted(bad_,key=lambda j:v[j]==0):
            c=(v[j]==0)+max(B(tuple(min(p+q,1) for p,q in zip(v,a))) for a in inc if a[j]>0)
            if b is None or c<b[0]:b=(c,j)
            if b[0]==B(v):break
        P[v]=b
        for a in inc:
            if a[b[1]]>0:addP(tuple(min(p+q,1) for p,q in zip(v,a)))
        return b[0]
    def addQ(r,v):
        v=tuple(min(t,1+r*z) for t,z in zip(v,w))
        if r==0:return addP(tuple(min(t,1) for t in v))
        if (r,v) in Q:return Q[r,v]
        p=0
        for e,q in EX:
            if e<=r:p=max(p,addQ(r-e,tuple(x+y for x,y in zip(v,q))))
        Q[r,v]=p;return p
    lab={(r,nu):addQ(r,tuple(sum(a*b for a,b in zip(mu,nu))-2*m for mu,m in rows)) for r,nu in sorted(L)}
    return rows,fa,w,P,Q,lab
ORDER=[]
def used(name):
    """The labels, sector by sector: every face of the sector with the powers in the table of its class.

    The tables of a class depend only on the powers of its lines and on the total power of the
    numerators, so one label for each pair is enough."""
    d=paths.SRC/name;tabs={}
    num=lambda s:[int(x) for x in re.findall(r'nat_lit\s+(\d+)',s)]
    for fn in d.glob('Table*.lean'):
        for m in re.finditer(r'^def tL(\d+) : LineCont\.Pack\.Tab := (.*?)(?=\n\S)',fn.read_text(),re.M|re.S):tabs[int(m[1])]=num(m[2])[::2]
    ks=[int(f.stem[6:]) for f in d.glob('Sector*.lean')]
    for k in sorted(ks,key=lambda k:ORDER.index(k) if k in ORDER else k):
        t=(d/f'Sector{k}.lean').read_text();t=t[t.index(f'def faces{k} '):];t=t[:t.index('\n\n')];L=[]
        for c,g,o in re.findall(r'cert(\d+)\s+\[(.*?)\]\s+\[(.*?)\]',t,re.S):
            g,o=num(g),num(o)
            for y in tabs[int(c)]:
                n=[0]*9
                for i in g:n[i]=y%16;y//=16
                if y:n[o[0]]=-y
                L.append(k*16**9+sum((x+6)*16**i for i,x in enumerate(n)))
        yield k,L
ck=' := by decide +kernel'
def emit_class(o,c,k,X,L):
    cod=lambda a:sum(x*16**i for i,x in enumerate(a));n=len(k[0]);A=sorted(k,key=cod);rows,fa,w0,P,Q,lab=tables(k,X,L);K=n+1;deg=((-1,)*n,-4)
    full=[u for u in rows]+[u for u in fa if u not in rows]
    u0,st,_=cert(n,4,A,[tuple(mu)+(-m,) for mu,m in full]);have=set(full)
    full+=[(u[:-1],-u[-1]) for u in u0 if (u[:-1],-u[-1]) not in have]
    w={u:0 for u in full};w.update(zip(rows,w0));R=len(full);U=[list(mu)+[-m,w[(mu,m)]] for mu,m in full];pos=[full.index(u) for u in rows]
    short={tuple(u[:-1]):u if u[-1] else u[:-1] for u in U};nz=sum(1<<i for i,u in enumerate(U) if u[n])
    rowF=lambda u,a:sum(p*q for p,q in zip(u,a))+u[n];dg=lambda i,v:0 if full[i]==deg else v
    def state(v):
        d=[0]*R
        for i,q in zip(pos,v):d[i]=q
        return enc(d)
    EE=sorted([(a,0) for a in A]+[(a,e) for e,a in X],key=lambda z:cod(z[0]+(z[1],)));As=[enc([dg(i,rowF(u,a)) for i,u in enumerate(U)]) for a in A];Es=[]
    for a,e in EE:
        ra=[e*u[n+1]+rowF(u,a) for u in U];assert min(ra)>=0
        Es.append((e*16**n,enc([dg(i,q) for i,q in enumerate(ra)])))
    PP=[(state([1-q for q in v]),p+8*(0 if j is None else pos[j])) for v,(p,j) in P.items()]
    QQ=[(r*16**n*2**(4*R)+state([1+r*z-q for q,z in zip(v,w0)]),p+8*n) for (r,v),p in Q.items()]
    cols=[]
    for b,f in ((1024,lambda u:1),(16,lambda u:0 if tuple(u[:n])==deg[0] and u[n]==4 else 1)):
        cc=[sum(f(u)*u[i]*b**j for j,u in enumerate(U)) for i in range(n+2)];cols+=[li(nl(max(q,0)) for q in cc),li(nl(max(-q,0)) for q in cc)]
    def vp(u):
        p,q,z=([0]*n+[1],[],0) if tuple(u[:n])==deg[0] and u[n]==4 else ([max(q,0) for q in u[:n+1]],[max(-q,0) for q in u[:n+1]],u[n+1])
        return f'({li(map(nl,p))}, {li(map(nl,q))}, {nl(z)})'
    H,HK,mk=(nl(v) for v in (sum(8*16**i for i in range(R)),sum(8*16**i for i in range(K)),sum(1016*1024**i for i in range(R))))
    gl=li(map(nl,range(n)));bs=li([nl(0)]*n+[nl(1)]);ws=[sum(a[i] for a in A) for i in range(n)];Et=[x for x in Es if x[0]]
    o+=[f'/-! ### The class {c}: {n} lines -/','',
      f'noncomputable def A{c} : List (List ℕ) := '+wrap(li(nl(cod(a)) for a in A)+f'.map (digsK {n})'),
      f'def tE{c} : LineCont.Pack.Tab := '+wrap(tab([(cod(a+(e,)),0) for a,e in EE])),f'noncomputable def E{c} : List (List ℕ) := (keysK tE{c}).map (digsK {n+1})',
      f'def U{c} : List (List ℤ) := '+wrap(li(li(u) for u in short.values())),
      f'def S{c} : List (List ℤ × List (List ℤ)) := '+wrap(li(f'({li(short[tuple(p)])}, {li(map(li,W))})' for p,W in st)),
      f'theorem ok{c} : FacetFamily.Ok {n} (A{c}.map fun a => (a, 1)) U{c} ![{", ".join(map(str,ws))}] {len(A)} 4 S{c}'+ck,
      f'noncomputable def F{c} : FacetFamily {n} := FacetFamily.ofCheck (A{c}.map fun a => (a, 1)) U{c} _ _ 4 S{c} ok{c}',
      f'def As{c} : List ℕ := '+wrap(li(map(nl,As))),
      f'def Es{c} : List (ℕ × ℕ) := '+wrap(li(f'({nl(a)}, {nl(b)})' for a,b in Es)),
      f'def Et{c} : List (ℕ × ℕ) := '+wrap(li(f'({nl(a)}, {nl(b)})' for a,b in Et)),
      f'def V{c} : List (List ℕ × List ℕ × ℕ) := '+wrap(li(map(vp,U))),f'def C{c} : Cols := '+wrap('⟨'+', '.join(cols)+'⟩'),
      f'def tP{c} : LineCont.Pack.Tab := '+wrap(tab(PP)),f'def tQ{c} : LineCont.Pack.Tab := '+wrap(tab(QQ)),
      f'theorem hP{c} : tP{c}.all (stepPk {H} {nl(nz)} As{c} tP{c}) = true'+ck,
      f'theorem hQ{c} : tQ{c}.all (stepQk {H} {HK} {nl(4*R)} Et{c} tP{c} tQ{c}) = true'+ck,
      f'theorem class{c} : PoleClass 3 {n} A{c} E{c} fun p l => labK {gl} {bs} V{c} {nl(4*R)} tP{c} tQ{c} p l :=',
      f'  poleClass_of_checks F{c} (As := As{c}) (nz := {nl(nz)}) (Es := Es{c})',f'    (Et := Et{c}) (C := C{c}) (mk := {mk})',
      '    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)','    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)','    (by decide +kernel) (by decide +kernel)',
      f'    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP{c} hQ{c} (by decide +kernel)',
      f'theorem codes{c} : codesOk 3 {n} {nl(len(A))} A{c} E{c} tE{c} := by\n  unfold codesOk\n  decide +kernel',
      f'def tL{c} : LineCont.Pack.Tab := '+wrap(tab([(sum(x*16**i for i,x in enumerate(nu))+r*16**n,p) for (r,nu),p in lab.items()])),
      f'theorem labs{c} : tL{c}.all (fun y v => labK {gl} {bs} V{c} {nl(4*R)} tP{c} tQ{c} (v % 8) (decL {n} y)) = true'+ck,
      f'noncomputable def cert{c} : ClassCert 3 :=\n  ⟨{nl(n)}, {nl(len(A))}, A{c}, E{c}, tE{c}, tL{c}, _, class{c}, codes{c}, labs{c}⟩','']
    return n,gl,bs,R,lab,len(P),len(Q)
def canon(E):
    n=len(E[0]);col=[0]*n
    while True:   # refinement of the colours of the variables
        rk=[tuple(sorted((a[i],tuple(sorted((col[j],a[j]) for j in range(n) if j!=i))) for a in E)) for i in range(n)]
        s=sorted(set(zip(col,rk)));new=[s.index((col[i],rk[i])) for i in range(n)]
        if len(set(new))==len(set(col)):break
        col=new
    cells=[[i for i in range(n) if col[i]==c] for c in sorted(set(col))];best=None
    for p in itertools.product(*[itertools.permutations(c) for c in cells]):
        o=[i for c in p for i in c];k=tuple(sorted(tuple(a[i] for i in o) for a in E))
        if best is None or k<best[0]:best=(k,o)
    return best

HEAD="""/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

%s

/-!
# %s

%s
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.%s

"""
def fmt(body):
    out=[]
    for l in body:
        for z in l.split('\n'):
            if len(z)<=99:out.append(z)
            else:
                q=z.replace(ck,' :=');p=q[:len(q)-len(q.lstrip())];out+=[q] if len(q)<=99 else textwrap.wrap(q.strip(),98,initial_indent=p,subsequent_indent=p+'  ',break_long_words=False,break_on_hyphens=False)
                if q!=z:out.append('  by decide +kernel')
    return '\n'.join(out)
if __name__=='__main__':
    NAME=sys.argv[1];OUT=str(paths.OUT/NAME);MOD='QED.FourLoop.SetThree.Num.'+NAME;SEC=sectors()+SQ();cl={};JOB=[]
    os.makedirs(OUT,exist_ok=True)
    for k,labels in used(NAME):
        U,F=tau(SEC[k],-1,0);U,F=({a:z[a] for a in sorted(z)} for z in (U,F));G=sorted(set(U)|set(F));by=defaultdict(list)
        for x in labels:
            by[tuple(i for i in range(9) if x//16**i%16>6)].append(tuple(x//16**i%16-6 for i in range(9)))
        fs=[]
        for S,ls in sorted(by.items(),key=lambda z:(len(z[0]),z[0])):
            off=[i for i in range(9) if i not in S];E=sorted({tuple(a[i] for i in S) for a in G if all(a[i]==0 for i in off)})
            assert S and S[-1]<SEC[k][0],('positive power off the lines',S);assert any(sum(a)==3 for a in E) and any(sum(a)==4 for a in E),('vanishing sector',S)
            for a in E:
                assert sum(a)!=3 or U[[b for b in G if tuple(b[i] for i in S)==a and sum(b)==3][0]]>0
            X={(sum(a[i] for i in off),tuple(a[i] for i in S)) for a in G if any(a[i] for i in off)};ky,o=canon(E);c=cl.setdefault(ky,[set(),set()])
            c[0]|={(e,tuple(a[i] for i in o)) for e,a in X};c[1]|={(sum(max(0,-n[i]) for i in off),tuple(n[S[i]] for i in o)) for n in ls};fs.append((ky,[S[i] for i in o],sorted(set(ls))))
        JOB.append((k,U,F,fs))
    order=sorted(cl,key=lambda k:(len(k[0]),len(k)));num={k:i for i,k in enumerate(order)};info={};A_=[];B_=[]
    for i,k in enumerate(order):
        o=[];n,gl,bs,R,lab,a,b=emit_class(o,i,k,*cl[k]);j=[q for q,l in enumerate(o) if l.startswith(f'def tP{i} ')][0];info[k]=(gl,bs,R,lab,n,len(k))
        d=lambda x,t:[f'/-- {t} -/',x];oo=[]
        DOC={'A':'The exponents of the class %d.','tE':'The exponents of the class %d with the total power of the variables off the face, packed.','E':'The same exponents as lists.','U':'The rows of the class %d, with the losses.','S':'The completeness of the rows of the class %d.','F':'The facet family of the class %d.','As':'The packed raises of the exponents.','Es':'The packed raises of all exponents.','Et':'The packed raises of the exponents of numerators.','V':'The rows as pairs of natural numbers.','C':'The columns of the rows.','tP':'The orders for the states without numerators.','tQ':'The orders for the states with numerators.','tL':'The orders of the labels of the class %d.','cert':'The tables of the class %d with their checks.'}
        for l in o:
            m=re.match(r'(noncomputable )?def ([A-Za-z]+)%d '%i,l)
            if m:q=DOC[m.group(2)];oo.append(f'/-- {q%i if "%d" in q else q} -/')
            oo.append(l)
        j=[q for q,l in enumerate(oo) if l.startswith(f'def tP{i} ')][0]-1;A_.append((i,fmt(oo[:j])));B_.append((i,fmt(oo[j:])));print('class',i,'lines',n,'exponents',len(k),'P',a,'Q',b,'labels',len(lab),'orders',sorted(Counter(lab.values()).items()),flush=True)
    def pack(X,lim):
        out=[]
        for i,t in X:
            n=t.count('\n')+2
            if out and out[-1][0]+n<=lim:out[-1][0]+=n;out[-1][1].append(i);out[-1][2].append(t)
            else:out.append([n,[i],[t]])
        return out
    pa,pb=pack(A_,700),pack(B_,900);files={}
    for q,(_,ii,t) in enumerate(pa):files[f'Cone{q+1}']=HEAD%('public import QED.DimReg.GaussCert.PoleSector','Classes of faces: exponents and rows','For the classes %d to %d of faces of the sectors, the exponents of the two polynomials and\nthe rows of the cone that they span, with a certificate that the rows are complete.'%(ii[0],ii[-1]),NAME)+'\n'.join(t)
    for q,(_,ii,t) in enumerate(pb):
        im='\n'.join(f'public import {MOD}.Cone{r+1}' for r,x in enumerate(pa) if set(x[1])&set(ii))
        files[f'Table{q+1}']=HEAD%(im,'Classes of faces: tables of the pole orders','For the classes %d to %d of faces, a bound for the order of the pole at `d = 4` for\nevery power of the lines and every total power of the numerators that occurs in the labels.'%(ii[0],ii[-1]),NAME)+'\n'.join(t)
    C=Counter();TESTS=[]
    for k,U,F,fs in JOB:
        g=sorted({num[f[0]] for f in fs});im='\n'.join([f'public import {MOD}.Table{r+1}' for r,x in enumerate(pb) if set(x[1])&set(g)]+[f'public import QED.FourLoop.SetThree.Num.'+('PoleSquare' if k>=31 else f'Exist{fams[k//3].upper()}')])
        o=[f'/-- The two polynomials of the sector {k} in all nine variables. -/',f'def tau{k} : GaussCert.Tab := ⟨'+wrap(li(f'({li(map(nl,a))}, {c})' for a,c in U.items())+', '+li(f'({li(map(nl,a))}, {x}, {y})' for a,(x,y) in F.items()))+'⟩','',
            f'theorem full{k} : tau{k}.fullOk {prb(k)} {k} = true'+ck,'',f'/-- The packed monomials of the sector {k}. -/',
            f'def Ds{k} : List (ℕ × ℕ) := '+wrap(li(f'({nl(cod9(a))}, {nl(v)})' for a,v in [(a,3+8*(c>=1)) for a,c in U.items()]+[(a,4+8*(x>=0 and y>=0 and x+y>=1)) for a,(x,y) in F.items()])),'',
            f'theorem sec{k} : tau{k}.sectorOk 9 Ds{k} := by\n  unfold GaussCert.Tab.sectorOk\n  decide +kernel','']
        TL=[];FT=[]
        for ky,g,ls in fs:
            gl,bs,R,lab,n,na=info[ky]
            for nn in ls:p=lab[sum(max(0,-x) for x in nn),tuple(nn[i] for i in g)];TL.append((k*16**9+sum((x+6)*16**i for i,x in enumerate(nn)),p));C[p]+=1
            FT.append((sum(2**i for i in g),f'cert{num[ky]} {li(map(nl,g))} {li(nl(i) for i in range(9) if i not in g)}'))
        def tree(a,b):
            if a>=b:return '.leaf'
            m=(a+b)//2;return f'(.node {tree(a,m)} {nl(FT[m][0])} {FT[m][1]} {tree(m+1,b)})'
        FT.sort();o+=[f'/-- The faces of the sector {k} with their classes. -/',f'noncomputable def faces{k} : FaceTree 3 := '+wrap(tree(0,len(FT))),'',
          f'theorem okFaces{k} : faces{k}.ok {SEC[k][0]} 9 Ds{k} = true'+ck,'',
          f'/-- **The pole orders of the labels of the sector {k}{" of `square`" if k>=31 else ""}**, for `d → 4` and locally uniformly in `t > 0`. -/',
          f'theorem isBigO{k} {{κ p : ℕ}} (h : faces{k}.bound {k} κ p = true) {{l : Filter ℝ}} (hl : l ≤ 𝓝 4)\n    (hi : ∀ᶠ d : ℝ in l, Irr d) {{t₀ : ℝ}} (ht₀ : 0 < t₀) :\n    (fun x : ℝ × ℝ => {prb(k)}.value x.1 x.2 κ) =O[l ×ˢ 𝓝 t₀] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p :=',
          f'  Prob.isBigO_value_of_bound (fun _ _ hd ht => fine{k} hd ht) full{k} sec{k} okFaces{k} h hl hi ht₀','']
        TESTS.append((k,TL))
        files[f'Sector{k}']=HEAD%(im,f'The pole orders of labels of the sector {k}'+(' of `square`' if k>=31 else ''),f'If the look-up `faces{k}.bound` finds the order `p` for a label of the sector, then its value is\n`O((d - 4)⁻ᵖ)`, for `d → 4` and locally uniformly in the parameter `t > 0`.',NAME)+fmt(o)
    for f,t in files.items():
        t=t.rstrip('\n')+f'\n\nend QED.FourLoop.SetThree.Num.{NAME}\n';L=t.split('\n');bad=[i for i,l in enumerate(L,1) if len(l)>99];print(f'{f}.lean','lines',len(L),'bytes',len(t.encode()),'too long',bad[:5]);open(f'{OUT}/{f}.lean','w').write(t)
    print('classes',len(cl),'labels by order',sorted(C.items()))
