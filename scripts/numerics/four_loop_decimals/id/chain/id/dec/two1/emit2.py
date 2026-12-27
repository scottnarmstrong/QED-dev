"""Two loop momenta; argument certs: Num/Rel/TwoCerts, TwoMoves; argument sectors: Num/Rel/SectorsTwoWords."""
import sys,json,math,itertools
from fractions import Fraction as Fr
ROOT='@W@/id/dec/'; OUT='@W@/repo/QED/FourLoop/SetOneD/Num/Rel/'
TWO=json.load(open(ROOT+'two/two.json')); LL=2; R4=range(3); CONST=5
HEAD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

%s
/-!
%s
-/

@[expose] public section

%s
namespace QED.FourLoop.QuenchedLoop.Num.%s

'''
def li(l): return '['+', '.join(map(str,l))+']'
def wrap(s,n=98,ind='  '):
    out=[];cur=''
    for w in s.split(' '):
        if cur and len(cur)+len(w)+1>n: out.append(cur);cur=ind+w
        else: cur=(cur+' '+w) if cur else w
    return '\n'.join(out+[cur]).replace('~',' ')
DOTS=[[0,0],[0,1],[1,1],[0,2],[1,2]]
B0={S['k']:S for S in TWO['sectors']}
def mk(k0,aux): return dict(lines=B0[k0]['lines'],aux=aux,moves=B0[k0]['moves'],data=k0)
SECS={k:mk(k,B0[k]['aux']) for k in range(8)}; SECS[8]=mk(1,DOTS); SECS[9]=mk(3,DOTS); SUBS={10:(0,1,2,3),11:(1,2,3,4),12:(0,1,3,4)}; SECS.update({k:mk(2,[DOTS[i] for i in v]) for k,v in SUBS.items()})
SECR={0:mk(0,[]),1:mk(4,[[0,1]]),2:mk(0,DOTS[:3])}
PROB={'s':(SECS,{k:k for k in range(8)},{8:1,9:1,10:2,11:2,12:2}),'rest':(SECR,{0:0,4:1},{2:0})}
def use(p):
    global SEC,NEW,EXT,RT,_mv,_rt
    SEC,NEW,EXT=PROB[p]; _mv={}; _rt={}
    RT={(NEW[k],tuple(I),t):(n,v and [NEW[v[0]],v[1]]) for n,(k,I,t,v) in enumerate(TWO['routes']) if k in NEW and (v is None or v[0] in NEW)}
    for k,k2 in EXT.items(): RT[k,tuple(range(nl(k))),0]=(1000+k,[k2,'ext'])
def nl(k): return len(SEC[k]['lines'])
def nv(k): return nl(k)+len(SEC[k]['aux'])
def var(k,h):
    """(a,b,u,v): constant a+b t, form (u v^T + v u^T)/2"""
    S=SEC[k]; n=nl(k)
    if h<n: m,v=S['lines'][h]; return m,0,v,v
    i,j=S['aux'][h-n]
    return 0,0,[2*(a==i) for a in R4],[1*(a==j) for a in R4]
def mat(V): _,_,u,v=V; return [[u[a]*v[b]+v[a]*u[b] for b in R4] for a in R4]
def det(A):
    if not A: return 1
    return sum((-1)**j*A[0][j]*det([r[:j]+r[j+1:] for r in A[1:]]) for j in range(len(A)) if A[0][j])
def lin(cs,e=0,m0=0,m1=0): return ([(b,c) for b,c in cs if c],e,m0,m1)
def linS(l): return f'⟨{li(f"({b}, {c})" for b,c in l[0])}, {l[1]}, {l[2]}, {l[3]}⟩'
def deg(k,h): return 1 if h>=nl(k) else 0
def conv(k,h,k2,den,l):
    """a data form of the variable h (sector k) in the variables of k2, in the doubled basis"""
    cs=[];e=m0=Fr(0)
    for idx,c in l:
        for a,b,x in c:
            assert a==0; y=Fr(x,den)*2**deg(k,h)
            if idx<CONST: assert b==0 and idx<nv(k2); cs.append((idx,y/2**deg(k2,idx)))
            elif b==1: e+=y
            else: assert b==0; m0+=y
    for x in [c for _,c in cs]+[e,m0]: assert x.denominator==1,(k,h,k2,den,l)
    return lin([(b,int(c)) for b,c in cs],int(e),int(m0))
def checkform(target,a0,l,mats,ms):
    for i in R4:
        for j in R4: assert target[i][j]==sum(c*mats[b][i][j] for b,c in l[0])+(2*l[1] if i==j==LL else 0)
    assert a0==sum(c*ms[b] for b,c in l[0])+l[2]
def move(k,t):
    i,j=t; sh=next(z for a,b,z in SEC[k]['moves'] if (a,b)==(i,j)); T={h:l for h,l in sh}
    V=[var(k,h) for h in range(nv(k))]; Ms=[mat(v) for v in V]; ls=[]
    for h in range(nv(k)):
        l=conv(k,h,k,2,T.get(h,[])); X=[[(Ms[h][a][i] if b==j else 0)+(Ms[h][i][b] if a==j else 0) for b in R4] for a in R4]
        checkform(X,0,l,Ms,[v[0] for v in V]); ls.append(l)
    return i,j,ls
def solve(vs,ws,ex):
    for sg in itertools.product((1,-1),repeat=len(vs)):
        A=[[Fr(x) for x in v[:LL]]+[Fr(s*w[c]-(ex*v[LL] if c==LL else 0)) for c in R4] for s,v,w in zip(sg,vs,ws)]
        r=0
        for c in range(LL):
            p=next((t for t in range(r,len(A)) if A[t][c]),None)
            if p is None: break
            A[r],A[p]=A[p],A[r]; z=A[r][c]; A[r]=[x/z for x in A[r]]
            for t in range(len(A)):
                if t!=r and A[t][c]: y=A[t][c]; A[t]=[a-y*b for a,b in zip(A[t],A[r])]
            r+=1
        if r<LL or any(any(x for x in A[t][LL:]) for t in range(r,len(A))): continue
        yield [A[t][LL:] for t in range(LL)]+[[Fr(0)]*LL+[Fr(ex)]]
def extmap(k,k2):
    """the variables of a sector with all scalar products in those of k2"""
    L1,L2=SEC[k]['lines'],SEC[k2]['lines']; n=len(L1); V2=[var(k2,b) for b in range(nv(k2))]
    for pi in itertools.permutations(range(n)):
        if any(L1[h][0]!=L2[pi[h]][0] for h in range(n)): continue
        src=[pi.index(b) for b in range(n)]
        for ex in (1,-1):
            for M in solve([L2[b][1] for b in range(n)],[L1[src[b]][1] for b in range(n)],ex):
                if any(x.denominator!=1 for r in M for x in r): continue
                im=[mat((0,0,[sum(v[2][a]*M[a][j] for a in R4) for j in R4],[sum(v[3][a]*M[a][j] for a in R4) for j in R4])) for v in V2]
                eq=[(a,b) for a in R4 for b in R4 if a<=b]; mp=[]
                for h in range(nv(k)):
                    if h<n: mp.append([1,[[pi[h],[[0,0,1]]]]]); continue
                    T=mat(var(k,h)); cols=[[X[a][b] for a,b in eq] for X in im]+[[2*(a==b==LL) for a,b in eq]]; m=len(cols)
                    A=[[Fr(cols[c][r]) for c in range(m)]+[Fr(T[a][b])] for r,(a,b) in enumerate(eq)]; piv=[]; r=0
                    for c in range(m):
                        p=next((t for t in range(r,len(A)) if A[t][c]),None)
                        if p is None: continue
                        A[r],A[p]=A[p],A[r]; z=A[r][c]; A[r]=[x/z for x in A[r]]
                        for t in range(len(A)):
                            if t!=r and A[t][c]: y=A[t][c]; A[t]=[x-y*w for x,w in zip(A[t],A[r])]
                        piv.append(c); r+=1
                    assert not any(x[-1] for x in A[r:]); co=[Fr(0)]*m
                    for t,c in enumerate(piv): co[c]=A[t][-1]
                    mp.append(('l',lin([(c,co[c]) for c in range(m-1)],co[-1],-sum(co[c]*V2[c][0] for c in range(m-1)))))
                assert all(c.denominator==1 for x in mp if x[0]=='l' for _,c in x[1][0])
                return [k2,[x if x[0]!='l' else ('l',([(b,int(c)) for b,c in x[1][0]],int(x[1][1]),int(x[1][2]),0)) for x in mp]]
    raise Exception('no map')
def route(k,I,t):
    n,v=RT[k,I,t]; v=extmap(k,v[0]) if v[1]=='ext' else v; k2,mp=v; n2=nl(k2); V2=[var(k2,b) for b in range(nv(k2))]
    es=[]; src=[None]*n2
    for h in range(nv(k)):
        den,l=mp[h]
        if den=='l': es.append((den,l)); continue
        if h in I:
            assert den==1 and len(l)==1 and l[0][1]==[[0,0,1]]; b=l[0][0]; assert b<n2 and src[b] is None; src[b]=h; es.append(('k',b))
        else: es.append(('l',conv(k,h,k2,den,l)))
    assert None not in src
    for ex in (1,-1):
        for M in solve([SEC[k2]['lines'][b][1] for b in range(n2)],[SEC[k]['lines'][src[b]][1] for b in range(n2)],ex):
            if any(x.denominator!=1 for r in M for x in r): continue
            M=[[int(x) for x in r] for r in M]; pl=lambda u:[sum(u[a]*M[a][j] for a in R4) for j in R4]
            pul=[(pl(v[2]),pl(v[3])) for v in V2]; Ms=[mat((0,0,u,w)) for u,w in pul]
            try:
                for h in range(nv(k)):
                    w=var(k,h); l=lin([(es[h][1],1)]) if es[h][0]=='k' else es[h][1]
                    checkform(mat(w),w[0],l,Ms,[v[0] for v in V2])
            except AssertionError: continue
            L=[r[:LL] for r in M[:LL]]; D=det(L); assert D in (1,-1)
            inv=[[(-1)**(a+b)*D*det([[L[x][y] for y in range(LL) if y!=a] for x in range(LL) if x!=b]) for b in range(LL)] for a in range(LL)]
            assert all(sum(L[a][x]*inv[x][b] for x in range(LL))==(a==b) for a in range(LL) for b in range(LL))
            return k,k2,es,src,M,inv,pul
    raise Exception(('no matrix',k,I,t))
def routeS(r):
    k,k2,es,src,M,inv,pul=r
    e=li(f'.kept {x[1]}' if x[0]=='k' else f'.lin {linS(x[1])}' for x in es)
    return f'⟨{k}, {k2}, {e}, {li(src)}, {li(map(li,M))}, {li(map(li,inv))}, {li(f"({li(u)}, {li(v)})" for u,v in pul)}⟩'
def span(us):
    """D and C with C us = D 1 on the loop momenta"""
    for c in itertools.combinations(range(len(us)),LL):
        A=[us[i][:LL] for i in c]; D=det(A)
        if D: break
    else: raise Exception('no span')
    adj=[[(-1)**(a+b)*det([[A[x][y] for y in range(LL) if y!=a] for x in range(LL) if x!=b]) for b in range(LL)] for a in range(LL)]
    return D,[[adj[a][c.index(i)] if i in c else 0 for i in range(len(us))] for a in range(LL)]
def zer(k,I,t):
    assert RT[k,I,t][1] is None; ln=SEC[k]['lines']; dot=lambda v,w:sum(a*b for a,b in zip(v,w))
    def rank(vs): return 0 if not any(any(v[:LL]) for v in vs) else 2 if any(det([a[:LL],b[:LL]]) for a in vs for b in vs) else 1
    for kind in ('absent','massless'):
        for w in ([1,0],[0,1],[1,1],[1,-1]):
            c=[i for i in range(nl(k)) if dot(ln[i][1],w)]; R=[i for i in c if i in I]
            if kind=='absent' and not R: i=c[0]
            elif kind=='massless' and len(R)==1 and ln[R[0]][0]==0: i=R[0]
            else: continue
            g=sorted(set(I)|{i})
            for j in range(nl(k)):
                if rank([ln[a][1] for a in g])<2 and j not in g and not dot(ln[j][1],w): g.append(j)
            if rank([ln[a][1] for a in g])<2: continue
            J=[j for j in sorted(g) if j!=i]; rest=[h for h in range(nv(k)) if h!=i and h not in J]
            if i not in I and ln[i][0]: rest=sorted(rest+[i])
            assert all(dot(ln[j][1],w)==0 for j in J) and not set(rest)&set(I)
            D,C=span([ln[j][1] for j in [i]+J]); return k,i,J,rest,w,D,C
    raise Exception(('zero',k,I))
def zerS(z): k,i,J,rest,w,D,C=z; return f'⟨{k}, {i}, {li(J)}, {li(rest)}, {li(w)}, {D}, {li(map(li,C))}⟩'
def key(k,e): return sum((x+6)<<(4*j) for j,x in enumerate(tuple(e)+(0,)*(9-len(e))))+(k<<36)
def lost(k,e): return any(e[i]<=0 for i in range(nl(k)))
def chk(e): assert all(-6<=x<=8 for x in e),e
def mv(k,t):
    if (k,t) not in _mv: _mv[k,t]=move(k,t)
    return _mv[k,t]
def rt(k,I,t):
    if (k,I,t) not in _rt: _rt[k,I,t]=route(k,I,t)
    return _rt[k,I,t]
def poly_lin(l,k,e):
    """terms of a form applied to a label: (label, coefficient as {(a,b):c}); s = t here"""
    o=[]
    for b,c in l[0]: f=list(e); f[b]-=1; o.append((tuple(f),{(0,0):c}))
    if l[1] or l[2]: o.append((tuple(e),{(0,0):l[2],(0,1):l[1]}))
    return o
def pm(p,q):
    o={}
    for (a,b),c in p.items():
        for (x,y),z in q.items(): o[a+x,b+y]=o.get((a+x,b+y),0)+c*z
    return {k:v for k,v in o.items() if v}
class Tree:
    """the state of the check: polynomials and the bounds which the kernel keeps"""
    def __init__(s): s.v={}; s.n={}; s.all=set(); s.maxn=0; s.ops=0
    def add(s,l,p,n):
        chk(l[1]); s.ops+=1; s.all.add(l); d=s.v.setdefault(l,{})
        for m,c in p.items():
            d[m]=d.get(m,0)+c
            if not d[m]: del d[m]
        s.n[l]=s.n.get(l,0)+n; s.maxn=max(s.maxn,s.n[l])
def expand(T,ls,p,n,k,e):
    if not ls: T.add((k,e),p,n); return
    l=ls[0]
    for f,c in poly_lin(l,k,e):
        z=sum(abs(x) for x in c.values()); expand(T,ls[1:],pm(p,c),n*z,k,f)
def image(r,e):
    f=[0]*nv(r[1]); ls=[]
    for h,x in enumerate(r[2]):
        if x[0]=='k': f[x[1]]=e[h]
        else: assert e[h]<=0; ls+=[x[1]]*(-e[h])
    return tuple(f),ls
def mulp(p):
    """packed multiplier: H,a,b,g and the bound n"""
    a=max(m[0] for m in p)+1; b=max(m[1] for m in p)+1; mx=max(abs(c) for c in p.values()); H=1
    while not mx<2**(H-1): H+=1
    h=2**(H-1); g=0; sh=0
    for j in reversed(range(b)):
        for i in reversed(range(a)): g|=(p.get((i,j),0)+h)<<sh; sh+=H
    return (H,a,b,g),a*b*h
num=lambda k,e: -sum(e[nl(k):])
def pt(p): return {(a,b):c for a,b,c in p}
def cert(C,REL,words=None):
    """steps of one certificate; words: list of (sector, exponents, polynomial) whose sum is target/h"""
    q=pt(C['q']); h=pt(C['h'])
    if C['name']==['words','H1']: assert h=={(1,0):16}; h={(0,0):8}
    hq=pm(q,h)
    for lg in range(0,9):
        S=2**lg; ent=[]; ok=True
        if words is None:
            for k,e,p in C['target']: k=NEW[k]; assert not any(e[nv(k):]); e=tuple(e[:nv(k)]); x=pm(q,pt(p)); ent.append((k,e,{m:Fr(S*c,2**num(k,e)) for m,c in x.items()},None))
            Q=None
        else:
            Q={m:Fr(S*c,8) for m,c in hq.items()}; ok=all(c.denominator==1 for c in Q.values()); aq=sum(abs(c) for c in Q.values())
            for k,e,p in words: n=num(k,e); assert n<=3; ent.append((k,e,{m:2**(3-n)*c for m,c in pm(Q,p).items()},2**(3-n)*aq*sum(map(abs,p.values()))))
        ma=[]
        for k,e,p in C['mast']: k=NEW[k]; assert not any(e[nl(k):]); ma.append((k,tuple(e[:nv(k)]),{(a,b):-S*c for a,b,c in p},None))
        ent+=ma
        if not ok or any(Fr(c).denominator!=1 for _,_,p,_ in ent for c in p.values()): continue
        for sg in (1,-1):
            r=run(ent,[(REL[n],pt(m)) for n,m in C['mult'] if m],sg*S)
            if r=='scale': break
            if r: return dict(sg=sg,S=S,Q=Q and {m:int(c) for m,c in Q.items()},ent=[(k,e,{m:int(c) for m,c in p.items()}) for k,e,p,_ in ent],mast=[(k,e,p) for k,e,p,_ in ma],steps=r[0],T=r[1])
    raise Exception('not zero')
def run(ent,mult,sg):
    T=Tree()
    for k,e,p,n in ent: T.add((k,e),{m:int(c) for m,c in p.items()},int(sum(map(abs,p.values())) if n is None else n))
    mg={};sy={}
    for (tag,h),m in mult:
        tp,k,e,t=tag; k=NEW[k]; assert not any(e[nv(k):]); e=tuple(e[:nv(k)]); f=2**num(k,e)
        if tp=='ibp': y={x:sg*h*c for x,c in m.items()}; mg.setdefault((k,tuple(t)),[]).append((e,y,f))
        else: y={x:-sg*h*c for x,c in m.items()}; sy.setdefault((k,tuple(range(nl(k))),t),[]).append((e,y,f))
        if any(c%f for c in y.values()): return 'scale'
    steps=[]
    for (k,t),v in sorted(mg.items()):
        i,j,ls=mv(k,t); o=[]
        for e,y,f in v:
            y={x:c//f for x,c in y.items()}; P,n=mulp(y); o.append((key(k,e),P))
            for h in range(nv(k)):
                if e[h]:
                    g=list(e); g[h]+=1; chk(g); expand(T,[ls[h]],pm(y,{(0,0):e[h]}),n*abs(e[h]),k,tuple(g))
            if i==j: T.add((k,e),pm(y,{(1,0):-1}),n)
        steps.append(('mov',(k,t),o))
    for (k,I,t),v in sorted(sy.items()):
        r=rt(k,I,t); o=[]
        for e,y,f in v:
            y={x:c//f for x,c in y.items()}; P,n=mulp(y); g,ls=image(r,e); o.append((key(k,e),key(r[1],g),P))
            T.add((k,e),pm(y,{(0,0):-1}),n); expand(T,ls,y,n,r[1],g)
        steps.append(('sym',(k,I,t),o))
    for k in sorted(SEC,key=lambda k:(k not in EXT,-nl(k),-k)):
        gr={}
        for l in [l for l in T.all if l[0]==k and (k in EXT or lost(*l))]: gr.setdefault(tuple(i for i in range(nl(k)) if l[1][i]>0),[]).append(l[1])
        for I,L in sorted(gr.items()):
            if RT[k,I,0][1] is None:
                for e in L: T.v[k,e]={}; T.n[k,e]=0
                steps.append(('zer',(k,I,0),[key(k,e) for e in sorted(L)]))
            else:
                r=rt(k,I,0); o=[]
                for e in sorted(L):
                    p,n=T.v[k,e],T.n[k,e]; T.v[k,e]={}; T.n[k,e]=0; g,ls=image(r,e); o.append((key(k,e),key(r[1],g))); expand(T,ls,p,n,r[1],g)
                steps.append(('sub',(k,I,0),o))
    return None if any(T.v.values()) else (steps,T)
WORDS={'A':['00113','00131','00311','03011'],'B':['01013','01031','01301','03101'],'C':['01103','01130','01310','03110']}
ALLW=sorted(sum(WORDS.values(),[]))
def lean(w):
    """the data of a word from the Lean file"""
    import re
    f=next(g for g in WORDS if w in WORDS[g]); t=open(OUT+f'../WordOneData{f}.lean').read(); t=t[t.index(f'def data{w} : WordData where'):]; o={}
    for nm,a,b in (('loop','loop','rest'),('rest','rest','den'),('den','den','line'),('join','join','H'),('H','H','H₀'),('H0','H₀','H₁'),('H1','H₁','det')):
        o[nm]=eval(t[t.index(f'\n  {a} := ')+len(a)+7:t.index(f'\n  {b} := ')].replace('⟨','(').replace('⟩',')').strip())
    return o
def poly(c):
    o={}
    for x,m in c: k=(m.count(10),m.count(9)); assert len(m)==sum(k); o[k]=o.get(k,0)+x
    return o
def norms(c): return c
def wordlists():
    """for s, H0, H1 the labels (sector, exponents, polynomial) in the order of the Lean lists"""
    s=[];r=[[],[]]
    for w in ALLW:
        W=lean(w); L,ln,dt=W['loop']; assert [list(x) for x in dt]==DOTS; base=next(k for k in (1,2,3) if [[m,v] for m,v in ln]==B0[k]['lines'])
        for nu,c in W['H']:
            assert len({tuple(m) for _,m in c})==len(c); sup={i for i,x in enumerate(nu) if x}
            if base!=2: e=(8 if base==1 else 9),tuple(W['den'])+tuple(-x for x in nu)
            else: k=next(k for k in SUBS if sup<=set(SUBS[k])); e=k,tuple(W['den'])+tuple(-nu[i] for i in SUBS[k])
            s.append((*e,poly(c)))
        assert [[m,v] for m,v in W['rest'][1]]==B0[0]['lines'] and [list(x) for x in W['rest'][2]]==DOTS[:3]
        for o,H in zip(r,(W['H0'],W['H1'])):
            for ri,nu,c in H:
                assert len({tuple(m) for _,m in c})==len(c); den=[0]*3; f=1
                for i,j in enumerate(W['join']):
                    den[j]+=W['den'][i]+ri[i]
                    f*=math.factorial(W['den'][i]-1+ri[i])//math.factorial(W['den'][i]-1)
                o.append((2,tuple(den)+tuple(-x for x in nu),{m:f*x for m,x in poly(c).items()}))
    return s,r[0],r[1]
def tree(ks):
    if len(ks)==1: return f'.lf {ks[0]} 0 0'
    m=len(ks)//2; return f'.nd {ks[m-1]} ({tree(ks[:m])}) ({tree(ks[m:])})'
def treeDefs(name,ks):
    """the tree as definitions of at most 200 labels each; deep terms exceed the recursion depth of the elaborator"""
    out=[]
    def go(ks):
        if len(ks)<=200: out.append(wrap(f'def {name}_{len(out)} : T := '+tree(ks))); return f'{name}_{len(out)-1}'
        m=len(ks)//2; a=go(ks[:m]); b=go(ks[m:]); return f'.nd {ks[m-1]} ({a}) ({b})'
    if len(ks)<=1000: return [wrap(f'def {name} : T := '+tree(ks))]
    t=go(ks); return out+[wrap(f'def {name} : T := '+t)]
def polS(p): return li(f'({a}, {b}, {c})' for (a,b),c in sorted(p.items()))
NSP={'s':'RelTwoWords','rest':'RelTwoRest'}
def sectors():
    import re
    two=open(OUT+'SectorsTwo.lean').read(); blk={}
    for k in range(8):
        t=two[two.index(f'theorem fams{k} :'):]; t=t[t.index('  Prob.fams_of_ok'):t.index('\n\n')]
        blk[k]=re.sub(r'\b(tab|rows|cone)(\d)',r'RelTwo.\1\2',t)
    s=HEAD%('public import QED.FourLoop.SetOneD.Num.Rel.SectorsTwo\n',"""# The sectors of the words with one photon

`RelTwoWords`: the eight sectors with two loop momenta (0 to 7), and the lines of the words with the
scalar products that occur in the words (8 to 12). `RelTwoRest`: the same at rest, that is the lines
at rest (0), two tadpoles (1), and the lines at rest with the scalar products of the words (2). The
numerators are the doubled scalar products `2 p i · p j`. `prob_good`: all labels have values.""",'open QED.DimReg QED.DimReg.GaussCert\n','X')
    s=s[:s.index('namespace ')]
    for p in ('s','rest'):
        use(p); S,_,_=PROB[p]; n=len(S); V=[f'⟨{nl(k)}, {nv(k)-nl(k)}, {li(f"⟨{a}, {b}, {li(u)}, {li(v)}⟩" for a,b,u,v in (var(k,h) for h in range(nv(k))))}⟩' for k in sorted(S)]
        s+=f'namespace QED.FourLoop.QuenchedLoop.Num.{NSP[p]}\n\n'
        s+=('/-- **The sectors.** The second variable is the square of the external momentum. -/' if p=='s' else '/-- **The sectors at rest.** -/')+'\n'+wrap(f'def prob : Prob := ⟨2, 0, {int(p=="s")}, ['+', '.join(V)+']⟩')
        s+='\n\n/-- The sectors as lines and scalar products. -/\n'+wrap('def sectors : List Sector := ['+', '.join(f'⟨2, {li(f"({m}, {li(v)})" for m,v in S[k]["lines"])}, {li(f"({a}, {b})" for a,b in S[k]["aux"])}⟩' for k in sorted(S))+']')
        s+='\n\ntheorem prob_sq {t : ℝ} : prob.sq t = %s := by simp [Prob.sq, prob]\n\n'%('t' if p=='s' else '0')
        for k in sorted(S): b=blk[S[k]['data']]; s+=f'theorem fams{k} : prob.Fams {k} :=\n'+(b if p=='s' else b.replace('ht.le','le_rfl').replace('fun _ ht','fun _ _'))+'\n\n'
        s+=f"""theorem same_sectors : Rel.Same prob sectors := by
  constructor <;> decide +kernel

theorem prob_fams : ∀ k < prob.secs.length, prob.Fams k := by
  intro k hk
  have hk' : k < {n} := hk
  interval_cases k
"""+''.join(f'  · exact fams{k}\n' for k in range(n))+f"""
theorem prob_le (k : ℕ) : (prob.sec k).N + (prob.sec k).M ≤ 9 := by
  by_cases hk : k < {n}
  · have h : ∀ k < {n}, (prob.sec k).N + (prob.sec k).M ≤ 9 := by decide +kernel
    exact h k hk
  · have h : prob.secs.length = {n} := rfl
    rw [Prob.sec, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp

/-- **All labels of the sectors have values.** -/
theorem prob_good {{d s : ℝ}} (hd : d ∈ Dims) (hs : 0 < s) : prob.Good d s where
  pos := by have := hd.1; linarith
  irr := Rel.irr_of_mem hd
  nonneg := hs.le
  le := prob_le
  fine := fun k hk => (prob_fams k hk).fine (Rel.irr_of_mem hd) hs

/-- **A certificate for the sectors is a relation of the statement.** -/
theorem relation_of_check {{W D : ℕ}} {{T : T}} {{E : List (ℕ × List (ℕ × ℕ × ℤ))}}
    {{l : List (Stp prob)}} (hE : ∀ p ∈ E, Rel.Proper sectors p.1) (hc : check W D T E l = true) :
    Expands (fun _ _ => 0) (Rel.combOf sectors {'false' if p=='s' else 'true'} E) :=
  Rel.expands_of_check same_sectors (fun _ _ => by simp [prob_sq])
    (fun _ hd _ hs => prob_good hd hs) hE hc

end QED.FourLoop.QuenchedLoop.Num.{NSP[p]}

"""
    open(OUT+'SectorsTwoWords.lean','w').write(s.rstrip()+'\n')
REL={n:(t,h) for n,t,h in TWO['relations']}; CE={tuple(c['name']):c for c in TWO['certs']}
if __name__=='__main__' and sys.argv[1]=='sectors': sectors()
def certs():
    """moves, routes, vanishing labels and certificates of both problems"""
    Ws,W0,W1=wordlists()
    JOB={'s':[(('words','s'),Ws,'labelsS','the words at the momentum `s`'),(('bubble',1,2),None,None,''),(('bubble',2,2),None,None,'')],
         'rest':[(('words','H0'),W0,'labelsZero','the words at rest'),(('words','H1'),W1,'labelsOne','the derivatives of the words at rest'),(('tadpole',3),None,None,'')]}
    ZN={(k,tuple(I),t):n for n,(k,I,t,v) in enumerate(TWO['routes'])}
    old={'s':{k:k for k in range(8)},'rest':{0:0,1:4}}
    mo=[];ce=[]
    for pr in ('s','rest'):
        use(pr); CS=[]; used={}
        def rn(a): return f'w{a[0]}' if a[0] in EXT else 'r%d'%ZN[old[pr][a[0]],a[1],a[2]]
        def zn(a): return 'z%d'%ZN[old[pr][a[0]],a[1],a[2]]
        def mn(a): return f'm{a[0]}_{a[1][0]}{a[1][1]}'
        for c in JOB[pr]:
            r=cert(CE[c[0]],REL,c[1]); CS.append((c,r))
            for t,a,_ in r['steps']: used.setdefault('mov' if t=='mov' else 'zer' if t=='zer' else 'rt',set()).add(a)
        x=[f'namespace QED.FourLoop.QuenchedLoop.Num.{NSP[pr]}']
        for a in sorted(used['mov']): i,j,ls=mv(*a); x.append(wrap(f'def {mn(a)} : prob.Mov := ⟨⟨{a[0]}, {i}, {j}, {li(map(linS,ls))}⟩, by~decide~+kernel⟩'))
        rr=sorted(used['rt']); assert len({rn(a) for a in rr})==len(rr)
        for a in rr: x.append(wrap(f'def {rn(a)} : prob.Route := ⟨{routeS(rt(*a))}, by~decide~+kernel⟩'))
        for a in sorted(used['zer']): x.append(wrap(f'def {zn(a)} : prob.Zer := ⟨{zerS(zer(*a))}, by~decide~+kernel⟩'))
        mo.append('\n\n'.join(x)+f'\n\nend QED.FourLoop.QuenchedLoop.Num.{NSP[pr]}')
        x=[f'namespace QED.FourLoop.QuenchedLoop.Num.{NSP[pr]}']
        for n,((nm,wl,ll,doc),r) in enumerate(CS):
            T=r['T']; st=r['steps']
            D=max([m[0] for p in T.v.values() for m in p]+[P_[1]+2 for s_ in st if s_[0] in ('mov','sym') for *_,P_ in s_[2]]+[m[0]+1 for _,_,p in r['ent'] for m in p]); W=T.maxn.bit_length()+1; o=[]
            for t,a,q in st:
                if t=='mov': o.append(f'.mov {mn(a)} '+li(f'({k}, ⟨{p[0]}, {p[1]}, {p[2]}, {p[3]}⟩)' for k,p in q))
                elif t=='sym': o.append(f'.sym {rn(a)} '+li(f'({k}, {l}, ⟨{p[0]}, {p[1]}, {p[2]}, {p[3]}⟩)' for k,l,p in q))
                elif t=='sub': o.append(f'.sub {rn(a)} '+li(f'({k}, {l})' for k,l in q))
                else: o.append(f'.zer {zn(a)} '+li(q))
            ent=lambda E: li(f'({key(k,e)}, {polS(p)})' for k,e,p in E)
            if wl is None: x.append(f'/-- The label {nm[0]} {" ".join(map(str,nm[1:]))} and its reduction. -/\n'+wrap(f'def E{n} : List (ℕ × List (ℕ × ℕ × ℤ)) := '+ent(r['ent']))); E=f'E{n}'
            else:
                x.append(f'/-- The packed labels of {doc}. -/\n'+wrap(f'def keys{n} : List ℕ := '+li(key(k,e) for k,e,_ in wl)))
                x.append(f'/-- The denominator, divided by `8`. -/\n'+wrap(f'def Q{n} : List (ℕ × ℕ × ℤ) := '+polS(r['Q'])))
                x.append(f'/-- Minus the reduction of {doc}. -/\n'+wrap(f'def E{n} : List (ℕ × List (ℕ × ℕ × ℤ)) := '+ent(r['mast']))); E=f'(packed sectors Q{n} {ll} keys{n} ++ E{n})'
                x.append(f'theorem pack{n} : packAll sectors {ll} keys{n} = true := by decide +kernel')
            x+=treeDefs(f'T{n}',sorted(key(*l) for l in T.all))
            x.append(wrap(f'def S{n} : List (Stp prob) := '+li(o)))
            x.append(wrap(f'theorem C{n} : check {W} {D} T{n} {E} S{n} = true := by~decide~+kernel'))
            print(pr,n,nm,'W',W,'D',D,'labels',len(T.all))
        ce.append('\n\n'.join(x)+f'\n\nend QED.FourLoop.QuenchedLoop.Num.{NSP[pr]}')
    def out(f,imp,doc,opn,body): h=HEAD%(imp,doc,opn,'X'); open(OUT+f,'w').write(h[:h.index('namespace ')]+'\n\n'.join(body)+'\n')
    out('TwoMoves.lean','public import QED.FourLoop.SetOneD.Num.Rel.SectorsTwoWords\n',"""# Relations of the sectors with two loop momenta

The changes of the momenta which give the relations by integration by parts (`m`), the changes of
routing (`r`, `w`) and the vanishing labels (`z`), each with its finite check.""",'open QED.DimReg.GaussCert\n',mo)
    out('TwoCerts.lean','public import QED.FourLoop.SetOneD.Num.Rel.TwoMoves\npublic import QED.FourLoop.SetOneD.Num.TwoWords\n',"""# Certificates for two loop momenta

The reductions of the sum of the twelve words with one photon and one mass insertion, at the
momentum `s` and at rest, and of two bubbles and a tadpole with higher powers.""",'open QED.DimReg.GaussCert QED.FourLoop.QuenchedLoop.Num.TwoLoop\n',ce)
if __name__=='__main__' and sys.argv[1]=='certs': certs()
if __name__=='__main__' and sys.argv[1]=='words':
    Ws,W0,W1=wordlists(); print('labels',len(Ws),len(W0),len(W1))
    for nm,wl in ((('words','s'),Ws),(('bubble',1,2),None),(('bubble',2,2),None),(('words','H0'),W0),(('words','H1'),W1),(('tadpole',3),None)):
        C=CE[nm]; use(C['at']); r=cert(C,REL,wl); T=r['T']; print(nm,'sign',r['sg'],'S',r['S'],'Q',r['Q'],'labels',len(T.all),'steps',{t:sum(len(x[2]) for x in r['steps'] if x[0]==t) for t in ('mov','sym','sub','zer')},'adds',T.ops,'bits',T.maxn.bit_length(),flush=True)
