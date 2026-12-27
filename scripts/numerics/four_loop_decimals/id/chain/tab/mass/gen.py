"""Writes ElectronMassTable* and ElectronMassLink*."""
import json,sys,textwrap,itertools
L='@W@/id/link/'; OUT='@W@/repo/QED/FourLoop/SetOneD/'
W=['00113','00131','00311','01013','01031','01103','01130','01301','01310','03011','03101','03110']
def add(p,q,s=1):
    r=dict(p)
    for m,c in q.items():
        r[m]=r.get(m,0)+s*c
        if r[m]==0: del r[m]
    return r
def mul(p,q):
    r={}
    for m,c in p.items():
        for n,d in q.items():
            k=tuple(x+y for x,y in zip(m,n)); r[k]=r.get(k,0)+c*d
            if r[k]==0: del r[k]
    return r
def sc(p,s): return {m:c*s for m,c in p.items()} if s else {}
f=lambda x:'['+', '.join(f(y) for y in x)+']' if isinstance(x,list) else '('+', '.join(f(y) for y in x)+')' if isinstance(x,tuple) else str(x)
wr=lambda s:'\n'.join(textwrap.wrap(s,98,initial_indent='  ',subsequent_indent='  ',break_long_words=False,break_on_hyphens=False))
HEAD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

'''
def gen(w):
    S=json.load(open(L+f'q_{w}.json')); P=[[(tuple(m),c) for m,c in p] for p in S['P']]
    def u(us):
        q={(0,)*7:1}
        for a in us: q=mul(q,dict(P[a]))
        q=sorted(q.items())
        for i,p in enumerate(P):
            if sorted(p)==q: return i
        P.append(q); return len(P)-1
    terms=[(u(X['us']),X['ex'],[[[X['sign']*c for c in cf],m] for cf,m in X['num']]) for X in S['terms']]
    atoms=[([(tuple(m),c) for m,c in (N.items() if isinstance(N,dict) else N)],b) for N,b in S['atoms']]
    a=w[1:]; op=[1 if a[:i].count('1')==1 else 0 for i in range(5)]; ext=[0 if '0' in a[:i] else 1 for i in range(5)]
    var=lambda k:{tuple(int(j==k) for j in range(7)):1}
    A=[[{},{}],[{},{}]]; h=[{},{}]; tot={}
    rows=[(1,op[i]) for i in range(5)]
    for i in range(5):
        for x in (0,1):
            h[x]=add(h[x],sc(var(i+1),ext[i]*rows[i][x]))
            for y in (0,1): A[x][y]=add(A[x][y],sc(var(i+1),rows[i][x]*rows[i][y]))
        tot=add(tot,sc(var(i+1),ext[i]))
    A[1][1]=add(A[1][1],var(0)); D=add(mul(A[0][0],A[1][1]),mul(A[0][1],A[1][0]),-1)
    Ad=[[A[1][1],sc(A[0][1],-1)],[sc(A[1][0],-1),A[0][0]]]
    sol=[add(mul(Ad[x][0],h[0]),mul(Ad[x][1],h[1])) for x in (0,1)]
    rad=add(mul(tot,D),add(mul(h[0],sol[0]),mul(h[1],sol[1])),-1)
    u0=terms[0][0]; assert dict(P[u0])==D
    def find(p):
        if not p: return (0,0)
        for i,(N,b) in enumerate(atoms):
            if b==u0:
                for s in (1,-1):
                    if dict(N)==sc(p,s): return (s,i)
        return None
    def cov(i,j):
        r={}
        for x in (0,1):
            for y in (0,1): r=add(r,sc(Ad[x][y],rows[i][x]*rows[j][y]))
        return r
    def mean(i):
        r=sc(D,ext[i])
        for x in (0,1): r=add(r,sol[x],-rows[i][x])
        return r
    C=[[find(cov(i,j)) if i!=j else (0,0) for j in range(5)] for i in range(5)]; M=[find(mean(i)) for i in range(5)]
    Y=next(i for i,(N,b) in enumerate(atoms) if dict(N)==var(6)); R=find(rad); assert R[0]==1
    return P,atoms,S['nu'],terms,C,M,Y,R[1]
def table(w,g):
    P,atoms,nu,terms,*_=g; o=[HEAD+f'''public import QED.ThreeLoopE.SetEThmRDefs

/-!
# The table of the word `{w}`

`data` is 8 times the second derivative in the squared external momentum `s = y ^ 2` of the density
of the word `{w}` with one photon and one mass insertion (term 0) and of the subtraction terms of
its inner loops (the other terms). The variables are the photon parameter, the five electron
parameters and `y`. In the name of the word, `0` is an external vertex, `1` is the photon and `3`
is the mass insertion; the first external vertex is not in the list of letters. The table is data:
that term 0 is the word is proved in `ElectronMassLink{w}`.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR

namespace QED.FourLoop.QuenchedLoop.Electron.M{w}
''']
    def split(nm,ty,items,k):
        parts=[items[i:i+k] for i in range(0,len(items),k)]
        for i,q in enumerate(parts): o.append(f'def {nm}_{i} : List ({ty}) :=\n'+wr('['+', '.join(q)+']')+'\n')
        o.append(f'def {nm} : List ({ty}) := '+' ++ '.join(f'{nm}_{i}' for i in range(len(parts)))+'\n')
    pol=lambda p:[(list(m),c) for m,c in p]
    split('polys','Poly',[f(pol(p)) for p in P],6)
    split('ats','Poly × ℕ',[f((pol(N),b)) for N,b in atoms],12)
    for i,(a,ex,num) in enumerate(terms): split(f'num{i}','List ℤ × List (ℕ × ℕ)',[f((list(c),[tuple(z) for z in m])) for c,m in num],20)
    s='def data : Data := ⟨polys, ats, '+f(nu)+', ['+', '.join(f'⟨{a}, {f([tuple(e) for e in ex])}, num{i}⟩' for i,(a,ex,num) in enumerate(terms))+']⟩'
    o.append(f'/-- **The table of the word `{w}`.** -/\n'+'\n'.join(textwrap.wrap(s,100,subsequent_indent='  ',break_long_words=False,break_on_hyphens=False))+'\n')
    o.append(f'end QED.FourLoop.QuenchedLoop.Electron.M{w}\nend\n')
    return '\n'.join(o)
def link(w,g):
    *_,C,M,Y,R=g; nm={'0':'.leg','1':'.light 0','3':'.mass'}
    return HEAD+f'''public import QED.FourLoop.SetOneD.ElectronMassLink
public import QED.FourLoop.SetOneD.ElectronMassTable{w}

/-!
# Term 0 of the table `{w}` is the word
-/

@[expose] public section

open QED.WickModel QED.OrderNine

namespace QED.FourLoop.QuenchedLoop.Electron.M{w}

/-- The word, without its first external vertex. -/
def word : List (Letter 1) := [{', '.join(nm[c] for c in w[1:])}]

/-- The atoms of the covariances, the means, `y` and the rate of the word. -/
def link : LinkData where
  cov := [{(','+chr(10)+'    ').join(f(r) for r in C)}]
  mean := {f(M)}
  y := {Y}
  rate := {R}

/-- **Term 0 of the table is the word.** -/
theorem linkOne : Copies.LinkOne data word :=
  linkOne_of_linkMass (linkMass_of_check (D := link) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

end QED.FourLoop.QuenchedLoop.Electron.M{w}
end
'''
for w in (sys.argv[1:] or W):
    g=gen(w); print(w,g[4],g[5],g[6],g[7],[len(t[2]) for t in g[3]])
    if any(x is None for r in g[4] for x in r) or None in g[5]: print('  MISSING')
    open(OUT+f'ElectronMassTable{w}.lean','w').write(table(w,g)); open(OUT+f'ElectronMassLink{w}.lean','w').write(link(w,g))
