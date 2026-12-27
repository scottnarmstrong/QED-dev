"""Link.lean of a pair: moves of the loop momenta, symmetries, vanishing sectors of the sector 3 phi + q of `prob`.

usage: link_emit.py DATA FAMILY PHOTON OUTDIR NAMESPACE
Reads a decimal file with templates, rows and zeros; writes OUTDIR/Link.lean, and the shorter list of
vanishing sectors to DATA.zeros. All conditions are checked here exactly, as in Lean.
"""
import sys, re, itertools, functools
import paths
from changes import det, inv, changes
from fractions import Fraction as Fr
data,f,q,out,ns=sys.argv[1:6]; q=int(q)
N=dict(a=8,b=7,c=8,d=8,g=7,h=6,i=7,j=6)[f]; k=3*'abcdghij'.index(f)+q
mom,ms,_,_=paths.families()[f]
MOM=[tuple(m) if m[3]==0 else tuple(-x for x in m[:3])+(m[3],) for m in mom]     # signs of Sectors.lean
a_=[m[3]**2 for m in MOM]; b_=[int(i==q) for i in range(9)]
assert all(a_[i]==ms[i] for i in range(9))
txt=open(data).read()
rels=eval('['+re.search(r'def rels : List Term := \[(.*?)\]\n\n',txt,re.S).group(1).replace('⟨','(').replace('⟩',')')+']')
zeros=eval('['+re.search(r'def zeros : List Nat := \[(.*?)\]',txt,re.S).group(1)+']')
rows=[int(x) for d in re.findall(r'^def k_\d+ : Tree := (.*)$',txt,re.M) for t in re.findall(r'\((?:t8|leaf|\.leaf) ([\d ]+)\)',d) for x in t.split()]
dg=lambda w,j: w>>(4*j)&15
low=16**9
print('templates',len(rels),'rows',len(rows),'zeros',len(zeros))
# ---- moves: l_i -> l_i + eps l_j
pairs=[(x,y) for x in range(4) for y in range(x,4)]
def quad(m): return [m[x]*m[y]*(1 if x==y else 2) for x,y in pairs]
def solve(M,v):
    n=len(M); A=[[Fr(x) for x in r]+[Fr(y)] for r,y in zip(M,v)]
    for c in range(n):
        p=next(r for r in range(c,n) if A[r][c]!=0); A[c],A[p]=A[p],A[c]
        A[c]=[x/A[c][c] for x in A[c]]
        for r in range(n):
            if r!=c and A[r][c]!=0: A[r]=[x-A[r][c]*y for x,y in zip(A[r],A[c])]
    return [A[r][n] for r in range(n)]
cols=[quad(m) for m in MOM]+[quad((0,0,0,1))]
Mt=[[cols[c][r] for c in range(10)] for r in range(10)]
def move(i,j):
    ls=[]
    for h in range(9):
        m=MOM[h]; v=[0]*10             # 2 m_i l_j (m . l)
        for y in range(4): v[pairs.index((min(j,y),max(j,y)))]+=2*m[i]*m[y]
        s=solve(Mt,v); assert all(x.denominator==1 for x in s); s=[int(x) for x in s]
        ls.append(([(b,s[b]) for b in range(9) if s[b]],s[9],-sum(s[b]*a_[b] for b in range(9)),-sum(s[b]*b_[b] for b in range(9))))
    return ls
def terms(i,j,ls):                     # as Mov.terms, variables d, t: coefficient key (shift, var, comp)
    T=collections.Counter()
    if i==j: T[(0,)*9,1,9]-=1
    for h,(cs,e,m0,m1) in enumerate(ls):
        up=tuple(int(x==h) for x in range(9)); T[up,0,h]-=-e+m0; T[up,2,h]-=m1
        for b,c in cs: T[tuple(int(x==h)-int(x==b) for x in range(9)),0,h]+=c
    return {a:c for a,c in T.items() if c}
import collections
def templ(o):                          # the certificate has variables t, d-4
    T=collections.Counter()
    for op,sh,lin in rels:
        if op!=o: continue
        for v,c,x in lin:
            if v==1: T[tuple(sh),2,c]+=x
            elif v==2: T[tuple(sh),1,c]+=x; T[tuple(sh),0,c]-=4*x
            else: T[tuple(sh),v,c]+=x
    return {a:c for a,c in T.items() if c}
ops=sorted({r[0] for r in rels}); mv=[]; symops=[]
for o in ops:
    t=templ(o); hit=None
    for i,j in itertools.product(range(3),range(4)):
        ls=move(i,j); u=terms(i,j,ls)
        for s in (1,-1):
            if t=={a:s*c for a,c in u.items()}: hit=(o,s,i,j,ls)
    if hit: mv.append(hit)
    else: symops.append(o)
print('moves',[(m[0],m[1],m[2],m[3]) for m in mv],'other templates',symops)
# ---- symmetries
ty=[(ms[i],i==q) for i in range(9)]
def matrix(S,sig):
    B=next(B for B in itertools.combinations(range(len(S)),3) if det([MOM[sig[i]][:3] for i in B])!=0)
    I=inv([MOM[sig[i]][:3] for i in B])
    for sg in itertools.product((1,-1),repeat=3):
        rhs=[[sg[n]*MOM[S[i]][j]-(MOM[sig[i]][3] if j==3 else 0) for j in range(4)] for n,i in enumerate(B)]
        A=[[sum(I[a][n]*rhs[n][j] for n in range(3)) for j in range(4)] for a in range(3)]
        if any(x.denominator!=1 for r in A for x in r) or abs(det([r[:3] for r in A]))!=1: continue
        A=[[int(x) for x in r] for r in A]+[[0,0,0,1]]
        if all(tuple(sum(MOM[r][a]*A[a][j] for a in range(4)) for j in range(4)) in (tuple(MOM[s]),tuple(-x for x in MOM[s])) for s,r in zip(S,sig)):
            return A,[[int(x) for x in r] for r in inv([r[:3] for r in A[:3]])]
def span(S):
    B=next(B for B in itertools.combinations(range(len(S)),3) if det([MOM[S[i]][:3] for i in B])!=0)
    M=[MOM[S[i]][:3] for i in B]; D=det(M); I=inv(M)
    return D,[[int(D*I[a][B.index(i)]) if i in B else 0 for i in range(len(S))] for a in range(3)]
pk=lambda n: k*low+sum((x+6)*16**i for i,x in enumerate(n))
ch=functools.lru_cache(None)(lambda S,R: changes(mom,ty,S,R)); sy=collections.OrderedDict()
for w in rows:
    if w//low not in symops: continue
    n=tuple(dg(w,j)-6 for j in range(9)); t=[r for r in rels if r[0]==w//low]
    assert len(t)==2 and [x for x in t if not any(x[1])][0][2]==[(0,9,1)]; o=[x for x in t if any(x[1])][0]; assert o[2]==[(0,9,-1)]
    n2=tuple(x+y for x,y in zip(n,o[1])); S=tuple(i for i in range(9) if n[i]>0); R=tuple(i for i in range(9) if n2[i]>0)
    assert min(n+n2)>=0 and max(S+R)<N
    sig=next(s for s in ch(S,R) if all(n[i]==n2[j] for i,j in zip(S,s)))
    sy.setdefault((S,sig),[]).append((w,pk(n2)))
print('symmetries',len(sy),'rows',sum(map(len,sy.values())))
assert all(all(dg(w,j)<=6 for j in range(N,9)) for w in rows)
# ---- vanishing sectors: maximal sets of lines of the top sector that vanish
oldzero=lambda S: any(all(not(z>>(4*j+3)&1) for j in S) for z in zeros)
rk=lambda S: sum(1 for _ in [0]) if False else __import__('sympy').Matrix([list(MOM[i][:3]) for i in S]).rank() if S else 0
rk=functools.lru_cache(None)(rk)
zer=[S for r in range(N+1) for S in itertools.combinations(range(N),r) if oldzero(S)]
mx=[S for S in zer if not any(set(S)<set(U) for U in zer)]
zr=[]
for S in mx:
    done=None
    for r in range(0,N-len(S)+1):
        for ex in itertools.combinations([i for i in range(N) if i not in S],r):
            A=tuple(sorted(S+ex))
            if rk(A)<3: continue
            for i in A:
                J=tuple(j for j in A if j!=i)
                if rk(J)==3 or not ((a_[i]==0 and b_[i]==0) or i not in S): continue
                w=next(w for w in itertools.product((0,1,-1,2,-2),repeat=3) if any(w) and all(sum(x*y for x,y in zip(w,MOM[j]))==0 for j in J))
                done=(i,J,[h for h in range(9) if h not in S],list(w))+span((i,)+J); break
            if done: break
        if done: break
    assert done,(S,'not covered'); zr.append(done)
newz=[sum(1<<(4*h+3) for h in z[2]) for z in zr]
print('vanishing sectors',len(mx),'instead of',len(zeros))
L=lambda x: '['+', '.join(L(y) if isinstance(y,(list,tuple)) else str(y) for y in x)+']'
T=lambda xs: '['+', '.join(f'({a}, {b})' for a,b in xs)+']'
lin=lambda l: f'⟨{T(l[0])}, {l[1]}, {l[2]}, {l[3]}⟩'
import textwrap
def wrap(s): return '\n'.join(textwrap.wrap(s,98,initial_indent='  ',subsequent_indent='    ',break_long_words=False,break_on_hyphens=False))
HEAD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

'''
M=',\n'.join(wrap(f'({o}, {s}, ⟨{k}, {i}, {j}, [{", ".join(map(lin,ls))}]⟩)') for o,s,i,j,ls in mv)
Y=[]
for (S,sig),lab in sy.items():
    A,B=matrix(S,sig); D,C=span(S); D2,C2=span(sig)
    Y.append(wrap(f'(⟨{k}, {k}, {T(zip(S,sig))}, {L(A)}, {L(B)}, ({D}, {D2}), ({L(C)}, {L(C2)})⟩, {T(lab)})'))
Z=',\n'.join(wrap(f'⟨{k}, {i}, {L(J)}, {L(R)}, {L(w)}, {D}, {L(C)}⟩') for i,J,R,w,D,C in zr)
open(out+'/Link.lean','w').write(HEAD+f'''public import QED.FourLoop.SetThree.Num.Sectors
public import QED.DimReg.GaussCert.CompactCut

/-!
# Data that connect a certificate with a sector: moves, symmetries, vanishing sectors

Generated file, for the sector {k} of `prob`.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace {ns}

/-- The moves, each with the number of its template and a sign. -/
def moves : List (ℕ × ℤ × Mov) := [
{M}]

/-- The symmetries, each with the rows and the labels of the partners. -/
def syms : List (Perm × List (ℕ × ℕ)) := [
{chr(44).join(chr(10)+y for y in Y).lstrip(chr(10))}]

/-- The vanishing sectors. -/
def zers : List Zer := [
{Z}]

end {ns}
''')
open(data+'.zeros','w').write(' '.join(map(str,newz)))
