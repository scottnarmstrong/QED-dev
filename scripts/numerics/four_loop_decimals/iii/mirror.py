"""The pairs that are mirror images: the bare density of a pair is that of its image.

usage: mirror.py F     F = a, c, g, h or i; writes OUT/Mirror/F.lean, for c also CTree1.lean, CTree2.lean
A label of one sector is written with the forms of the other one after the exchange of two photon momenta.
"""
import os,sys,textwrap
from sympy import Matrix
import paths
import target as G
from exist import sectors
G.NU=dict(a=(1,1,1,2,2,2,2,2,0),b=(1,1,1,2,2,3,2,0,0),c=(1,1,1,2,2,2,2,2,0),d=(1,1,1,2,2,2,2,2,0),g=(1,1,1,2,3,2,2,0,0),i=(1,1,1,3,2,2,2,0,0),j=(1,1,1,3,3,2,0,0,0),**G.NU)
S=sectors()
def quad(u):return [u[a]*u[b]*(1 if a==b else 2) for a in range(4) for b in range(a,4)]
def route(k,k1,x,y):
    """for each variable of k: ('kept',b) or ('lin',{b:c},e,m0,m1), after the exchange of the momenta x and y"""
    N,M,V=S[k][:3];V1=S[k1][2];sw=lambda u:[u[{x:y,y:x}.get(i,i)] for i in range(4)];es=[]
    cols=[quad(v[2]) for v in V1]+[quad([0,0,0,1])]
    A=Matrix(10,10,lambda i,j:cols[j][i])
    for h,v in enumerate(V):
        assert v[2]==v[3]
        s=list(A.LUsolve(Matrix(quad(sw(v[2])))));assert all(c.q==1 for c in s)
        cs={b:int(c) for b,c in enumerate(s[:9]) if c};e=int(s[9])
        m0=v[0]-sum(c*V1[b][0] for b,c in cs.items());m1=v[1]-sum(c*V1[b][1] for b,c in cs.items())
        es.append((cs,e,m0,m1))
    return es
C=dict(a=(2,0,0,2,0,0),c=(2,0,0,2,6,2),g=(1,0,0,1,12,6),h=(2,1,1,2,15,7),i=(2,1,1,2,18,8))
f=sys.argv[1];p,q,x,y,k0,fn=C[f];F=f.upper();k,k1=k0+p,k0+q;N,M,V=S[k][:3];V1=S[k1][2]
es=route(k,k1,x,y);ent=[];src=[None]*N
for h,(cs,e,m0,m1) in enumerate(es):
    b=next(iter(cs))
    if h<N:assert len(cs)==1 and cs[b]==1 and b<N and not (e or m0 or m1);ent.append(f'.kept {b}');src[b]=h
    else:ent.append(f'.lin ⟨[{", ".join(f"({b}, {c})" for b,c in cs.items())}], {e}, {m0}, {m1}⟩')
A=[[int({x:y,y:x}.get(i,i)==j) for j in range(4)] for i in range(4)];B=[r[:3] for r in A[:3]]
mul=lambda u:[sum(u[a]*A[a][j] for a in range(4)) for j in range(4)]
pul=', '.join(f'({mul(v[2])}, {mul(v[3])})' for v in V1)
# the labels that occur, and bounds for the check
keys=set();nrm=0;deg=0
for (n,dd,dt),c in G.expand(f,p).items():
    ls={(0,)*9};z=1
    for h,m in enumerate(n):
        cs,e,m0,m1=es[h]
        if h<N:b=next(iter(cs));ls={tuple(t+(m if i==b else 0) for i,t in enumerate(l)) for l in ls};continue
        for _ in range(-m):
            u={tuple(t-(i==b) for i,t in enumerate(l)) for l in ls for b in cs}
            if e or m0 or m1:u|=ls
            ls=u
        z*=(sum(map(abs,cs.values()))+abs(e)+abs(m0)+abs(m1))**(-m)
    keys|=ls;nrm+=abs(c)*z;deg=max(deg,dd)
for (n,dd,dt),c in G.expand(f,q).items():keys.add(n);nrm+=abs(c);deg=max(deg,dd)
pk=sorted(k1*16**9+sum((x_+6)<<4*i for i,x_ in enumerate(n)) for n in keys)
W=max(nrm.bit_length()+6,48);D=deg+3
print(f,'labels',len(pk),'W',W,'D',D)
parts=[]
def top(ks):
    """tree over pieces with at most 1000 labels"""
    if len(ks)<=1000 or len(ks)==len(pk)<=1200:parts.append(ks);return f'labelTree{len(parts)}'
    m=len(ks)//2;return f'.nd {ks[m-1]} ({top(ks[:m])}) ({top(ks[m:])})'
t0=top(pk)
trees=f'/-- The tree of the labels. -/\ndef labelTree : T := {G.tree(pk)}\n' if len(parts)==1 else ''.join(f'/-- A part of the tree of the labels. -/\ndef labelTree{j+1} : T := {G.tree(u)}\n\n' for j,u in enumerate(parts))+f'/-- The tree of the labels. -/\ndef labelTree : T := {t0}\n'
files={}
if len(parts)>4:                                          # files with at most four parts of the tree each
    for a in range(0,len(parts),4):files[f'{F}Tree{a//4+1}']=''.join(f'/-- A part of the tree of the labels. -/\ndef labelTree{j+1} : T := {G.tree(u)}\n\n' for j,u in enumerate(parts) if a<=j<a+4)
    trees=f'/-- The tree of the labels. -/\ndef labelTree : T := {t0}\n'
def wrap(t):
    o=[]
    for l in t.split('\n'):
        if len(l)<=100 or l.lstrip().startswith(('/--','theorem')):o.append(l);continue
        ind=len(l)-len(l.lstrip());o+=textwrap.wrap(l.strip(),98,initial_indent=' '*ind,subsequent_indent=' '*(ind+2),break_long_words=False,break_on_hyphens=False)
    return '\n'.join(o)
P=str(paths.OUT/'Mirror')+'/'
os.makedirs(P,exist_ok=True)
open(P+F+'.lean','w').write(wrap(f'''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Mirror
public import QED.FourLoop.SetThree.Num.Bare
{''.join(f'public import QED.FourLoop.SetThree.Num.Mirror.{n}'+chr(10) for n in files)}
/-!
# The mirror image of `f3{f}` with the massive photon {p}

The exchange of the momenta of the photons {x} and {y} reverses the electron line of `f3{f}`. The
bare density with the massive photon {p} has the same value as the one with the massive photon {q}
(`bareVal_mirror`).
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.Mirror{F}

/-- The exchange of the momenta, from the sector {k} to the sector {k1}. -/
def route : Route where
  k := {k}
  k' := {k1}
  es := [{', '.join(ent)}]
  src := {src}
  A := {A}
  B := {B}
  pul := [{pul}]

theorem route_ok : route.ok prob = true := by decide +kernel

theorem tops_ok : route.tops prob (top{F} {p}) (top{F} {q}) = true := by decide +kernel

theorem forms_ok : ((tgt{F} {p}).all fun u => formsIn prob route.k u.2) = true := by
  decide +kernel

{trees}
/-- The labels of the two densities agree after the change of the momenta. -/
theorem labels_ok : checkT {W} {D} 1 labelTree (top{F} {q}) [(0, 0, 1)]
    (route.pullT (tgt{F} {p}) ++ negT (tgt{F} {q})) [] ([] : List (Stp prob)) = true := by
  decide +kernel

/-- **The bare density with the massive photon {p} has the value of its mirror image.** -/
theorem bareVal_mirror {{d T : ℝ}} (hd : 0 < d) (hd' : Irr d) (hT : 0 < T) :
    bareVal d T {fn} {p} = bareVal d T {fn} {q} :=
  route.sum_eq (good hd hd' hT) route_ok (top{F}_sec {p}) (top{F}_sec {q}) tops_ok forms_ok
    labels_ok

end QED.FourLoop.SetThree.Num.Mirror{F}
'''))
for n,b in files.items():
    open(P+n+'.lean','w').write(wrap(f'''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Target

/-!
# The mirror image of `f3{f}`: labels

Parts of the search tree of the labels which occur in the two bare densities.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num.Mirror{F}

{b}end QED.FourLoop.SetThree.Num.Mirror{F}
'''))
