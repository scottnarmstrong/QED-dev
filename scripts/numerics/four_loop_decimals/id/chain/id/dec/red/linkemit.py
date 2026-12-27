"""Writes Num/RedRel.lean."""
import json,store,os
from link import *
W0='@W@/repo/QED/FourLoop/SetOneD/Num/'
L=json.load(open(B+'red/link.json')); W=max(l[2] for l in L)+1; D=max(l[3] for l in L)
from textwrap import wrap as tw
def wrap(s,n=98): return '\n'.join(tw(s,n,subsequent_indent='  ',break_long_words=False,break_on_hyphens=False))
li=lambda l:'['+', '.join(map(str,l))+']'
def strip(x):
    x=list(x)
    while x and x[-1]==0: x.pop()
    return x
olds=list(OLD); keys=sorted({key(l) for l in new}|{key(l) for l in OLD})
def tree(ks):
    if len(ks)==1: return f'.lf {ks[0]} 0 0'
    m=len(ks)//2; return f'.nd {ks[m-1]} ({tree(ks[:m])}) ({tree(ks[m:])})'
hd='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

'''
nw=[NEW.get(l) for l in new]
o=[]
o.append('''/-- A combination of values of labels with a denominator. Either the combination vanishes and the
denominator is the coefficient of the label `key`, or the combination divided by the denominator is
the derivative of the value of the label `key`. -/
structure Rcomb where
  /-- The packed label. -/
  key : ℕ
  /-- The integer factor of the denominator. -/
  con : ℤ
  /-- The powers of the factors `fac₂` in the denominator. -/
  x : List ℕ
  /-- The combination. -/
  E : Row

/-- The factors of the denominators: those of the system and `d - 2`, `d - 1`, `3 d - 4`. -/
def fac₂ : List (List (List ℤ)) := fac ++ [[[2], [1]], [[3], [1]], [[8], [3]]]''')
o.append('/-- The reductions of the masters. For a master which is one of the old labels the combination is\nempty. -/\n'+wrap('def newRel : List Rcomb := '+li((f'⟨{key(l)}, {r[0]}, {li(strip(r[1]))}, Rel.{r[3]}⟩' if r else f'⟨{key(l)}, 1, [], []⟩') for l,r in zip(new,nw))))
o.append('/-- The derivatives of the old labels. -/\n'+wrap('def oldRel : List Rcomb := '+li(f'⟨{key(l)}, {OLD[l][0]}, {li(strip(OLD[l][1]))}, Rel.{OLD[l][3]}⟩' for l in olds)))
o.append('/-- The denominators of the derivatives of the old labels without the factor `2 s`. -/\n'+wrap('def oldDen : List (List (ℕ × ℕ × ℤ)) := '+li(f'Rel.{OLD[l][3][:-1]}Q' for l in olds)))
o.append('/-- The integers of the common denominators of the rows. -/\n'+wrap('def rowCon : List ℤ := '+li(l[0] for l in L)))
o.append('/-- The powers in the common denominators of the rows. -/\n'+wrap('def rowExp : List (List ℕ) := '+li(li(l[1]) for l in L)))
o.append('/-- The tree of the labels. -/\n'+wrap('def relTree : T := '+tree(keys)))
o.append('/-- The number of bits. -/\n'+f'def relW : ℕ := {W}\n\n/-- The bound for the degree. -/\ndef relD : ℕ := {D}')
o.append('''/-- The value of the point of a packed label. -/
noncomputable def pval (d s : ℝ) (κ : ℕ) : ℝ :=
  Point.val ⟨Rel.unpack Rel.sectors κ, false⟩ d s''')
s=hd+'''public import QED.FourLoop.SetOneD.Num.RedLin
public import QED.FourLoop.SetOneD.Num.RedMatrix
public import QED.FourLoop.SetOneD.Num.Rel.CertAll

/-!
# The masters in terms of the old labels

The certificates express the masters of the closed system by 36 other labels, and the derivatives
of these labels by the labels. `newRel` and `oldRel` are the lists of these combinations.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.QuenchedLoop.Num.Red

'''+'\n\n'.join(o)+'\n\nend QED.FourLoop.QuenchedLoop.Num.Red\n'
open(W0+'RedRel.lean','w').write(s)
o=[]
def pf(names): return '⟨'+', '.join(names)+'⟩'
c1=[(i,r[3][:-1]) for i,r in enumerate(nw) if r]
p='\n'.join(f'  · exact rel_zero Rel.{r[3][:-1]} (by decide +kernel) hd hs' if r else '  · rfl' for r in nw)
o.append('/-- **The combinations of the masters vanish.** -/\ntheorem newRel_zero {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) :\n    ∀ r ∈ newRel, r.E.val d s (pval d s) = 0 := by\n  simp only [newRel, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]\n  refine '+wrap('⟨'+', '.join('?_' for _ in nw)+'⟩',90).replace('\n','\n  ')+'\n'+p)
p='\n'.join(f'  · exact old_hasDeriv Rel.{OLD[l][3][:-1]} (by decide +kernel) Rel.fams{l[0]} (by decide +kernel)\n      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs' for l in olds)
o.append('/-- **The derivatives of the old labels.** -/\ntheorem oldRel_deriv {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) :\n    ∀ r ∈ oldRel, HasDerivAt (fun s => pval d s r.key)\n      (r.E.val d s (pval d s) / (r.con * mon fac₂ r.x (d - 4) s)) s := by\n  simp only [oldRel, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]\n  refine '+wrap('⟨'+', '.join('?_' for _ in olds)+'⟩',90).replace('\n','\n  ')+'\n'+p)
open(B+'red/relthm.txt','w').write('\n\n'.join(o)+'\n')
print('W',W,'D',D)
