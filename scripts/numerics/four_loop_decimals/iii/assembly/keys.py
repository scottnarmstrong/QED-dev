"""AssemblyKeys.lean: the labels of the masters of the closed system and their derivatives, from System/Key.lean."""
import re
from place import *
s=open(W+'System/Key.lean').read()
sp=s[s.index('def special'):s.index('def keyList')]; kl=s[s.index('def keyList'):]
sp=re.sub(r'--.*','',sp); body=sp[sp.index('![')+2:]
# split into the seven lists
lists=re.findall(r'\[(\(fun.*?\d{13}\))\]',body,re.S); assert len(lists)==7
E=[]
for l in lists:
    ts=re.findall(r'\(fun d (T|_) => (.*?),\s*(\d{13})\)',l,re.S); r=[]
    for v,c,k in ts:
        c=re.sub(r'\s+',' ',c); k=int(k); n=(k&15)-6
        dc=re.sub(r'\bT\b','1',c) if v=='T' else '0'
        r.append((v,c,k,dc,n,k+1 ))
    E.append(r)
import textwrap
def wrap(t,ind): return ('\n'+' '*ind).join(textwrap.wrap(t,96-ind,break_long_words=False,break_on_hyphens=False))
out='def specialSlope : Fin 7 →\n    List (((ℝ → ℝ → ℝ) × ℕ) × (ℝ → ℝ → ℝ) × ℤ × ℕ) := ![\n'
out+=',\n'.join('  ['+',\n    '.join(wrap(f'((fun d {v} => {c}, {k}), fun {"d" if v=="T" else "_"} _ => {dc}, {n}, {k1})',6) for v,c,k,dc,n,k1 in r)+']' for r in E)+']\n'
tab=[]
for m in re.findall(r'special (\d)|\(fun _ _ => (-?\d+), (\d+)\)',kl): tab.append(f'.inr {m[0]}' if not m[2] else f'.inl ({m[1]}, {m[2]})')
assert len(tab)==91
kap=[('some '+t.split(', ')[1][:-1]) if 'inl' in t else 'none' for t in tab]
t1='def keyTab : List ((ℝ × ℕ) ⊕ Fin 7) := [\n  '+wrap(', '.join(tab),2)+']\n'
t2='def keyLab : List (Option ℕ) := [\n  '+wrap(', '.join(kap),2)+']\n'
TEXT=r'''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.AssemblyParts
public import QED.FourLoop.SetThree.Num.System.Key

/-!
# The masters of the closed system in the assembly

The masters of the system are 84 multiples of single labels (`keyLab`) and seven combinations
(`special`). Their derivatives are combinations of labels (`masterSlope`, `hasDerivAt_masters`).
-/

@[expose] public section

open QED.DimReg.GaussCert QED.Algebra.CompactCert

namespace QED.FourLoop.SetThree.Num

open QED.FourLoop.SetThree.Num.System (key keyList special)

/-- The masters: a multiple of a label, or a number of `special`. -/
noncomputable @TAB@
/-- The labels of the masters. -/
@LAB@
/-- A master from its entry in `keyTab`. -/
noncomputable def keyOf : (ℝ × ℕ) ⊕ Fin 7 → Comb
  | .inl u => [(fun _ _ => u.1, u.2)]
  | .inr j => special j

theorem keyList_eq : keyList = keyTab.map keyOf := rfl

theorem keyLab_eq : keyLab = keyTab.map fun u => u.elim (fun v => some v.2) fun _ => none := rfl

theorem length_keyTab : keyTab.length = 91 := rfl

theorem key_eq (a : Fin 91) :
    key a = keyOf (keyTab[(a : ℕ)]'(a.2.trans_eq length_keyTab.symm)) := by
  rw [key, keyList_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (a.2.trans_eq length_keyTab.symm), Option.map_some, Option.getD_some]

/-- The number of the variable with the mass of the photon, in the sectors of the masters. -/
def massLine (κ : ℕ) : ℕ := if κ / 16 ^ 9 ∈ [1, 7, 26] then 1 else 0

theorem keyLab_ok : keyLab.all (fun u => u.all fun κ => slopeOk κ (massLine κ)) = true := by
  decide +kernel

theorem slopeOk_of_mem {u : ℝ × ℕ} (h : Sum.inl u ∈ keyTab) :
    slopeOk u.2 (massLine u.2) = true := by
  have h1 : some u.2 ∈ keyLab := by
    rw [keyLab_eq]
    exact List.mem_map.2 ⟨_, h, rfl⟩
  simpa using List.all_eq_true.1 keyLab_ok _ h1

/-- The terms of the combinations `special`, with the derivative of the coefficient, the power of
the massive line and the label with the raised power. -/
noncomputable @SPECIAL@
theorem special_eq_slope (j : Fin 7) : special j = (specialSlope j).map Prod.fst := by
  fin_cases j <;> rfl

theorem hasDerivAt_lin {f : ℝ → ℝ} {c : ℝ} (h : ∀ T, f T = c * T) (T : ℝ) : HasDerivAt f c T := by
  rw [show f = fun T => c * T from funext h]
  simpa using (hasDerivAt_id T).const_mul c

theorem hasDerivAt_special (j : Fin 7) {d T : ℝ} (hd : d ∈ Dims) (hT : 0 < T) :
    HasDerivAt (fun t => (special j).val prob d t)
      ((slopeComb (specialSlope j)).val prob d T) T := by
  rw [special_eq_slope]
  refine hasDerivAt_comb fun u hu => ⟨?_, ?_⟩
  · fin_cases j <;> simp only [specialSlope, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.mem_cons, List.not_mem_nil,
      or_false] at hu <;> rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact hasDerivAt_const _ _
        | exact hasDerivAt_lin (fun T => by ring) _
  · have h : ∀ j, (specialSlope j).map (fun u => (u.1.2, u.2.2)) =
        ((specialSlope j).map (fun u => u.1.2)).map fun κ => (κ, (dgt κ 0 : ℤ) - 6, κ + 1) := by
      intro j
      fin_cases j <;> rfl
    have h' : ∀ j, ((specialSlope j).map fun u => u.1.2).all (fun κ => slopeOk κ 0) = true := by
      intro j
      fin_cases j <;> decide +kernel
    have h1 : (u.1.2, u.2.2) ∈ (specialSlope j).map (fun u => (u.1.2, u.2.2)) :=
      List.mem_map_of_mem hu
    rw [h j] at h1
    obtain ⟨κ, h2, h3⟩ := List.mem_map.1 h1
    have h4 := hasDerivAt_label (List.all_eq_true.1 (h' j) κ h2) hd hT
    have e1 : κ = u.1.2 := congrArg Prod.fst h3
    have e2 : ((dgt κ 0 : ℤ) - 6 : ℤ) = u.2.2.1 := congrArg (fun v => v.2.1) h3
    have e3 : κ + 1 = u.2.2.2 := congrArg (fun v => v.2.2) h3
    rw [← e1, ← e2, ← e3]
    exact h4

/-- The derivatives of the masters. -/
noncomputable def slopeOf : (ℝ × ℕ) ⊕ Fin 7 → Comb
  | .inl u => [(fun _ _ => -((dgt u.2 (massLine u.2) : ℤ) - 6 : ℤ) * u.1,
      u.2 + 16 ^ massLine u.2)]
  | .inr j => slopeComb (specialSlope j)

/-- The derivative of the master `a` as a combination of labels. -/
noncomputable def masterSlope (a : Fin 91) : Comb := slopeOf (keyTab.getD a (.inr 0))

/-- **The derivatives of the masters**, exactly. -/
theorem hasDerivAt_masters (a : Fin 91) {d T : ℝ} (hd : d ∈ Dims) (hT : 0 < T) :
    HasDerivAt (fun t => (key a).val prob d t) ((masterSlope a).val prob d T) T := by
  have hl : (a : ℕ) < keyTab.length := a.2.trans_eq length_keyTab.symm
  have hm := List.getElem_mem hl
  rw [key_eq, masterSlope, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl,
    Option.getD_some]
  generalize keyTab[(a : ℕ)] = u at hm ⊢
  rcases u with u | j
  · have h := (hasDerivAt_label (slopeOk_of_mem hm) hd hT).const_mul u.1
    simp only [keyOf, slopeOf, Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    refine h.congr_deriv ?_
    ring
  · exact hasDerivAt_special j hd hT

/-- The orders of the poles of the seven combinations. -/
noncomputable def specialOrders : List (Comb × ℕ) := (List.finRange 7).map fun j => (special j, 0)

/-- Each master is one of the seven combinations, or a multiple of a label of `keyLab`. -/
theorem key_cases (a : Fin 91) : (key a, 0) ∈ specialOrders ∨
    ∃ c κ, key a = [(fun _ _ => c, κ)] ∧ some κ ∈ keyLab := by
  have hm := List.getElem_mem (a.2.trans_eq length_keyTab.symm)
  rw [key_eq]
  generalize keyTab[(a : ℕ)] = u at hm ⊢
  rcases u with u | j
  · refine .inr ⟨u.1, u.2, rfl, ?_⟩
    rw [keyLab_eq]
    exact List.mem_map.2 ⟨_, hm, rfl⟩
  · exact .inl (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)

end QED.FourLoop.SetThree.Num

end
'''
h=TEXT
h=h.replace('@SPECIAL@',out).replace('@TAB@',t1).replace('@LAB@',t2)
open(OUT+'AssemblyKeys.lean','w').write(h)
print(max(map(len,h.split('\n'))),[len(r) for r in E])
