/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FastInputs
public import QED.Build478.FastCheck
public import QED.Algebra.RatCert.Lanes

/-! # Reading a row and a change column once for a whole family of products -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix

open QED.Algebra.RowCert (Pol2 py)
open QED.Algebra.RatCert (Bd)
open Polynomial

noncomputable section

/-- Missing subtrees describe zeros at every key in that subtree. -/
inductive Source where
  | empty
  | tip (i : Input)
  | fork (a b : Source)

def Source.tree : Source → Tree
  | .empty => .empty
  | .tip i => .tip i.signShift i.magnitude
  | .fork a b => .fork a.tree b.tree

def Source.inputs : Source → List Input
  | .empty => []
  | .tip i => [i]
  | .fork a b => a.inputs ++ b.inputs

def Source.pol : Source → Nat → Pol2
  | .empty, _ => 0
  | .tip i, j => if j = 1 then i.u.pol else 0
  | .fork a b, j => if j < 2 then 0
    else if j % 2 = 0 then a.pol (j/2) else b.pol (j/2)

theorem read_missing (g : Grid) (b : Bound) :
    Reads g (b.code (residue g (0,0))) 0 := by
  intro _ _
  refine ⟨0, by simp, Bd.zero _ _ _, ?_⟩
  simp [residue, Grid.eval, Grid.low, Bound.code]

theorem Source.read {g : Grid} {b : Bound} {s : Source}
    (ok : ∀ i ∈ s.inputs, Input.read g b i = true) (j : Nat) :
    Reads g (b.code (residue g (get s.tree j))) (s.pol j) := by
  induction s generalizing j with
  | empty => exact read_missing g b
  | tip i =>
    rw [pol, tree, get]
    split
    · exact checkNum_sound (ok i List.mem_cons_self)
    · exact read_missing g b
  | fork a c ha hc =>
    rw [pol, tree, get]
    split
    · exact read_missing g b
    split
    · exact ha (fun i hi => ok i (List.mem_append_left _ hi)) _
    · exact hc (fun i hi => ok i (List.mem_append_right _ hi)) _

/-- The right tree is a precomputed copy of the tips used in a single bulk test. -/
structure Right (g : Grid) (b : Bound) (v : Nat → Pol2) where
  data : Source
  tree : Tree
  layout : tree = data.tree
  link : ∀ j, v j = data.pol j
  ok : Accepted g b data.inputs

theorem accepted_all {g : Grid} {b : Bound} {l : List Input} (h : Accepted g b l) :
    ∀ i ∈ l, Input.read g b i = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (Input.read g b a && checkInputs g b l) = true at h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ha
    · exact ih hb i hi

theorem Right.read {w n r q : Nat} {b : Bound} {v : Nat → Pol2}
    (h : Right ⟨w,n,r⟩ b v) (le : q ≤ r) (j : Nat) :
    Reads ⟨w,n,q⟩ (b.code (residue ⟨w,n,q⟩ (get h.tree j))) (v j) := by
  rw [h.layout, h.link]
  exact reuse le (Source.read (accepted_all h.ok) j)

/-- The ordering and tags of a row are independent of the depth of a product. -/
def tips : Tree → List (Nat × Nat × Nat)
  | .empty => []
  | .tip t x => [(1,t,x)]
  | .fork a b => (tips a).map (fun p => (2*p.1,p.2)) ++
    (tips b).map (fun p => (2*p.1+1,p.2))

theorem entries_unsigned (g : Grid) (a : Tree) :
    entries (Signed.unsigned g a) = (tips a).map fun p => (p.1, residue g p.2) := by
  induction a with
  | empty => rfl
  | tip => rfl
  | fork a b ha hb =>
    simp only [Signed.unsigned, entries, tips, ha, hb, List.map_map,
      List.map_append, Function.comp_def, down, add_zero]

variable {α : Type} {w n q r s : Nat} {a b c : Bound} {l : List α}
  {j : α → Nat} {u : α → Num} {v : Nat → Pol2}

/-- The left tree and the cut row agree in keys and in a single bulk reading. -/
structure Left (g : Grid) (a : Bound) (l : List α) (j : α → Nat) (u : α → Num) where
  tree : Tree
  tag : α → Nat
  mag : α → Nat
  layout : tips tree = l.map fun t => (j t, tag t, mag t)
  ok : Accepted g a (l.map fun t => ⟨u t, tag t, mag t⟩)

/-- One member of a run uses only the readings of the two entire trees at maximal depth. -/
def fromRun (x : Left ⟨w,n,r⟩ a l j u) (y : Right ⟨w,n,s⟩ b v)
    (h₁ : q ≤ r) (h₂ : q ≤ s) {target : Pol2} {z : Nat}
    (hz : Reads ⟨w,n,q⟩ (c.code z) target)
    (hs : room ⟨w,n,q⟩ a b c l.length = true)
    {cs : List Column} (run : Signed.run x.tree cs = true)
    (mem : Column.mk (Grid.mk w n q).size y.tree z ∈ cs) :
    Checked ⟨w,n,q⟩ l (fun t => (u t).pol) (fun t => v (j t)) target where
  a := a
  b := b
  c := c
  key := j
  left := x.tree
  right := y.tree
  x := fun t => residue ⟨w,n,q⟩ (x.tag t,x.mag t)
  y := z
  layout := by rw [entries_unsigned, x.layout, List.map_map]; rfl
  left_ok := fun t ht => x.ok.reads h₁ (i := ⟨u t,x.tag t,x.mag t⟩)
    (List.mem_map.mpr ⟨t,ht,rfl⟩)
  right_ok := fun t _ => y.read h₂ (j t)
  result := hz
  sizes := hs
  arithmetic := Signed.check_of_run run _ mem

/-- A limit numerator read at depth one can be shifted to the last position of a product. -/
theorem read_last {x : Nat} {p : Pol2} (h : Reads ⟨w,n,1⟩ (c.code x) p) (k : Nat) :
    Reads ⟨w,n,1+k⟩ (c.code (x <<< (w*n*k))) (py ^ k * p) := by
  intro _ _
  obtain ⟨t,ht,bt,et⟩ := h Nat.one_pos rfl
  refine ⟨py ^ k * t, ?_, bt.pyPow k, ?_⟩
  · rw [← mul_sub, add_comm, pow_add]
    exact mul_dvd_mul (dvd_refl _) ht
  · change ((Grid.mk w n 1).modulus : ℤ) ∣ (Grid.mk w n 1).eval t - (x : ℤ) at et
    have hx := mul_dvd_mul_left ((2 : ℤ) ^ (w*n*k)) et
    have hp (i : Nat) : Nat.shiftLeft 1 i = 2 ^ i := Nat.one_shiftLeft _
    simp only [Grid.modulus, Grid.size, hp, Grid.eval, Bound.code, Nat.shiftLeft_eq,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one, map_mul, map_pow,
      QED.Algebra.RowCert.ev_py, ← pow_mul] at hx ⊢
    rw [mul_sub, mul_comm _ (x : ℤ)] at hx
    rw [Nat.mul_add, Nat.mul_one, add_comm, pow_add]
    exact hx

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix

end
