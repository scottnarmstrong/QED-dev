/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FastUniform

/-! # Shared readings for rows and change columns -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix

open QED.Algebra.RowCert (Pol2)

noncomputable section

/-- A sparse tree of canonical numerators. -/
inductive NumTree where
  | empty
  | tip (num : Num)
  | fork (left right : NumTree)
  deriving Inhabited

def NumTree.pol : NumTree → Nat → Pol2
  | .empty, _ => 0
  | .tip num, j => if j = 1 then num.pol else 0
  | .fork a b, j => if j < 2 then 0
    else if j % 2 = 0 then a.pol (j/2) else b.pol (j/2)

/-- Check each proposed reading at the corresponding canonical numerator. -/
def NumTree.matches (g : Grid) (bound : Bound) : NumTree → Tree → Bool :=
  NumTree.rec (motive := fun _ => Tree → Bool)
    (fun t => Tree.rec true (fun _ _ => false) (fun _ _ _ _ => false) t)
    (fun u t => Tree.rec false (fun tag x => checkNum g bound (tag,x) u)
      (fun _ _ _ _ => false) t)
    (fun _ _ l r t => Tree.rec false (fun _ _ => false) (fun a b _ _ => l a && r b) t)

def NumTree.Matches (g : Grid) (bound : Bound) (u : NumTree) (t : Tree) : Prop :=
  u.matches g bound t = true

theorem NumTree.read {g : Grid} {b : Bound} {u : NumTree} {t : Tree}
    (h : u.Matches g b t) (j : Nat) :
    Reads g (b.code (residue g (get t j))) (u.pol j) := by
  induction u generalizing t j with
  | empty =>
    cases t
    · exact read_missing g b
    · cases h
    · cases h
  | tip p =>
    cases t
    · cases h
    · rw [pol, get]
      split
      · exact checkNum_sound h
      · exact read_missing g b
    · cases h
  | fork a c ha hc =>
    cases t
    · cases h
    · cases h
    · change (_ && _) = true at h
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
      rw [pol, get]
      split
      · exact read_missing g b
      split
      · exact ha hl _
      · exact hc hr _

def atJet (index : Nat → Nat) (t : Tree) (j : Jet) : Nat × Nat :=
  get t (index j.key)

/-- The keys of a left tree agree in order with the cut row. -/
def RowTarget.Aligned (a : RowTarget) (index : Nat → Nat) (t : Tree) : Prop :=
  (tips t).map Prod.fst = a.jets.map (fun j => index j.key)

/-- A shared reading of the cut row on one grid. -/
def RowTarget.Accepted (a : RowTarget) (index : Nat → Nat) (t : Tree)
    (g : Grid) (b : Bound) : Prop :=
  FastMatrix.Accepted g b (a.jets.map fun j =>
    ⟨j.num a.den 4, (atJet index t j).1, (atJet index t j).2⟩)

/-- A balanced search tree assigning sparse multiplication leaves to integral keys. -/
inductive KeyIndex where
  | empty
  | tip (key : Nat)
  | node (pivot : Nat) (left right : KeyIndex)

def KeyIndex.index (t : KeyIndex) : Nat → Nat :=
  KeyIndex.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun a k => if k = a then 1 else 0)
    (fun pivot _ _ l r k => if k < pivot then 2 * l k else 2 * r k + 1) t

def alignedCheck (a : RowTarget) (index : Nat → Nat) (t : Tree) : Bool :=
  (tips t).map Prod.fst == a.jets.map (fun j => index j.key)

theorem aligned_of_check (a : RowTarget) (index : Nat → Nat) (t : Tree)
    (h : alignedCheck a index t = true) : a.Aligned index t := by
  exact beq_iff_eq.mp h

theorem aligned_layout {a : RowTarget} {index : Nat → Nat} {t : Tree}
    (h : a.Aligned index t) :
    tips t = a.jets.map (fun j => (index j.key, atJet index t j)) := by
  have he : tips t = (tips t).map (fun p => (p.1,get t p.1)) := by
    conv_lhs => rw [← List.map_id (tips t)]
    apply List.map_congr_left
    intro p hp
    exact (Prod.ext rfl (Direct.tip_get t p hp).2.symm)
  change (tips t).map Prod.fst = a.jets.map (fun j => index j.key) at h
  calc
    _ = ((tips t).map Prod.fst).map (fun k => (k, get t k)) := by
      rw [List.map_map]
      exact he
    _ = _ := by rw [h, List.map_map]; rfl

/-- All cells of the run use the same checked left row and right-column readings. -/
def checkedReuse {w n d e q : Nat} {a : RowTarget} {index : Nat → Nat}
    {left right : Tree} {p : NumTree} {b c z : Bound} {target : Pol2} {out : Nat}
    (ha : a.Aligned index left) (hl : a.Accepted index left ⟨w,n,d⟩ b)
    (hr : p.Matches ⟨w,n,e⟩ c right) (hd : q ≤ d) (he : q ≤ e)
    (ht : Reads ⟨w,n,q⟩ (z.code out) target)
    (hs : room ⟨w,n,q⟩ b c z a.jets.length = true)
    {cs : List Column} (h : ChopLT.Good left cs)
    (mem : Column.mk (Grid.mk w n q).size right out ∈ cs) :
    Checked ⟨w,n,q⟩ a.jets (fun j => (j.num a.den 4).pol)
      (fun j => p.pol (index j.key)) target where
  a := b
  b := c
  c := z
  key j := index j.key
  x j := residue ⟨w,n,q⟩ (atJet index left j)
  y := out
  left := left
  right := right
  layout := by
    rw [entries_unsigned, aligned_layout ha, List.map_map]
    rfl
  left_ok j hj := hl.reads hd
    (i := ⟨j.num a.den 4, (atJet index left j).1, (atJet index left j).2⟩)
    (List.mem_map.mpr ⟨j,hj,rfl⟩)
  right_ok j _ := reuse he (NumTree.read hr (index j.key))
  result := ht
  sizes := hs
  arithmetic := Signed.check_of_run ((ChopLT.run_eq left cs) ▸ h) _ mem

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix

end
