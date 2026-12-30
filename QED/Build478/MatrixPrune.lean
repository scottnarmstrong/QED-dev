/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.MatrixProductBatch

/-! # Omit change coefficients unused by any row in a grid -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix

open QED.Algebra.RowCert (Pol2)

noncomputable section

def NumTree.branch (a b : NumTree) : NumTree :=
  match a, b with
  | .empty, .empty => .empty
  | a, b => .fork a b

theorem NumTree.branch_pol (a b : NumTree) (j : Nat) :
    (branch a b).pol j = (NumTree.fork a b).pol j := by
  cases a <;> cases b <;> simp [branch, NumTree.pol]

/-- Retain only leaves selected by a mask of tree addresses. -/
def NumTree.restrict (p : NumTree) (keep : Nat → Bool) : NumTree :=
  NumTree.rec (motive := fun _ => (Nat → Bool) → NumTree)
    (fun _ => .empty)
    (fun u f => if f 1 then .tip u else .empty)
    (fun _ _ l r f => branch (l fun j => f (2*j)) (r fun j => f (2*j+1))) p keep

theorem NumTree.restrict_read (p : NumTree) (f : Nat → Bool) (j : Nat) (hj : f j = true) :
    (p.restrict f).pol j = p.pol j := by
  induction p generalizing f j with
  | empty => rfl
  | tip num =>
    by_cases he : j = 1
    · subst j
      simp [restrict, hj]
    · simp only [restrict, pol, he, ite_false]
      split <;> simp [pol, he]
  | fork a b ha hb =>
    rw [restrict, branch_pol, pol, pol]
    split
    · rfl
    split
    · rename_i he
      apply ha
      simp only [show 2*(j/2) = j by omega, hj]
    · rename_i he
      apply hb
      simp only [show 2*(j/2)+1 = j by omega, hj]

/-- Every left entry is present in the shared right-tree mask. -/
def RowTarget.MaskOK (a : RowTarget) (index : Nat → Nat) (mask : Nat) : Prop :=
  a.jets.all (fun j => mask.testBit (index j.key)) = true

/-- Checking the masked right tree proves the dot with the full change column. -/
def checkedPruned {w n d e q : Nat} {a : RowTarget} {index : Nat → Nat}
    {left right : Tree} {p : NumTree} {b c z : Bound} {target : Pol2} {out mask : Nat}
    (ha : a.Aligned index left) (hl : a.Accepted index left ⟨w,n,d⟩ b)
    (hm : a.MaskOK index mask)
    (hr : (p.restrict mask.testBit).Matches ⟨w,n,e⟩ c right) (hd : q ≤ d) (he : q ≤ e)
    (ht : Reads ⟨w,n,q⟩ (z.code out) target)
    (hs : room ⟨w,n,q⟩ b c z a.jets.length = true)
    {cs : List Column} (h : ChopLT.Good left cs)
    (mem : Column.mk (Grid.mk w n q).size right out ∈ cs) :
    Checked ⟨w,n,q⟩ a.jets (fun j => (j.num a.den 4).pol)
      (fun j => p.pol (index j.key)) target := by
  let pr := checkedReuse ha hl hr hd he ht hs h mem
  refine ⟨pr.a,pr.b,pr.c,pr.key,pr.x,pr.y,pr.left,pr.right,pr.layout,pr.left_ok,?_,
    pr.result,pr.sizes,pr.arithmetic⟩
  intro j hj
  rw [← p.restrict_read mask.testBit (index j.key) (List.all_eq_true.mp hm j hj)]
  exact pr.right_ok j hj

/-- A checked interval with masked inputs also covers the full change columns. -/
theorem unrestrict_interval {A : Bank} {a : RowTarget} {index : Nat → Nat}
    {D : Den} {s : Nat → Nat} {Y : QED.Algebra.RatCert.Replay.LimitRow}
    {V : Nat → NumTree} {mask lo count : Nat} (h : a.MaskOK index mask)
    (p : Interval (ProductRef.result A a index D s Y
      (fun i => (V i).restrict mask.testBit)) lo count) :
    Interval (ProductRef.result A a index D s Y V) lo count := by
  intro k hk hcount
  obtain ⟨gap, hg, hp⟩ := p k hk hcount
  refine ⟨gap,hg,?_⟩
  have he := List.map_congr_left (l := a.jets) (f := fun j =>
    (j.num a.den 4).pol * ((V k).restrict mask.testBit).pol (index j.key))
    (g := fun j => (j.num a.den 4).pol * (V k).pol (index j.key))
    (fun j hj => by rw [NumTree.restrict_read _ _ _ (List.all_eq_true.mp h j hj)])
  rwa [← he]

def NumTree.covered (p : NumTree) (keep : Nat → Bool) : Bool :=
  NumTree.rec (motive := fun _ => (Nat → Bool) → Bool)
    (fun _ => true) (fun _ h => h 1)
    (fun _ _ l r h => l (fun j => h (2*j)) && r (fun j => h (2*j+1))) p keep

theorem NumTree.restrict_zero (p : NumTree) (f : Nat → Bool) (j : Nat) (hj : f j = false) :
    (p.restrict f).pol j = 0 := by
  induction p generalizing f j with
  | empty => rfl
  | tip a =>
    by_cases he : j = 1
    · subst j
      simp [restrict, pol, hj]
    · simp only [restrict]
      split <;> simp [pol, he]
  | fork a b ha hb =>
    rw [restrict, branch_pol, pol]
    split
    · rfl
    split
    · rename_i he
      apply ha
      simp only [show 2*(j/2) = j by omega, hj]
    · rename_i he
      apply hb
      simp only [show 2*(j/2)+1 = j by omega, hj]

theorem NumTree.zero_off_mask (p : NumTree) (f : Nat → Bool) (h : p.covered f = true)
    (j : Nat) (hj : f j = false) : p.pol j = 0 := by
  induction p generalizing f j with
  | empty => rfl
  | tip u =>
    change f 1 = true at h
    have he : j ≠ 1 := by intro he; subst j; simp [hj] at h
    simp [pol, he]
  | fork a b ha hb =>
    change (_ && _) = true at h
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    rw [pol]
    split
    · rfl
    split
    · rename_i he
      exact ha _ hl _ (by simpa only [show 2*(j/2) = j by omega] using hj)
    · rename_i he
      exact hb _ hr _ (by simpa only [show 2*(j/2)+1 = j by omega] using hj)

/-- Omit left entries that cannot contribute on the grid's output columns. -/
def RowTarget.select (a : RowTarget) (index : Nat → Nat) (mask : Nat) : RowTarget :=
  ⟨a.den,a.jets.filter (fun j => mask.testBit (index j.key))⟩

def leftMaskCheck (V : Nat → NumTree) (mask lo count : Nat) : Bool :=
  (List.range' lo count).all fun i => (V i).covered mask.testBit

/-- Every dropped left label has zero coefficient in the checked output interval. -/
theorem intervalSelect {A : Bank} {a : RowTarget} {index : Nat → Nat}
    {D : Den} {s : Nat → Nat} {Y : QED.Algebra.RatCert.Replay.LimitRow}
    {V : Nat → NumTree} {mask lo count : Nat}
    (h : leftMaskCheck V mask lo count = true)
    (p : Interval (ProductRef.result A (a.select index mask) index D s Y V) lo count) :
    Interval (ProductRef.result A a index D s Y V) lo count := by
  intro k hk hhi
  have hc := List.all_eq_true.mp h k (List.mem_range'_1.mpr ⟨hk,hhi⟩)
  obtain ⟨gap,hg,he⟩ := p k hk hhi
  refine ⟨gap,hg,?_⟩
  rw [omit_zero a.jets (fun j => mask.testBit (index j.key))
    (fun j => (j.num a.den 4).pol) (fun j => (V k).pol (index j.key))
    (fun j _ hj => (V k).zero_off_mask _ hc _ hj)]
  exact he

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix

end
