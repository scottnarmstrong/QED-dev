/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.MatrixProductBatch

/-! # Reuse the denominator and pole checks across a product interval -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix

open QED.Algebra.RatCert.Replay (LimitRow)

noncomputable section

private theorem addId_pairwise (i : Nat) (l : List Nat) (h : l.Pairwise (· ≤ ·)) :
    (addId i l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [addId]
  | cons j l ih =>
    rw [List.pairwise_cons] at h
    by_cases hij : i ≤ j
    · rw [addId, ite_eq_left hij, List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr h⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hij
      · exact hij.trans (h.1 k hk)
    · rw [addId, ite_eq_right hij, List.pairwise_cons]
      refine ⟨?_, ih h.2⟩
      intro k hk
      have he := (addId_perm i l).mem_iff.mp hk
      rcases List.mem_cons.mp he with rfl | hk
      · omega
      · exact h.1 k hk

private theorem sortedIds_pairwise (l : List Nat) : (sortedIds l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [sortedIds]
  | cons i l ih => exact addId_pairwise i (sortedIds l) ih

private theorem sortedIds_perm_eq {l r : List Nat} (h : l.Perm r) :
    sortedIds l = sortedIds r :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => Nat.le_antisymm hab hba)
    (sortedIds_pairwise l) (sortedIds_pairwise r)
    ((sorted_perm l).trans (h.trans (sorted_perm r).symm))

/-- A common dimension factor may be added on both sides of a checked denominator. -/
theorem productGap_fits {D base left : Den} (h : D.fits base left = true) (s : Nat) :
    D.fits (productGap base s) (left.times (changeDen s)) = true := by
  simp only [Den.fits, Bool.and_eq_true, beq_iff_eq] at h ⊢
  constructor
  · simpa only [productGap, changeDen, Den.times, Nat.mul_one] using h.1
  · have hp : (D.ids ++ base.ids).Perm left.ids := by
      have hs := sorted_perm (D.ids ++ base.ids)
      rw [h.2] at hs
      exact hs.symm.trans (sorted_perm left.ids)
    exact sortedIds_perm_eq (by
      simpa only [productGap, changeDen, Den.times, List.append_assoc] using
        hp.append_right (List.replicate s 20))

theorem productGap_pole (base : Den) (s : Nat) :
    (productGap base s).pole = base.pole + s := by
  rw [productGap, times_pole]
  simp only [changeDen_pole]

def ProductRef.core {w n : Nat} {V : Nat → NumTree} (reach pole count : Nat)
    (b c : Bound) (s : Nat → Nat) (target : ProductRef w n V → Bool)
    (r : ProductRef w n V) : Bool :=
  let g : Grid := ⟨w,n,1+(pole+s r.k)⟩
  Nat.ble g.q reach && Nat.ble g.q r.reach && room g b r.bound c count && target r

/-- Check the per-column bounds and targets after the common denominator check. -/
def ProductRef.okCore {w n : Nat} {V : Nat → NumTree} (A : Bank) (reach pole count : Nat)
    (b c : Bound) (base : Den) (s : Nat → Nat) (Y : LimitRow) (r : ProductRef w n V) : Bool :=
  r.core reach pole count b c s (fun r =>
    targetCheck w n A (productGap base (s r.k)) Y r.k c r.target)

def ProductRef.okSharedCore {w n : Nat} {V : Nat → NumTree} (reach pole count : Nat)
    (b c : Bound) (s : Nat → Nat) (a : Code) (Y : LimitRow) (r : ProductRef w n V) : Bool :=
  r.core reach pole count b c s (fun r => targetFromGap w n a Y r.k c r.target)

theorem productChecksCore_sound {w n : Nat} {V : Nat → NumTree} {A : Bank}
    {left : RowTarget} {D base : Den} {reach pole count : Nat} {b c : Bound}
    {s : Nat → Nat} {Y : LimitRow} {rs : List (ProductRef w n V)}
    (fit : D.fits base left.den = true) (poles : base.pole = left.den.pole)
    (hp : base.pole = pole) (hn : left.jets.length = count)
    (h : rs.all (ProductRef.okCore A reach pole count b c base s Y) = true) :
    rs.all (ProductRef.ok A left reach b c D base s Y) = true := by
  apply List.all_eq_true.mpr
  intro r mem
  have hc := List.all_eq_true.mp h r mem
  simp only [ProductRef.ok, productGap_fits fit, Bool.true_and, productGap_pole,
    times_pole, changeDen_pole, poles, Nat.beq_refl, hn]
  simpa only [ProductRef.okCore, ProductRef.core, ← hp, poles] using hc

theorem productChecksSharedCore_sound {w n : Nat} {V : Nat → NumTree} {A : Bank}
    {left : RowTarget} {D base : Den} {reach pole count : Nat} {b c : Bound}
    {s : Nat → Nat} {Y : LimitRow} {a : Code} {rs : List (ProductRef w n V)}
    (fit : D.fits base left.den = true) (poles : base.pole = left.den.pole)
    (hp : base.pole = pole) (hn : left.jets.length = count)
    (h : rs.all (ProductRef.okSharedCore reach pole count b c s a Y) = true) :
    rs.all (ProductRef.okShared A left reach b c D base s a Y) = true := by
  apply List.all_eq_true.mpr
  intro r mem
  have hc := List.all_eq_true.mp h r mem
  simp only [ProductRef.okShared, productGap_fits fit, Bool.true_and, productGap_pole,
    times_pole, changeDen_pole, poles, Nat.beq_refl, hn]
  simpa only [ProductRef.okSharedCore, ProductRef.core, ← hp, poles] using hc

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix

end
