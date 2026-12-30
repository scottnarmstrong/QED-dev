/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Combine

/-! # Exact reconstruction of a target denominator from ordered exponents -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.FastC

open Three
open QED.Algebra.RatCert.Replay
open QED.FourLoop.GroupV.SetThree QED.FourLoop.GroupV.SetThree.Path

noncomputable section

def orderedFrom (j : Nat) (xs : List Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun x _ r y => Nat.ble y x && r x) xs j

theorem orderedFrom_ok {j : Nat} {xs : List Nat} (h : orderedFrom j xs = true) :
    xs.Pairwise (· ≤ ·) ∧ ∀ i ∈ xs, j ≤ i := by
  induction xs generalizing j with
  | nil => simp
  | cons x xs ih =>
    change (_ && orderedFrom x xs) = true at h
    obtain ⟨hl, he⟩ := Bool.and_eq_true_iff.mp h
    have hx := Nat.ble_eq.mp hl
    obtain ⟨ho, ha⟩ := ih he
    refine ⟨List.pairwise_cons.mpr ⟨ha, ho⟩, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hx
    · exact hx.trans (ha i hi)

theorem expand_pairwise (w : Nat) {ns : List Nat} (hn : ns.Pairwise (· ≤ ·)) :
    (expand id w ns).Pairwise (· ≤ ·) := by
  induction ns with
  | nil => simp [expand]
  | cons i ns ih =>
    obtain ⟨hl,hr⟩ := List.pairwise_cons.mp hn
    rw [expand, List.flatMap_cons, List.pairwise_append]
    refine ⟨?_, ih hr, ?_⟩
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · intro a ha b hb
      have ea := (List.mem_replicate.mp ha).2
      obtain ⟨j,hj,hb⟩ := List.mem_flatMap.mp hb
      rw [ea, (List.mem_replicate.mp hb).2]
      exact hl j hj

def expandsTo (w : Nat) (xs : List Nat) := extend 0 w xs && orderedFrom 0 xs

theorem expansion_eq {w : Nat} {xs : List Nat} (c : Nat → Nat)
    (h : expandsTo w xs = true) : xs.map c = expand c w (List.range 64) := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  have hp := extend_perm id ha
  have hu : expand id 0 (List.range 64) = [] := by simp [expand, digit]
  rw [hu, List.nil_append, List.map_id] at hp
  have e := hp.eq_of_pairwise' (orderedFrom_ok hb).1
    (expand_pairwise _ (List.pairwise_lt_range.imp Nat.le_of_lt))
  rw [e]
  simp [expand, List.map_flatMap]

abbrev Powers := List (List Nat)

def targetChecks (v : StoredValue) (es : Powers) (i : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun e _ r j => expandsTo (columnAndPowers v.x j / 2^64) e && r (Nat.succ j)) es i

def targetTerms (d : Den) (v : StoredValue) (es : Powers) (i : Nat) : List Term :=
  List.rec (motive := fun _ => Nat → List Term) (fun _ => [])
    (fun e _ r j => numbered (columnAndPowers v.x j % 2^64) v j
      (d.times ⟨functionInteger v.x j, e.map localIndex⟩) :: r (Nat.succ j)) es i

theorem targetList (d : Den) (v : StoredValue) (es : Powers) (i : Nat)
    (h : targetChecks v es i = true) :
    targetTerms d v es i = (List.range' i es.length).map fun j =>
      numbered (columnAndPowers v.x j % 2^64) v j
        (d.times (fromWord localIndex (functionInteger v.x j)
          (columnAndPowers v.x j / 2^64))) := by
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
    change (_ && targetChecks v es (i+1)) = true at h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    rw [List.length_cons, List.range'_succ, List.map_cons]
    change numbered _ _ _ (d.times ⟨_,e.map localIndex⟩) :: targetTerms d v es (i+1) = _
    rw [ih _ hb, expansion_eq localIndex ha]
    rfl

def expected (i : Nat) (es : Powers) := targetTerms (scale3 i) (RowValues.value i) es 0

theorem expected_eq (i : Nat) (es : Powers)
    (hn : Nat.beq es.length (RowValues.value i).n = true)
    (ht : targetChecks (RowValues.value i) es 0 = true) :
    expected i es = target i := by
  rw [expected, targetList _ _ _ _ ht, Nat.beq_eq.mp hn, ← List.range_eq_range']
  rfl

theorem orderTarget (i : Nat) (ys : List Term) (es : Powers) (p : List Nat)
    (hn : Nat.beq es.length (RowValues.value i).n = true)
    (ht : targetChecks (RowValues.value i) es 0 = true)
    (hp : positions (expected i es).length p = true)
    (he : p.map (lookup (expected i es)) = ys.map some) :
    termPerm (target i) ys := by
  rw [← expected_eq i es hn ht]
  exact order _ _ _ hp he

end

end QED.FourLoop.GroupV.Path.FormC.Trace.FastC

end
