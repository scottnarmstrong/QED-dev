/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowEndTest
public import QED.FourLoop.Passage.RowStored
import Mathlib.Data.List.GetD

/-! # Checking when a list of equations is closed under its coefficients -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

/-- Check that an excluded column has no entry in a selected equation. -/
def closedColumn (selected : ℕ → Bool) (c : Col) (j : ℕ) : Bool :=
  selected j || c.ent.all (fun entry => !selected entry.1)

/-- An excluded column of a successful test contributes nothing to a selected equation. -/
theorem closedColumn_sound {selected : ℕ → Bool} {c : Col} {i j : ℕ}
    (h : closedColumn selected c j = true) (hi : selected i = true)
    (hj : selected j = false) : entL i c.ent = [] := by
  have hc : c.ent.all (fun entry => !selected entry.1) = true := by simpa [closedColumn, hj] using h
  have ha : ∀ e ∈ c.ent, e.1 ≠ i := by
    intro e he hEq
    have he' := List.all_eq_true.mp hc e he
    simp [hEq, hi] at he'
  clear h hc
  generalize c.ent = entries at ha ⊢
  induction entries with
  | nil => rfl
  | cons e tail ih =>
    have he := ha e List.mem_cons_self
    have hs := ih fun u hu => ha u (List.mem_cons_of_mem _ hu)
    change (bif e.1.beq i then e.2.getD 0 [] else entL i tail) = []
    cases hEq : e.1.beq i with
    | false => exact hs
    | true => exact (he (Nat.eq_of_beq_eq_true hEq)).elim

/-- Consecutive columns pass the test for the selected subset. -/
def ClosureSlice (selected : ℕ → Bool) (S : List Col) (a n : ℕ) : Prop :=
  S.length = n ∧ ∀ j < n, closedColumn selected (S.getD j default) (a + j) = true

/-- A Boolean check of a finite slice gives the individual column checks. -/
theorem ClosureSlice.of_test {s : ℕ → Bool} {S : List Col} {a n : ℕ}
    (hn : S.length = n)
    (h : (List.range n).all (fun j => closedColumn s (S.getD j default) (a + j)) = true) :
    ClosureSlice s S a n :=
  ⟨hn, fun j hj => List.all_eq_true.mp h j (List.mem_range.mpr hj)⟩

/-- Adjacent successful slices cover their concatenation. -/
theorem ClosureSlice.join {s : ℕ → Bool} {S T : List Col} {a n m : ℕ}
    (h : ClosureSlice s S a n) (k : ClosureSlice s T (a + n) m) :
    ClosureSlice s (S ++ T) a (n + m) := by
  refine ⟨by rw [List.length_append, h.1, k.1], fun j hj => ?_⟩
  rw [List.getD_eq_getElem?_getD]
  by_cases hs : j < S.length
  · rw [List.getElem?_append_left hs, ← List.getD_eq_getElem?_getD]
    exact h.2 j (h.1 ▸ hs)
  · rw [List.getElem?_append_right (Nat.le_of_not_gt hs), ← List.getD_eq_getElem?_getD]
    have hn := h.1
    have hk : j - S.length < m := by omega
    have hindex : a + n + (j - S.length) = a + j := by omega
    simpa only [hindex] using k.2 (j - S.length) hk

end QED.FourLoop.GroupV.LegsGraded.Feed478
