/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.Bounds
public import QED.FourLoop.LoopA.MassBound
public import QED.FourLoop.LoopA.RowSystem
public import QED.FourLoop.Passage.RowStoredEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The bounds of the 58 functions on the legs of a stored row

* `abs_sol_le`: the bounds of the 58 functions for all `T`;
* `solBoundTest`: the test that the stored bounds of a row are not smaller;
* `bounded_sol`: **the 58 functions have the stored bounds**.
-/

@[expose] public section

namespace QED.FourLoop.LoopA

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg Set

noncomputable section

/-- The bound of the function `i`. -/
def solB (i : ℕ) : ℚ := bif Nat.blt i 57 then boundList.getD i 0 else bH

theorem abs_sol_le (i : Fin 58) {T : ℝ} (hT : 0 < T) :
    |sol T i| ≤ solB i * if T ≤ 1 then 1 else T ^ solPow i := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · have h1 := abs_massInt_le hT
    rw [sol_last]
    change _ ≤ (bH : ℝ) * if T ≤ 1 then 1 else T ^ 1
    rwa [pow_one]
  · have h1 : Nat.blt i 57 = true := Nat.blt_eq.mpr i.2
    have h2 : solB (i.castSucc : Fin 58) = bB i := by
      rw [solB, Fin.val_castSucc, h1]; rfl
    have h3 : solPow (i.castSucc : Fin 58) = pow i := solPow_eq i
    rw [sol_castSucc, h2, h3]
    exact abs_fn_le i hT

theorem solB_nonneg (i : Fin 58) : (0 : ℝ) ≤ solB i := by
  have h1 := (abs_nonneg _).trans (abs_sol_le i one_pos)
  rwa [ite_eq_left le_rfl, mul_one] at h1

/-- **The test of the stored bounds.** -/
def solBoundTest (D : Stored) : Bool :=
  allBelow (fun i => allBelow (fun k =>
    decide (solB i * max 1 (D.x (k + 1) ^ solPow i) ≤ D.b k i)) D.K &&
      (decide (solB i ≤ D.b D.K i) && decide ((solPow i : ℤ) ≤ D.as.getD i 0))) 58

/-- **The 58 functions have the bounds of the row.** -/
theorem bounded_sol {D : Stored} {bad : List (ℕ × ℕ)} (hD : D.endsTest bad = true)
    (h : solBoundTest D = true) : (D.row 58).Bounded fun T s => sol T s.1 := by
  intro k hk T hT s
  have h1 := allBelow_sound h s.1 s.1.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨h1, h2, h3⟩ := h1
  unfold RowData.leg at hT
  rw [RowData.bound]
  change |sol T s.1| ≤ ((D.b k s.1 : ℚ) : ℝ) * _
  split_ifs at hT ⊢ with h4
  · have h5 : 0 < T := (Stored.x_nonneg k).trans_lt hT.1
    have h6 := of_decide_eq_true (allBelow_sound h1 k h4)
    have h7 : (solB s.1 * max 1 ((D.x (k + 1) : ℝ) ^ solPow s.1) : ℝ) ≤ D.b k s.1 := by
      exact_mod_cast h6
    have h8 : T < D.x (k + 1) := hT.2
    rw [mul_one]
    refine (abs_sol_le s.1 h5).trans (le_trans ?_ h7)
    refine mul_le_mul_of_nonneg_left ?_ (solB_nonneg s.1)
    split_ifs
    · exact le_max_left _ _
    · exact (pow_le_pow_left₀ h5.le h8.le _).trans (le_max_right _ _)
  · obtain rfl : k = D.K := le_antisymm hk (not_lt.1 h4)
    have h5 : (1 : ℝ) < T := by
      have h6 : ((1 : ℚ) : ℝ) ≤ D.x D.K := Rat.cast_le.2 (Stored.one_le_last hD)
      rw [Rat.cast_one] at h6
      exact h6.trans_lt hT
    have h6 : (solB s.1 : ℝ) ≤ D.b D.K s.1 := Rat.cast_le.2 h2
    refine (abs_sol_le s.1 (one_pos.trans h5)).trans ?_
    rw [ite_eq_right (not_le.2 h5)]
    have h7 : T ^ solPow s.1 ≤ T ^ (D.row 58).a s := by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ h5.le h3
    exact mul_le_mul h6 h7 (by positivity) ((solB_nonneg s.1).trans h6)

end

end QED.FourLoop.LoopA

end
