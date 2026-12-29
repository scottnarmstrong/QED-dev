/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFiveSetsValue
public import QED.FourLoop.GroupV.SetsExist
import QED.FourLoop.GroupV.GroupExists
import QED.FourLoop.GroupV.SelectedGraphs
import QED.FourLoop.GroupV.Allocation

/-!
# One inequality for the five remaining limits

The 478 diagrams contribute the sum over the five indicated sets.
The existing link for the six sets and uniqueness identify the full
coefficient. This uses the counterterms of group V without dividing them.
-/

open Finset

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- The unique limit of the regulated integral of a set. -/
noncomputable def integral (s : SetIndex) : ℝ :=
  Classical.choose (exists_isGroupVSetCoefficient s)

/-- Existence is already known for each set, before computing its value. -/
theorem integral_spec (s : SetIndex) : IsGroupVSetCoefficient s (integral s) :=
  Classical.choose_spec (exists_isGroupVSetCoefficient s)

/-- The sum to be evaluated by the single relation table and row. -/
noncomputable def fiveLimits : ℝ := ∑ s ∈ otherFiveSets, integral s

/-- The indices here begin at zero and omit precisely set 3. -/
theorem fiveLimits_eq :
    fiveLimits = integral 0 + integral 1 + integral 3 + integral 4 + integral 5 := by
  rw [fiveLimits, otherFiveSets, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [add_assoc]

/-- The existing statement in terms of diagrams has this same value. -/
theorem fiveLimits_spec : IsOtherFiveSetsCoefficient fiveLimits :=
  isOtherFiveSetsCoefficient_of_integrals fun s _ => integral_spec s

/-- The other five sets enter through a single number, regardless of how it is computed. -/
theorem split {A : ℝ} (h : IsGroupVCoefficient A) : A = integral 2 + fiveLimits :=
  (h.unique (isGroupVCoefficient_of_integrals integral_spec)).trans
    (sum_sets_eq_setThree_add integral)

/-- One use of the data for all five sets proves the one required inequality. -/
theorem fiveLimits_near {v ε : ℚ} (D : ValueData otherFiveTerms v ε) :
    |fiveLimits - v| ≤ ε :=
  (exists_and_near_otherFiveSets D).2 _ fiveLimits_spec

/-- The two errors and any rounding of the sum of the centres must fit in the final radius. -/
theorem near_of_limits {v₃ v result ε₃ ε : ℚ}
    (h₃ : ∀ x : ℝ, IsSetThreeFamilyCoefficient x → |x - v₃| ≤ ε₃)
    (h : |fiveLimits - v| ≤ ε) (budget : ε₃ + ε + |v₃ + v - result| ≤ 1 / 10 ^ 50) :
    (∃ A : ℝ, IsGroupVCoefficient A) ∧
      ∀ A : ℝ, IsGroupVCoefficient A → |A - result| ≤ 1 / 10 ^ 50 := by
  refine ⟨exists_isGroupVCoefficient, fun A hA => ?_⟩
  have hs := h₃ _ ((isSetThreeFamilyCoefficient_iff_integral _).2 (integral_spec 2))
  rw [split hA]
  have iden : integral 2 + fiveLimits - (result : ℝ) =
      (integral 2 - v₃) + (fiveLimits - v) + ((v₃ : ℝ) + v - result) := by ring
  rw [iden]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add hs h)) le_rfl).trans ?_
  have hb : ((ε₃ + ε + |v₃ + v - result| : ℚ) : ℝ) ≤ ((1 / 10 ^ 50 : ℚ) : ℝ) :=
    Rat.cast_le.mpr budget
  push_cast at hb
  exact hb

/-- Keeping the sum of the two rational centres costs no rounding error. -/
theorem near_of_one_sum {v₃ v : ℚ}
    (h₃ : ∀ x : ℝ, IsSetThreeFamilyCoefficient x → |x - v₃| ≤ 2 / 10 ^ 51)
    (h : |fiveLimits - v| ≤ 8 / 10 ^ 51) :
    (∃ A : ℝ, IsGroupVCoefficient A) ∧
      ∀ A : ℝ, IsGroupVCoefficient A → |A - ((v₃ + v : ℚ) : ℝ)| ≤ 1 / 10 ^ 50 := by
  apply near_of_limits (v₃ := v₃) (v := v) (ε₃ := 2 / 10 ^ 51) (ε := 8 / 10 ^ 51)
  · push_cast
    exact h₃
  · push_cast
    exact h
  · rw [sub_self, abs_zero, add_zero]
    norm_num

end QED.FourLoop.GroupV.OtherFive
