/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingSets
import QED.FourLoop.GroupV.GroupExists
import QED.FourLoop.GroupV.SelectedGraphs
import QED.FourLoop.GroupV.SetsExist

/-!
# The coefficient of group V from the values of its parts

The coefficient of group V is the sum of the coefficients of set 1, of set 3, and of the sets 2, 4,
5 and 6 together. So bounds for these three numbers give a bound for the coefficient of group V, and
the errors add up (`IsGroupVCoefficient.near_of_parts`). The value of the sets 2, 4, 5 and 6 may be
given in two ways:

* as one number for the four sets together (`IsRemainingSetsCoefficient`);
* as four numbers, one for each regulated integral (`IsGroupVSetCoefficient`). They add up to one
  number for the four sets together (`IsRemainingSetsCoefficient.near_of_sets`), and
  `IsGroupVCoefficient.near_of_sets` uses them directly.

In the second way no rule for the counterterm at the external vertex is needed either, since the
four statements are about integrals. A rule is needed only to state each of the four sets in
diagrams.

All numbers and all bounds are hypotheses here. No value is claimed.
-/

public section

namespace QED.FourLoop.GroupV

/-- **The sets 2, 4, 5 and 6 together from four values.** If the limit of each of the four regulated
integrals is within `ε s` of `v s`, then the coefficient of the four sets together is within the sum
of the `ε s` of the sum of the `v s`. -/
theorem IsRemainingSetsCoefficient.near_of_sets {v ε : SetIndex → ℝ}
    (h : ∀ s ∈ remainingSets, ∀ A : ℝ, IsGroupVSetCoefficient s A → |A - v s| ≤ ε s) {A : ℝ}
    (hA : IsRemainingSetsCoefficient A) :
    |A - ∑ s ∈ remainingSets, v s| ≤ ∑ s ∈ remainingSets, ε s := by
  choose B hB using exists_isGroupVSetCoefficient
  rw [hA.unique (isRemainingSetsCoefficient_of_integrals fun s _ => hB s),
    ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => h s hs _ (hB s))

/-- **The coefficient of group V from three values**: `v₁` for set 1, `v₃` for set 3 and `w` for the
sets 2, 4, 5 and 6 together. The coefficient exists, and its distance from `v₁ + v₃ + w` is at most
the sum of the three errors. -/
theorem IsGroupVCoefficient.near_of_parts {v₁ ε₁ v₃ ε₃ w δ : ℝ}
    (h₁ : ∀ A : ℝ, IsSetOneFamilyCoefficient A → |A - v₁| ≤ ε₁)
    (h₃ : ∀ A : ℝ, IsSetThreeFamilyCoefficient A → |A - v₃| ≤ ε₃)
    (h : ∀ A : ℝ, IsRemainingSetsCoefficient A → |A - w| ≤ δ) :
    (∃ A : ℝ, IsGroupVCoefficient A) ∧
      ∀ A : ℝ, IsGroupVCoefficient A → |A - (v₁ + v₃ + w)| ≤ ε₁ + ε₃ + δ := by
  refine ⟨exists_isGroupVCoefficient, fun A hA => ?_⟩
  choose B hB using exists_isGroupVSetCoefficient
  have hB₁ := (isSetOneFamilyCoefficient_iff_integral _).2 (hB 0)
  have hB₃ := (isSetThreeFamilyCoefficient_iff_integral _).2 (hB 2)
  have hrest := isRemainingSetsCoefficient_of_integrals fun s _ => hB s
  rw [(isGroupVCoefficient_iff_of_parts hB₁ hB₃ hrest A).1 hA, add_sub_add_comm, add_sub_add_comm]
  exact (abs_add_three _ _ _).trans
    (add_le_add (add_le_add (h₁ _ hB₁) (h₃ _ hB₃)) (h _ hrest))

/-- **The coefficient of group V from six values**: `v₁` for set 1, `v₃` for set 3 and `v s` for
each of the sets 2, 4, 5 and 6. The coefficient exists, and its distance from the sum of the six
values is at most the sum of the six errors. -/
theorem IsGroupVCoefficient.near_of_sets {v₁ ε₁ v₃ ε₃ : ℝ} {v ε : SetIndex → ℝ}
    (h₁ : ∀ A : ℝ, IsSetOneFamilyCoefficient A → |A - v₁| ≤ ε₁)
    (h₃ : ∀ A : ℝ, IsSetThreeFamilyCoefficient A → |A - v₃| ≤ ε₃)
    (h : ∀ s ∈ remainingSets, ∀ A : ℝ, IsGroupVSetCoefficient s A → |A - v s| ≤ ε s) :
    (∃ A : ℝ, IsGroupVCoefficient A) ∧
      ∀ A : ℝ, IsGroupVCoefficient A → |A - (v₁ + v₃ + ∑ s ∈ remainingSets, v s)| ≤
        ε₁ + ε₃ + ∑ s ∈ remainingSets, ε s :=
  IsGroupVCoefficient.near_of_parts h₁ h₃ fun _ => IsRemainingSetsCoefficient.near_of_sets h

end QED.FourLoop.GroupV
