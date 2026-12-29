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
# Group V as set 3 and the other five sets together

The sets 1, 2, 4, 5 and 6 of group V have 478 of the 518 diagrams. This file states their
contribution as one number, for a computation that treats the five sets together.

**The definition is by subtraction**: all graphs of group V that do not belong to set 3
(`IsInOtherFiveSets`). These include every graph with a counterterm at the external vertex, so no
rule is needed that divides this counterterm. The counterterms are those of the whole group V.
Proved here are:

* there is at most one coefficient (`IsOtherFiveSetsCoefficient.unique`);
* it is the sum of the limits of the five regulated integrals
  (`isOtherFiveSetsCoefficient_of_integrals`), so it exists
  (`exists_isOtherFiveSetsCoefficient`);
* it is the coefficient of set 1 plus that of the sets 2, 4, 5 and 6 together
  (`isOtherFiveSetsCoefficient_iff_of_parts`), so it agrees with `RemainingSets.lean`;
* the coefficient of group V is that of set 3 plus that of the other five sets
  (`isGroupVCoefficient_iff_of_setThree`), and bounds for these two numbers give a bound for group V
  (`IsGroupVCoefficient.near_of_setThree`).

All numbers and all bounds are hypotheses here. No value is claimed. The number 478 is not used in a
proof.
-/

public section

open QED.WickModel QED.OrderNine

namespace QED.FourLoop.GroupV

/-! ### The statement -/

/-- **The graphs of the sets 1, 2, 4, 5 and 6 together**: the graphs with one open electron line
only, without the graphs of set 3. -/
@[expose] def IsInOtherFiveSets : Selection := fun C g =>
  ThreeLoop.IsOpenLineOnly C ∧ ¬ IsSides 1 1 2 C g

/-- **The statement for the sets 1, 2, 4, 5 and 6 together**: the graphs of group V that do not
belong to set 3, with the counterterms of group V, contribute `A` to the coefficient of `(α/π)⁴` of
the electron `g/2 - 1` in the theory with electrons only. -/
@[expose] def IsOtherFiveSetsCoefficient (A : ℝ) : Prop :=
  IsSelectedCoefficient IsInOtherFiveSets A

/-- **The sets 1, 2, 4, 5 and 6 together have at most one coefficient.** -/
theorem IsOtherFiveSetsCoefficient.unique {A B : ℝ} (h : IsOtherFiveSetsCoefficient A)
    (h' : IsOtherFiveSetsCoefficient B) : A = B :=
  IsSelectedCoefficient.unique h h'

/-- **The other five sets by subtraction** of set 3 from group V. -/
theorem isOtherFiveSetsCoefficient_sub {A A₃ : ℝ} (h : IsGroupVCoefficient A)
    (h₃ : IsSetThreeFamilyCoefficient A₃) : IsOtherFiveSetsCoefficient (A - A₃) :=
  IsSelectedCoefficient.sub (fun _ _ hC => hC.1) ((isSelectedCoefficient_openLine_iff A).2 h)
    ((isSelectedCoefficient_setThree_iff A₃).2 h₃)

/-! ### The five integrals -/

/-- The places of the sets 1, 2, 4, 5 and 6 in the list of the six sets, which begins at `0`. -/
@[expose] def otherFiveSets : Finset SetIndex := {0, 1, 3, 4, 5}

/-- The sum over the six sets: set 3 and the other five sets. -/
theorem sum_sets_eq_setThree_add {M : Type*} [AddCommMonoid M] (A : SetIndex → M) :
    ∑ s, A s = A 2 + ∑ s ∈ otherFiveSets, A s := by
  have h : (Finset.univ : Finset SetIndex) = insert 2 otherFiveSets := by decide
  rw [h, Finset.sum_insert (by decide)]

/-- **The other five sets from the five integrals.** If for each of the sets 1, 2, 4, 5 and 6 the
regulated integral converges to `A s`, the five sets together contribute the sum of the `A s`. -/
theorem isOtherFiveSetsCoefficient_of_integrals {A : SetIndex → ℝ}
    (h : ∀ s ∈ otherFiveSets, IsGroupVSetCoefficient s (A s)) :
    IsOtherFiveSetsCoefficient (∑ s ∈ otherFiveSets, A s) := by
  choose B hB using exists_isGroupVSetCoefficient
  have hsum := isOtherFiveSetsCoefficient_sub (isGroupVCoefficient_of_integrals hB)
    ((isSetThreeFamilyCoefficient_iff_integral _).2 (hB 2))
  have heq : ∑ s, B s - B 2 = ∑ s ∈ otherFiveSets, A s := by
    rw [sum_sets_eq_setThree_add, Finset.sum_congr rfl fun s hs => (hB s).unique (h s hs),
      add_sub_cancel_left]
  exact heq ▸ hsum

/-- **The coefficient of the sets 1, 2, 4, 5 and 6 together exists**: their diagrams, with their
counterterm diagrams, contribute a real number to the coefficient of `(α/π)⁴` of the electron
`g/2 - 1`. Nothing is said about the value of this number. -/
theorem exists_isOtherFiveSetsCoefficient : ∃ A : ℝ, IsOtherFiveSetsCoefficient A := by
  choose A hA using exists_isGroupVSetCoefficient
  exact ⟨_, isOtherFiveSetsCoefficient_of_integrals fun s _ => hA s⟩

/-! ### Group V from its two parts -/

/-- **Group V is the sum of set 3 and the other five sets.** -/
theorem isGroupVCoefficient_iff_of_setThree {A₃ B : ℝ} (h₃ : IsSetThreeFamilyCoefficient A₃)
    (hB : IsOtherFiveSetsCoefficient B) (A : ℝ) : IsGroupVCoefficient A ↔ A = A₃ + B := by
  have key {A : ℝ} (h : IsGroupVCoefficient A) : A = A₃ + B := by
    linarith [(isOtherFiveSetsCoefficient_sub h h₃).unique hB]
  refine ⟨key, ?_⟩
  rintro rfl
  obtain ⟨A, h⟩ := exists_isGroupVCoefficient
  exact key h ▸ h

/-- **The other five sets are set 1 and the sets 2, 4, 5 and 6 together.** -/
theorem isOtherFiveSetsCoefficient_iff_of_parts {A₁ B : ℝ} (h₁ : IsSetOneFamilyCoefficient A₁)
    (hB : IsRemainingSetsCoefficient B) (A : ℝ) : IsOtherFiveSetsCoefficient A ↔ A = A₁ + B := by
  obtain ⟨A₃, h₃⟩ := exists_isGroupVSetCoefficient 2
  have h₃ := (isSetThreeFamilyCoefficient_iff_integral _).2 h₃
  have key {A : ℝ} (h : IsOtherFiveSetsCoefficient A) : A = A₁ + B := by
    have h1 := (isGroupVCoefficient_iff_of_setThree h₃ h _).2 rfl
    linarith [(isGroupVCoefficient_iff_of_parts h₁ h₃ hB _).1 h1]
  refine ⟨key, ?_⟩
  rintro rfl
  obtain ⟨A, h⟩ := exists_isOtherFiveSetsCoefficient
  exact key h ▸ h

/-- **The coefficient of group V from two values**: `v₃` for set 3 and `w` for the other five sets
together. The coefficient exists, and its distance from `v₃ + w` is at most the sum of the two
errors. -/
theorem IsGroupVCoefficient.near_of_setThree {v₃ ε₃ w δ : ℝ}
    (h₃ : ∀ A : ℝ, IsSetThreeFamilyCoefficient A → |A - v₃| ≤ ε₃)
    (h : ∀ A : ℝ, IsOtherFiveSetsCoefficient A → |A - w| ≤ δ) :
    (∃ A : ℝ, IsGroupVCoefficient A) ∧
      ∀ A : ℝ, IsGroupVCoefficient A → |A - (v₃ + w)| ≤ ε₃ + δ := by
  refine ⟨exists_isGroupVCoefficient, fun A hA => ?_⟩
  obtain ⟨A₃, hA₃⟩ := exists_isGroupVSetCoefficient 2
  have hA₃ := (isSetThreeFamilyCoefficient_iff_integral _).2 hA₃
  obtain ⟨B, hB⟩ := exists_isOtherFiveSetsCoefficient
  rw [(isGroupVCoefficient_iff_of_setThree hA₃ hB A).1 hA, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (h₃ _ hA₃) (h _ hB))

end QED.FourLoop.GroupV
