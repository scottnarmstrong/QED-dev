/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetOneFamily
import QED.FourLoop.GroupV.GroupExists
import QED.FourLoop.GroupV.Link.SetOne
import QED.FourLoop.GroupV.SelectedGraphs
import QED.FourLoop.GroupV.SetsExist

/-!
# The sets 2, 4, 5 and 6 of group V together

In the sets 2, 4, 5 and 6 at least two photons cross the external vertex. They have 330 of the 518
diagrams of group V. The counterterm at the external vertex belongs to these sets in common. A
statement for one of them needs a rule that divides it. A statement for the four sets together needs
no rule, and is made here.

**The definition is by subtraction**: all graphs of group V that belong neither to set 1 nor to set
3 (`IsInRemainingSets`). These include every graph with a counterterm at the external vertex. The
counterterms are those of the whole group V. Proved here are:

* there is at most one coefficient (`IsRemainingSetsCoefficient.unique`);
* it is the sum of the limits of the four regulated integrals
  (`isRemainingSetsCoefficient_of_integrals`), so it exists (`exists_isRemainingSetsCoefficient`);
* a number is the coefficient of group V exactly if it is the sum of the coefficients of set 1, of
  set 3 and of the remaining sets (`isGroupVCoefficient_iff_of_parts`).

Nothing is said about the value: no digit, no bound and no sign is proved here. The number 330 is
not used in a proof.
-/

public section

open QED.WickModel QED.OrderNine

namespace QED.FourLoop.GroupV

/-! ### The graphs -/

/-- **The graphs of the sets 2, 4, 5 and 6 together**: the graphs with one open electron line only,
without the graphs of set 1 and without the graphs of set 3. -/
@[expose] def IsInRemainingSets : Selection := fun C g =>
  (ThreeLoop.IsOpenLineOnly C ∧ ¬ IsSides 1 0 3 C g) ∧ ¬ IsSides 1 1 2 C g

/-- A graph of set 3 is not a graph of set 1. -/
private theorem not_isSides_of_isSides {N : ℕ} {κ : Fin N → Wick.VertexKind}
    {C : Contraction 1 1 κ} {g : Graded.Grading κ} (h : IsSides 1 1 2 C g) :
    ¬ IsSides 1 0 3 C g := by
  rintro ⟨-, y, hy, -, -, hy'⟩
  obtain ⟨-, x, hx, -, -, hx'⟩ := h
  obtain rfl : x = y := Sum.inr_injective (hx.symm.trans hy)
  omega

/-! ### The statement -/

/-- **The statement for the sets 2, 4, 5 and 6 together**: the graphs of group V that belong neither
to set 1 nor to set 3, with the counterterms of group V, contribute `A` to the coefficient of
`(α/π)⁴` of the electron `g/2 - 1` in the theory with electrons only. -/
@[expose] def IsRemainingSetsCoefficient (A : ℝ) : Prop := IsSelectedCoefficient IsInRemainingSets A

/-- **The sets 2, 4, 5 and 6 together have at most one coefficient.** -/
theorem IsRemainingSetsCoefficient.unique {A B : ℝ} (h : IsRemainingSetsCoefficient A)
    (h' : IsRemainingSetsCoefficient B) : A = B :=
  IsSelectedCoefficient.unique h h'

/-- **The remaining sets by subtraction** from group V and the sets 1 and 3. -/
theorem isRemainingSetsCoefficient_sub {A A₁ A₃ : ℝ} (h : IsGroupVCoefficient A)
    (h₁ : IsSetOneFamilyCoefficient A₁) (h₃ : IsSetThreeFamilyCoefficient A₃) :
    IsRemainingSetsCoefficient (A - A₁ - A₃) := by
  refine IsSelectedCoefficient.sub (fun C g hC => ⟨hC.1, not_isSides_of_isSides hC⟩)
    (IsSelectedCoefficient.sub (fun C g hC => hC.1) ((isSelectedCoefficient_openLine_iff A).2 h)
      ((isSetOneFamilyCoefficient_iff A₁).1 h₁)) ((isSelectedCoefficient_setThree_iff A₃).2 h₃)

/-! ### The four integrals -/

/-- The places of the sets 2, 4, 5 and 6 in the list of the six sets, which begins at `0`. -/
@[expose] def remainingSets : Finset SetIndex := {1, 3, 4, 5}

/-- The sum over the six sets: set 1, set 3 and the remaining sets. -/
theorem sum_sets_eq {M : Type*} [AddCommMonoid M] (A : SetIndex → M) :
    ∑ s, A s = A 0 + A 2 + ∑ s ∈ remainingSets, A s := by
  have h : (Finset.univ : Finset SetIndex) = insert 0 (insert 2 remainingSets) := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), add_assoc]

/-- **The remaining sets from the four integrals.** If for each of the sets 2, 4, 5 and 6 the
regulated integral converges to `A s`, the four sets together contribute the sum of the `A s`. -/
theorem isRemainingSetsCoefficient_of_integrals {A : SetIndex → ℝ}
    (h : ∀ s ∈ remainingSets, IsGroupVSetCoefficient s (A s)) :
    IsRemainingSetsCoefficient (∑ s ∈ remainingSets, A s) := by
  choose B hB using exists_isGroupVSetCoefficient
  have hsum := isRemainingSetsCoefficient_sub (isGroupVCoefficient_of_integrals hB)
    ((isSetOneFamilyCoefficient_iff_integral _).2 (hB 0))
    ((isSetThreeFamilyCoefficient_iff_integral _).2 (hB 2))
  have heq : ∑ s, B s - B 0 - B 2 = ∑ s ∈ remainingSets, A s := by
    rw [sum_sets_eq, Finset.sum_congr rfl fun s hs => (hB s).unique (h s hs)]
    ring
  exact heq ▸ hsum

/-- **The coefficient of the sets 2, 4, 5 and 6 together exists**: their diagrams, with their
counterterm diagrams, contribute a real number to the coefficient of `(α/π)⁴` of the electron
`g/2 - 1`. Nothing is said about the value of this number. -/
theorem exists_isRemainingSetsCoefficient : ∃ A : ℝ, IsRemainingSetsCoefficient A := by
  choose A hA using exists_isGroupVSetCoefficient
  exact ⟨_, isRemainingSetsCoefficient_of_integrals fun s _ => hA s⟩

/-! ### Group V from its three parts -/

/-- **Group V is the sum of set 1, set 3 and the remaining sets.** -/
theorem isGroupVCoefficient_iff_of_parts {A₁ A₃ B : ℝ} (h₁ : IsSetOneFamilyCoefficient A₁)
    (h₃ : IsSetThreeFamilyCoefficient A₃) (hB : IsRemainingSetsCoefficient B) (A : ℝ) :
    IsGroupVCoefficient A ↔ A = A₁ + A₃ + B := by
  have key {A : ℝ} (h : IsGroupVCoefficient A) : A = A₁ + A₃ + B := by
    linarith [(isRemainingSetsCoefficient_sub h h₁ h₃).unique hB]
  refine ⟨key, ?_⟩
  rintro rfl
  obtain ⟨A, h⟩ := exists_isGroupVCoefficient
  exact key h ▸ h

end QED.FourLoop.GroupV
