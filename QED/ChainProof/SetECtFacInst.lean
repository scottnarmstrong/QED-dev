/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtFacCase
import Mathlib.Tactic.FinCases

/-!
# The checks for the factors of the counterterm density

The one-loop factors and the `f2a` parts of the two-loop factors have the lines of the first
three-loop family, the `f2b` parts those of the eighth.
-/

@[expose] public section

open QED.Algebra.IBPCert QED.ThreeLoopE QED.ThreeLoopE.SetECert

namespace QED.ChainProof.SetEThree

/-- The photon parameters of a two-loop factor. -/
def ctPadTwo (a : Fin 2 → ℝ) : Fin 3 → ℝ := ![a 0, a 1, 1]

/-- The photon parameters of a one-loop factor. -/
def ctPadOne (a : Fin 1 → ℝ) : Fin 3 → ℝ := ![a 0, 1, 1]

private theorem append_two_three (a : Fin 2 → ℝ) (s : Fin 3 → ℝ) :
    Fin.append a s = ![a 0, a 1, s 0, s 1, s 2] := by
  funext i; fin_cases i <;> rfl

private theorem append_two_two (a : Fin 2 → ℝ) (s : Fin 2 → ℝ) :
    Fin.append a s = ![a 0, a 1, s 0, s 1] := by
  funext i; fin_cases i <;> rfl

private theorem append_one_one (a : Fin 1 → ℝ) (s : Fin 1 → ℝ) :
    Fin.append a s = ![a 0, s 0] := by
  funext i; fin_cases i <;> rfl

private theorem append_three_three (a : Fin 3 → ℝ) (s : Fin 3 → ℝ) :
    Fin.append a s = ![a 0, a 1, a 2, s 0, s 1, s 2] := by
  funext i; fin_cases i <;> rfl

private theorem append_three_two (a : Fin 3 → ℝ) (s : Fin 2 → ℝ) :
    Fin.append a s = ![a 0, a 1, a 2, s 0, s 1] := by
  funext i; fin_cases i <;> rfl

private theorem append_three_one (a : Fin 3 → ℝ) (s : Fin 1 → ℝ) :
    Fin.append a s = ![a 0, a 1, a 2, s 0] := by
  funext i; fin_cases i <;> rfl

private theorem compl_two : ({0, 1} : Finset (Fin 3))ᶜ = {2} := by decide

private theorem compl_one : ({0} : Finset (Fin 3))ᶜ = {1, 2} := by decide

private theorem phLine_one : phLine 1 = 1 := rfl

private theorem phLine_two : phLine 2 = 2 := rfl

private theorem sum_five (g : Fin (2 + 3) → ℝ) : ∑ j, g j =
    g (0 : Fin 5) + g (1 : Fin 5) + g (2 : Fin 5) + g (3 : Fin 5) + g (4 : Fin 5) :=
  Fin.sum_univ_five g

private theorem sum_four (g : Fin (2 + 2) → ℝ) : ∑ j, g j =
    g (0 : Fin 4) + g (1 : Fin 4) + g (2 : Fin 4) + g (3 : Fin 4) := Fin.sum_univ_four g

private theorem sum_two (g : Fin (1 + 1) → ℝ) : ∑ j, g j = g (0 : Fin 2) + g (1 : Fin 2) :=
  Fin.sum_univ_two g

theorem ctCase_twoA {m : ℤ} (hm : m ∈ [1, 2, 3]) :
    CtCase (l := 2) (q := 3) 0 {0, 1} ctLine2a ctExt2a [1, 1, 0, m, m, m] ![0, 1, 3, 4, 5] 1
      {0, 1, 2, 3, 4, 5} ctPadTwo where
  lines := ⟨by decide, by decide, by decide⟩
  tab := by
    fin_cases hm <;> exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  nonneg := by fin_cases hm <;> decide
  phot := by fin_cases hm <;> decide
  only := by fin_cases hm <;> decide
  par a s i := by
    rw [append_two_three, append_three_three]
    simp only [extCt, compl_two, Finset.sum_singleton, sum_five, phLine_two]
    fin_cases i <;> simp [extT, ctPadTwo]
  out a s i hi := by
    rw [append_three_three]
    fin_cases i <;> first | exact absurd (by decide) hi | simp [extT]
  wt a s := by
    have h : ∀ m ∈ [(1 : ℤ), 2, 3], ∀ j : Fin 5, ctNu 1 [1, 1, 0, m, m, m]
        ((![0, 1, 3, 4, 5] : Fin 5 → Fin 9) j) - 1 =
          ![0, 0, m.toNat - 1, m.toNat - 1, m.toNat - 1] j := by decide
    have h' : ∀ m ∈ [(1 : ℤ), 2, 3], ∀ j : Fin 6, ([1, 1, 0, m, m, m].getD j.val 0 - 1).toNat =
        ![0, 0, 0, m.toNat - 1, m.toNat - 1, m.toNat - 1] j := by decide
    rw [append_two_three, append_three_three]
    simp only [h m hm, h' m hm]
    simp [Fin.prod_univ_succ]
  reg := by decide

theorem ctCase_twoB {m : ℤ} (hm : m ∈ [1, 2, 3]) :
    CtCase (l := 2) (q := 2) 7 {0, 1} ctLine2b ctExt2b [1, 1, 0, m + 1, m] ![0, 1, 3, 4]
      (Equiv.swap 5 6) {0, 1, 2, 3, 4, 5} ctPadTwo where
  lines := ⟨by decide, by decide, by decide⟩
  tab := by
    fin_cases hm <;> exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  nonneg := by fin_cases hm <;> decide
  phot := by fin_cases hm <;> decide
  only := by fin_cases hm <;> decide
  par a s i := by
    rw [append_two_two, append_three_two]
    simp only [extCt, compl_two, Finset.sum_singleton, sum_four, phLine_two]
    fin_cases i <;> simp [extT, ctPadTwo, Equiv.swap_apply_def]
  out a s i hi := by
    rw [append_three_two]
    fin_cases i <;> first | exact absurd (by decide) hi | simp [extT]
  wt a s := by
    have h : ∀ m ∈ [(1 : ℤ), 2, 3], ∀ j : Fin 4, ctNu (Equiv.swap 5 6) [1, 1, 0, m + 1, m]
        ((![0, 1, 3, 4] : Fin 4 → Fin 9) j) - 1 = ![0, 0, m.toNat, m.toNat - 1] j := by decide
    have h' : ∀ m ∈ [(1 : ℤ), 2, 3], ∀ j : Fin 5, ([1, 1, 0, m + 1, m].getD j.val 0 - 1).toNat =
        ![0, 0, 0, m.toNat, m.toNat - 1] j := by decide
    rw [append_two_two, append_three_two]
    simp only [h m hm, h' m hm]
    simp [Fin.prod_univ_succ]
  reg := by decide

theorem ctCase_one {m : ℤ} (hm : m ∈ [1, 2, 3, 4]) :
    CtCase (l := 1) (q := 1) 0 {0} ctLine1 ctExt1 [1, 0, 0, m] ![0, 3] 1 {0, 1, 2, 3}
      ctPadOne where
  lines := ⟨by decide, by decide, by decide⟩
  tab := by
    fin_cases hm <;> exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  nonneg := by fin_cases hm <;> decide
  phot := by fin_cases hm <;> decide
  only := by fin_cases hm <;> decide
  par a s i := by
    rw [append_one_one, append_three_one]
    simp only [extCt, compl_one, Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide), sum_two,
      phLine_one, phLine_two]
    fin_cases i <;> simp [extT, ctPadOne]
  out a s i hi := by
    rw [append_three_one]
    fin_cases i <;> first | exact absurd (by decide) hi | simp [extT]
  wt a s := by
    have h : ∀ m ∈ [(1 : ℤ), 2, 3, 4], ∀ j : Fin 2, ctNu 1 [1, 0, 0, m]
        ((![0, 3] : Fin 2 → Fin 9) j) - 1 = ![0, m.toNat - 1] j := by decide
    have h' : ∀ m ∈ [(1 : ℤ), 2, 3, 4], ∀ j : Fin 4, ([1, 0, 0, m].getD j.val 0 - 1).toNat =
        ![0, 0, 0, m.toNat - 1] j := by decide
    rw [append_one_one, append_three_one]
    simp only [h m hm, h' m hm]
    simp [Fin.prod_univ_succ]
  reg := by decide

/-! ### The labels -/

theorem ctOk_twoA : ∀ x ∈ [((1 : ℤ), f2aS0Target ++ ctF2aS0Rem), (2, f2aV0tTarget ++ ctF2aV0tRem),
    (2, f2aV0pTarget ++ ctF2aV0pRem), (3, f2aV1pTarget ++ ctF2aV1pRem)],
      (ctPad2 x.2).all (ctOk {0, 1, 2, 3, 4, 5} [1, 1, 0, x.1, x.1, x.1]) = true := by
  decide +kernel

theorem ctOk_twoB : ∀ x ∈ [((1 : ℤ), f2bS0Target ++ F2bBare.s0Completion),
    (2, f2bV0tTarget ++ F2bBare.v0tCompletion), (2, f2bV0pTarget ++ ctF2bV0pRem),
    (3, f2bV1pTarget ++ ctF2bV1pRem)],
      (ctPad2 x.2).all (ctOk {0, 1, 2, 3, 4, 5} [1, 1, 0, x.1 + 1, x.1]) = true := by
  decide +kernel

theorem ctOk_one : ∀ x ∈ [((1 : ℤ), f1aS0Target ++ ctF1aS0Rem), (2, f1aS1Target),
    (2, f1aV0tTarget ++ ctF1aV0tRem), (3, f1aV1tTarget), (2, f1aV0pTarget ++ ctF1aV0pRem),
    (3, f1aV1pTarget), (4, f1aV2pTarget)],
      (ctPad1 x.2).all (ctOk {0, 1, 2, 3} [1, 0, 0, x.1]) = true := by
  decide +kernel

end QED.ChainProof.SetEThree

end
