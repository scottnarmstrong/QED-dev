/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEPCFact
public import QED.ThreeLoopE.SetEF3dChkDefs
import QED.ThreeLoopE.SetEF3dChk12
import Mathlib.Tactic.FinCases

/-!
# The facts about the numerator of f3d

`dNum` is the Gaussian mean of an integrand (`dNum_eq_gE`), and the mean preserves the weights of
the loop momenta. The kernel checks on the integrand therefore give the eleven degree bounds
`dFacts` for `dNum` (`dNum_facts`) and the bound `6` for the number of covariances (`dNum_cDeg`).
-/

public section

namespace QED.ThreeLoopE.SetEF3d

open MvPolynomial SetEGauss SetEPC

/-- The unit matrix. -/
@[expose] def dOne : Fin 3 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- **The degree bounds of the numerator of f3d.** The upper bounds are along `k₃`, `k₂ - k₃`,
`k₁`, `k₁ - k₃`, `k₁ - k₂` and for the two-loop blocks `P`, `Q`; the lower bounds are at `k₁ = 0`,
`k₂ = 0`, `k₁ = k₂ = 0` and at small loop momenta. -/
@[expose] def dFacts : List PFact :=
  [⟨dOne, ![0, 0, 1], true, 6⟩, ⟨dDir23, ![0, 0, 1], true, 7⟩, ⟨dOne, ![1, 0, 0], true, 9⟩,
    ⟨dDir13, ![0, 0, 1], true, 11⟩, ⟨dDir12, ![0, 0, 1], true, 11⟩,
    ⟨dOne, ![0, 1, 1], true, 12⟩, ⟨dOne, ![1, 0, 1], true, 12⟩, ⟨dOne, ![1, 0, 0], false, 1⟩,
    ⟨dOne, ![0, 1, 0], false, 1⟩, ⟨dOne, ![1, 1, 0], false, 3⟩, ⟨dOne, ![1, 1, 1], false, 5⟩]

/-- **The numerator is the Gaussian mean of the integrand.** -/
theorem dNum_eq_gE : dNum = gE (gScal dLine dExt dLiftSign (gPow dNuL) dLabels) := by
  rw [gE_gScal]; rfl

theorem gAct_dOne : gAct dLine dOne = dLine := by decide

/-- **The degree bounds hold.** -/
theorem dNum_facts : ∀ f ∈ dFacts, f.Holds dNum := by
  have h8 : ∀ a b c : ℕ, a < 8 → b < 8 → c < 8 → ∀ i, (![a, b, c] : Fin 3 → ℕ) i < 8 :=
    fun a b c ha hb hc i => by fin_cases i <;> assumption
  have h0 : ∀ i, (![0, 0, 1] : Fin 3 → ℕ) i < 8 := h8 0 0 1 (by simp) (by simp) (by simp)
  have e := gAct_dOne
  rw [dNum_eq_gE]
  simp only [dFacts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact PFact.holds_of_eBound h0 (by rw [e]; exact chkCapA)
  · exact PFact.holds_of_eBound h0 chkCap23
  · exact PFact.holds_of_eBound (h8 1 0 0 (by simp) (by simp) (by simp)) (by rw [e]; exact chkCap1)
  · exact PFact.holds_of_eBound h0 chkCap13
  · exact PFact.holds_of_eBound h0 chkCap12
  · exact PFact.holds_of_eBound (h8 0 1 1 (by simp) (by simp) (by simp)) (by rw [e]; exact chkCapP)
  · exact PFact.holds_of_eBound (h8 1 0 1 (by simp) (by simp) (by simp)) (by rw [e]; exact chkCapQ)
  · exact PFact.holds_of_eBound (h8 1 0 0 (by simp) (by simp) (by simp)) (by rw [e]; exact chkOrd1)
  · exact PFact.holds_of_eBound (h8 0 1 0 (by simp) (by simp) (by simp)) (by rw [e]; exact chkOrd2)
  · exact PFact.holds_of_eBound (h8 1 1 0 (by simp) (by simp) (by simp))
      (by rw [e]; exact chkOrd12)
  · exact PFact.holds_of_eBound (h8 1 1 1 (by simp) (by simp) (by simp)) (by rw [e]; exact chkOrd)

/-- **At most six covariances.** -/
theorem dNum_cDeg : ∀ m ∈ dNum.support, Finsupp.weight pCW m ≤ 6 := by
  rw [dNum_eq_gE]; exact cDeg_of_eSeven chkSeven

end QED.ThreeLoopE.SetEF3d
