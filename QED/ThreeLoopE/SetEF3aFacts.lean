/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3aFam
import QED.ThreeLoopE.SetEF3aChk11
import QED.ThreeLoopE.SetEF3aChk12
import QED.ThreeLoopE.SetEF3aChk13
import QED.ThreeLoopE.SetEF3aChk14
import Mathlib.Tactic.FinCases

/-!
# The facts about the numerator of f3a

`aNum` is the Gaussian mean of an integrand (`aNum_eq_gE`), and the mean preserves the weights of
the loop momenta. The kernel checks on the integrand therefore give the thirteen degree bounds
`aFacts` for `aNum` (`aNum_facts`) and the bound `6` for the number of covariances (`aNum_cDeg`).
-/

public section

namespace QED.ThreeLoopE.SetEF3a

open MvPolynomial SetEGauss SetEPC

/-- **The numerator is the Gaussian mean of the integrand.** -/
theorem aNum_eq_gE : aNum = gE (gScal aLine aExt aLiftSign (gPow aNuLs) aLabels) := by
  have h : aLiftPow = gPow aNuLs := by
    funext t i
    have : aNuL i = aNuLs.getD i 0 := by revert i; decide
    rw [aLiftPow, gPow, this]
  rw [gE_gScal, ← h]; rfl

theorem gAct_aOne : gAct aLine aOne = aLine := by decide

/-- **The degree bounds hold.** -/
theorem aNum_facts : ∀ f ∈ aFacts, f.Holds aNum := by
  have hw : ∀ f ∈ aFacts, ∀ i, f.w i < 8 := by decide
  have e := gAct_aOne
  rw [aNum_eq_gE]
  simp only [aFacts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at hw ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact PFact.holds_of_eBound h1 (by rw [e]; exact chkCapA)
  · exact PFact.holds_of_eBound h2 (by rw [e]; exact chkCapB)
  · exact PFact.holds_of_eBound h3 (by rw [e]; exact chkCap2)
  · exact PFact.holds_of_eBound h4 chkCap23
  · exact PFact.holds_of_eBound h5 chkCap12
  · exact PFact.holds_of_eBound h6 (by rw [e]; exact chkCapP)
  · exact PFact.holds_of_eBound h7 (by rw [e]; exact chkCapQ)
  · exact PFact.holds_of_eBound h8 (by rw [e]; exact chkOrd1)
  · exact PFact.holds_of_eBound h9 (by rw [e]; exact chkOrd2)
  · exact PFact.holds_of_eBound h10 (by rw [e]; exact chkOrd3)
  · exact PFact.holds_of_eBound h11 (by rw [e]; exact chkOrd12)
  · exact PFact.holds_of_eBound h12 (by rw [e]; exact chkOrd23)
  · exact PFact.holds_of_eBound h13 (by rw [e]; exact chkOrd)

/-- **At most six covariances.** -/
theorem aNum_cDeg : ∀ m ∈ aNum.support, Finsupp.weight pCW m ≤ 6 := by
  rw [aNum_eq_gE]; exact cDeg_of_eSeven chkSeven

end QED.ThreeLoopE.SetEF3a
