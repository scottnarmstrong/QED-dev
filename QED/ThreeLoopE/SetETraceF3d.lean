/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceCheckMain
public import QED.ThreeLoopE.SetETraceRemainderDEFG
public import QED.ThreeLoopE.SetECertF3dData3
public import QED.ThreeLoopE.SetETraceF3dData0
public import QED.ThreeLoopE.SetETraceF3dData1
import QED.ThreeLoopE.SetETraceF3dJobs0
import QED.ThreeLoopE.SetETraceF3dJobs1
import QED.ThreeLoopE.SetETraceF3dJobs2
import QED.ThreeLoopE.SetETraceF3dJobs3
import QED.ThreeLoopE.SetETraceF3dJobs4
import Mathlib.Tactic.FinCases

/-!
# The four-dimensional trace identity of the family f3d

The sum over the five insertions of the projected numerator over its denominator is `1/48` of the
certificate target `f3dTarget` plus the scaleless terms `f3dScalelessRemainder`, both at `d = 4`.
The proof evaluates the traces in the kernel (`QED/ThreeLoopE/SetETraceCheckMain.lean`).
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector

/-- The claimed polynomials, by insertion and job. The job of the insertion segment is absent. -/
@[expose] def f3dQ (j p : ℕ) : List ℕ :=
  getDA [] (getDA [] [
    [f3dQ_0_0, f3dQ_0_1, [], f3dQ_0_3, f3dQ_0_4, f3dQ_0_5, f3dQ_0_6],
    [f3dQ_1_0, f3dQ_1_1, f3dQ_1_2, [], f3dQ_1_4, f3dQ_1_5, f3dQ_1_6],
    [f3dQ_2_0, f3dQ_2_1, f3dQ_2_2, f3dQ_2_3, [], f3dQ_2_5, f3dQ_2_6],
    [f3dQ_3_0, f3dQ_3_1, f3dQ_3_2, f3dQ_3_3, f3dQ_3_4, [], f3dQ_3_6],
    [f3dQ_4_0, f3dQ_4_1, f3dQ_4_2, f3dQ_4_3, f3dQ_4_4, f3dQ_4_5, []]] j) p

theorem f3dKin_ok : f3dKin.ok 3 = true := by decide +kernel

theorem f3dFinal_ok : finalCheck 3 f3dQ
    (rApp SetECert.f3dTarget f3dScalelessRemainder) = true := by
  decide +kernel

/-- **The trace identity of f3d at `d = 4`.** -/
theorem f3d_trace_identity (k₁ k₂ k₃ : Fin 4 → ℂ)
    (hD : ∀ i, seTraceDen 3 k₁ k₂ k₃ i ≠ 0) :
    ∑ j : Fin 5, seCovNumerator 3 j k₁ k₂ k₃ / seCovDenominator 3 j k₁ k₂ k₃ =
      1 / 48 * (LinComb.eval (seTraceEvalKiraLabel (seTraceDen 3 k₁ k₂ k₃)) 4
          SetECert.f3dTarget +
        LinComb.eval (seTraceEvalKiraLabel (seTraceDen 3 k₁ k₂ k₃)) 4
          f3dScalelessRemainder) := by
  rw [trace_identity 3 k₁ k₂ k₃ f3dKin_ok f3dQ _ ?_ ?_ ?_ f3dFinal_ok hD, eval_rApp]
  · intro j
    fin_cases j
    exacts [f3dCheck_0_0, f3dCheck_1_0, f3dCheck_2_0, f3dCheck_3_0, f3dCheck_4_0]
  · intro j
    fin_cases j
    exacts [f3dCheck_0_1, f3dCheck_1_1, f3dCheck_2_1, f3dCheck_3_1, f3dCheck_4_1]
  · intro j s hs
    fin_cases j <;> fin_cases s
    · exact absurd rfl hs
    · exact f3dCheck_0_3
    · exact f3dCheck_0_4
    · exact f3dCheck_0_5
    · exact f3dCheck_0_6
    · exact f3dCheck_1_2
    · exact absurd rfl hs
    · exact f3dCheck_1_4
    · exact f3dCheck_1_5
    · exact f3dCheck_1_6
    · exact f3dCheck_2_2
    · exact f3dCheck_2_3
    · exact absurd rfl hs
    · exact f3dCheck_2_5
    · exact f3dCheck_2_6
    · exact f3dCheck_3_2
    · exact f3dCheck_3_3
    · exact f3dCheck_3_4
    · exact absurd rfl hs
    · exact f3dCheck_3_6
    · exact f3dCheck_4_2
    · exact f3dCheck_4_3
    · exact f3dCheck_4_4
    · exact f3dCheck_4_5
    · exact absurd rfl hs

end QED.ThreeLoopE.SetETrace
