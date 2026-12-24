/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceCheckMain
public import QED.ThreeLoopE.SetETraceRemainderDEFG
public import QED.ThreeLoopE.SetECertF3f
public import QED.ThreeLoopE.SetETraceF3fData0
public import QED.ThreeLoopE.SetETraceF3fData1
import QED.ThreeLoopE.SetETraceF3fJobs0
import QED.ThreeLoopE.SetETraceF3fJobs1
import QED.ThreeLoopE.SetETraceF3fJobs2
import QED.ThreeLoopE.SetETraceF3fJobs3
import QED.ThreeLoopE.SetETraceF3fJobs4
import Mathlib.Tactic.FinCases

/-!
# The four-dimensional trace identity of the family f3f

The sum over the five insertions of the projected numerator over its denominator is `1/48` of the
certificate target `f3fTarget` plus the scaleless terms `f3fScalelessRemainder`, both at `d = 4`.
The proof evaluates the traces in the kernel (`QED/ThreeLoopE/SetETraceCheckMain.lean`).
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector

/-- The claimed polynomials, by insertion and job. The job of the insertion segment is absent. -/
@[expose] def f3fQ (j p : ℕ) : List ℕ :=
  getDA [] (getDA [] [
    [f3fQ_0_0, f3fQ_0_1, [], f3fQ_0_3, f3fQ_0_4, f3fQ_0_5, f3fQ_0_6],
    [f3fQ_1_0, f3fQ_1_1, f3fQ_1_2, [], f3fQ_1_4, f3fQ_1_5, f3fQ_1_6],
    [f3fQ_2_0, f3fQ_2_1, f3fQ_2_2, f3fQ_2_3, [], f3fQ_2_5, f3fQ_2_6],
    [f3fQ_3_0, f3fQ_3_1, f3fQ_3_2, f3fQ_3_3, f3fQ_3_4, [], f3fQ_3_6],
    [f3fQ_4_0, f3fQ_4_1, f3fQ_4_2, f3fQ_4_3, f3fQ_4_4, f3fQ_4_5, []]] j) p

theorem f3fKin_ok : f3fKin.ok 5 = true := by decide +kernel

theorem f3fFinal_ok : finalCheck 5 f3fQ
    (rApp SetECert.f3fTarget f3fScalelessRemainder) = true := by
  decide +kernel

/-- **The trace identity of f3f at `d = 4`.** -/
theorem f3f_trace_identity (k₁ k₂ k₃ : Fin 4 → ℂ)
    (hD : ∀ i, seTraceDen 5 k₁ k₂ k₃ i ≠ 0) :
    ∑ j : Fin 5, seCovNumerator 5 j k₁ k₂ k₃ / seCovDenominator 5 j k₁ k₂ k₃ =
      1 / 48 * (LinComb.eval (seTraceEvalKiraLabel (seTraceDen 5 k₁ k₂ k₃)) 4
          SetECert.f3fTarget +
        LinComb.eval (seTraceEvalKiraLabel (seTraceDen 5 k₁ k₂ k₃)) 4
          f3fScalelessRemainder) := by
  rw [trace_identity 5 k₁ k₂ k₃ f3fKin_ok f3fQ _ ?_ ?_ ?_ f3fFinal_ok hD, eval_rApp]
  · intro j
    fin_cases j
    exacts [f3fCheck_0_0, f3fCheck_1_0, f3fCheck_2_0, f3fCheck_3_0, f3fCheck_4_0]
  · intro j
    fin_cases j
    exacts [f3fCheck_0_1, f3fCheck_1_1, f3fCheck_2_1, f3fCheck_3_1, f3fCheck_4_1]
  · intro j s hs
    fin_cases j <;> fin_cases s
    · exact absurd rfl hs
    · exact f3fCheck_0_3
    · exact f3fCheck_0_4
    · exact f3fCheck_0_5
    · exact f3fCheck_0_6
    · exact f3fCheck_1_2
    · exact absurd rfl hs
    · exact f3fCheck_1_4
    · exact f3fCheck_1_5
    · exact f3fCheck_1_6
    · exact f3fCheck_2_2
    · exact f3fCheck_2_3
    · exact absurd rfl hs
    · exact f3fCheck_2_5
    · exact f3fCheck_2_6
    · exact f3fCheck_3_2
    · exact f3fCheck_3_3
    · exact f3fCheck_3_4
    · exact absurd rfl hs
    · exact f3fCheck_3_6
    · exact f3fCheck_4_2
    · exact f3fCheck_4_3
    · exact f3fCheck_4_4
    · exact f3fCheck_4_5
    · exact absurd rfl hs

end QED.ThreeLoopE.SetETrace
