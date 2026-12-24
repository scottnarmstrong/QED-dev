/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceCheckMain
public import QED.ThreeLoopE.SetETraceRemainderHIJ
public import QED.ThreeLoopE.SetECertF3iData1
public import QED.ThreeLoopE.SetETraceF3iData0
public import QED.ThreeLoopE.SetETraceF3iData1
import QED.ThreeLoopE.SetETraceF3iJobs0
import QED.ThreeLoopE.SetETraceF3iJobs1
import QED.ThreeLoopE.SetETraceF3iJobs2
import QED.ThreeLoopE.SetETraceF3iJobs3
import QED.ThreeLoopE.SetETraceF3iJobs4
import Mathlib.Tactic.FinCases

/-!
# The four-dimensional trace identity of the family f3i

The sum over the five insertions of the projected numerator over its denominator is `1/48` of the
certificate target `f3iTarget` plus the scaleless terms `f3iScalelessRemainder`, both at `d = 4`.
The proof evaluates the traces in the kernel (`QED/ThreeLoopE/SetETraceCheckMain.lean`).
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector

/-- The claimed polynomials, by insertion and job. The job of the insertion segment is absent. -/
@[expose] def f3iQ (j p : ℕ) : List ℕ :=
  getDA [] (getDA [] [
    [f3iQ_0_0, f3iQ_0_1, [], f3iQ_0_3, f3iQ_0_4, f3iQ_0_5, f3iQ_0_6],
    [f3iQ_1_0, f3iQ_1_1, f3iQ_1_2, [], f3iQ_1_4, f3iQ_1_5, f3iQ_1_6],
    [f3iQ_2_0, f3iQ_2_1, f3iQ_2_2, f3iQ_2_3, [], f3iQ_2_5, f3iQ_2_6],
    [f3iQ_3_0, f3iQ_3_1, f3iQ_3_2, f3iQ_3_3, f3iQ_3_4, [], f3iQ_3_6],
    [f3iQ_4_0, f3iQ_4_1, f3iQ_4_2, f3iQ_4_3, f3iQ_4_4, f3iQ_4_5, []]] j) p

theorem f3iKin_ok : f3iKin.ok 8 = true := by decide +kernel

theorem f3iFinal_ok : finalCheck 8 f3iQ
    (rApp SetECert.f3iTarget f3iScalelessRemainder) = true := by
  decide +kernel

/-- **The trace identity of f3i at `d = 4`.** -/
theorem f3i_trace_identity (k₁ k₂ k₃ : Fin 4 → ℂ) (hD : ∀ i, seTraceDen 8 k₁ k₂ k₃ i ≠ 0) :
    ∑ j : Fin 5, seCovNumerator 8 j k₁ k₂ k₃ / seCovDenominator 8 j k₁ k₂ k₃ =
      1 / 48 * (LinComb.eval (seTraceEvalKiraLabel (seTraceDen 8 k₁ k₂ k₃)) 4 SetECert.f3iTarget +
        LinComb.eval (seTraceEvalKiraLabel (seTraceDen 8 k₁ k₂ k₃)) 4
          f3iScalelessRemainder) := by
  rw [trace_identity 8 k₁ k₂ k₃ f3iKin_ok f3iQ _ ?_ ?_ ?_ f3iFinal_ok hD, eval_rApp]
  · intro j
    fin_cases j
    exacts [f3iCheck_0_0, f3iCheck_1_0, f3iCheck_2_0, f3iCheck_3_0, f3iCheck_4_0]
  · intro j
    fin_cases j
    exacts [f3iCheck_0_1, f3iCheck_1_1, f3iCheck_2_1, f3iCheck_3_1, f3iCheck_4_1]
  · intro j s hs
    fin_cases j <;> fin_cases s
    · exact absurd rfl hs
    · exact f3iCheck_0_3
    · exact f3iCheck_0_4
    · exact f3iCheck_0_5
    · exact f3iCheck_0_6
    · exact f3iCheck_1_2
    · exact absurd rfl hs
    · exact f3iCheck_1_4
    · exact f3iCheck_1_5
    · exact f3iCheck_1_6
    · exact f3iCheck_2_2
    · exact f3iCheck_2_3
    · exact absurd rfl hs
    · exact f3iCheck_2_5
    · exact f3iCheck_2_6
    · exact f3iCheck_3_2
    · exact f3iCheck_3_3
    · exact f3iCheck_3_4
    · exact absurd rfl hs
    · exact f3iCheck_3_6
    · exact f3iCheck_4_2
    · exact f3iCheck_4_3
    · exact f3iCheck_4_4
    · exact f3iCheck_4_5
    · exact absurd rfl hs

end QED.ThreeLoopE.SetETrace
