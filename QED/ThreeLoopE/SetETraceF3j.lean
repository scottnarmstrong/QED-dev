/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceCheckMain
public import QED.ThreeLoopE.SetETraceRemainderHIJ
public import QED.ThreeLoopE.SetECertF3jData0
public import QED.ThreeLoopE.SetETraceF3jData0
public import QED.ThreeLoopE.SetETraceF3jData1
import QED.ThreeLoopE.SetETraceF3jJobs0
import QED.ThreeLoopE.SetETraceF3jJobs1
import QED.ThreeLoopE.SetETraceF3jJobs2
import QED.ThreeLoopE.SetETraceF3jJobs3
import QED.ThreeLoopE.SetETraceF3jJobs4
import Mathlib.Tactic.FinCases

/-!
# The four-dimensional trace identity of the family f3j

The sum over the five insertions of the projected numerator over its denominator is `1/48` of the
certificate target `f3jTarget` plus the scaleless terms `f3jScalelessRemainder`, both at `d = 4`.
The proof evaluates the traces in the kernel (`QED/ThreeLoopE/SetETraceCheckMain.lean`).
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector

/-- The claimed polynomials, by insertion and job. The job of the insertion segment is absent. -/
@[expose] def f3jQ (j p : ℕ) : List ℕ :=
  getDA [] (getDA [] [
    [f3jQ_0_0, f3jQ_0_1, [], f3jQ_0_3, f3jQ_0_4, f3jQ_0_5, f3jQ_0_6],
    [f3jQ_1_0, f3jQ_1_1, f3jQ_1_2, [], f3jQ_1_4, f3jQ_1_5, f3jQ_1_6],
    [f3jQ_2_0, f3jQ_2_1, f3jQ_2_2, f3jQ_2_3, [], f3jQ_2_5, f3jQ_2_6],
    [f3jQ_3_0, f3jQ_3_1, f3jQ_3_2, f3jQ_3_3, f3jQ_3_4, [], f3jQ_3_6],
    [f3jQ_4_0, f3jQ_4_1, f3jQ_4_2, f3jQ_4_3, f3jQ_4_4, f3jQ_4_5, []]] j) p

theorem f3jKin_ok : f3jKin.ok 9 = true := by decide +kernel

theorem f3jFinal_ok : finalCheck 9 f3jQ
    (rApp SetECert.f3jTarget f3jScalelessRemainder) = true := by
  decide +kernel

/-- **The trace identity of f3j at `d = 4`.** -/
theorem f3j_trace_identity (k₁ k₂ k₃ : Fin 4 → ℂ) (hD : ∀ i, seTraceDen 9 k₁ k₂ k₃ i ≠ 0) :
    ∑ j : Fin 5, seCovNumerator 9 j k₁ k₂ k₃ / seCovDenominator 9 j k₁ k₂ k₃ =
      1 / 48 * (LinComb.eval (seTraceEvalKiraLabel (seTraceDen 9 k₁ k₂ k₃)) 4 SetECert.f3jTarget +
        LinComb.eval (seTraceEvalKiraLabel (seTraceDen 9 k₁ k₂ k₃)) 4
          f3jScalelessRemainder) := by
  rw [trace_identity 9 k₁ k₂ k₃ f3jKin_ok f3jQ _ ?_ ?_ ?_ f3jFinal_ok hD, eval_rApp]
  · intro j
    fin_cases j
    exacts [f3jCheck_0_0, f3jCheck_1_0, f3jCheck_2_0, f3jCheck_3_0, f3jCheck_4_0]
  · intro j
    fin_cases j
    exacts [f3jCheck_0_1, f3jCheck_1_1, f3jCheck_2_1, f3jCheck_3_1, f3jCheck_4_1]
  · intro j s hs
    fin_cases j <;> fin_cases s
    · exact absurd rfl hs
    · exact f3jCheck_0_3
    · exact f3jCheck_0_4
    · exact f3jCheck_0_5
    · exact f3jCheck_0_6
    · exact f3jCheck_1_2
    · exact absurd rfl hs
    · exact f3jCheck_1_4
    · exact f3jCheck_1_5
    · exact f3jCheck_1_6
    · exact f3jCheck_2_2
    · exact f3jCheck_2_3
    · exact absurd rfl hs
    · exact f3jCheck_2_5
    · exact f3jCheck_2_6
    · exact f3jCheck_3_2
    · exact f3jCheck_3_3
    · exact f3jCheck_3_4
    · exact absurd rfl hs
    · exact f3jCheck_3_6
    · exact f3jCheck_4_2
    · exact f3jCheck_4_3
    · exact f3jCheck_4_4
    · exact f3jCheck_4_5
    · exact absurd rfl hs

end QED.ThreeLoopE.SetETrace
