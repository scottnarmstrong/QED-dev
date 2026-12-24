/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceCheckMain
public import QED.ThreeLoopE.SetETraceRemainderDEFG
public import QED.ThreeLoopE.SetECertF3gData1
public import QED.ThreeLoopE.SetETraceF3gData0
public import QED.ThreeLoopE.SetETraceF3gData1
import QED.ThreeLoopE.SetETraceF3gJobs0
import QED.ThreeLoopE.SetETraceF3gJobs1
import QED.ThreeLoopE.SetETraceF3gJobs2
import QED.ThreeLoopE.SetETraceF3gJobs3
import QED.ThreeLoopE.SetETraceF3gJobs4
import Mathlib.Tactic.FinCases

/-!
# The four-dimensional trace identity of the family f3g

The sum over the five insertions of the projected numerator over its denominator is `1/48` of the
certificate target `f3gTarget` plus the scaleless terms `f3gScalelessRemainder`, both at `d = 4`.
The proof evaluates the traces in the kernel (`QED/ThreeLoopE/SetETraceCheckMain.lean`).
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector

/-- The claimed polynomials, by insertion and job. The job of the insertion segment is absent. -/
@[expose] def f3gQ (j p : ℕ) : List ℕ :=
  getDA [] (getDA [] [
    [f3gQ_0_0, f3gQ_0_1, [], f3gQ_0_3, f3gQ_0_4, f3gQ_0_5, f3gQ_0_6],
    [f3gQ_1_0, f3gQ_1_1, f3gQ_1_2, [], f3gQ_1_4, f3gQ_1_5, f3gQ_1_6],
    [f3gQ_2_0, f3gQ_2_1, f3gQ_2_2, f3gQ_2_3, [], f3gQ_2_5, f3gQ_2_6],
    [f3gQ_3_0, f3gQ_3_1, f3gQ_3_2, f3gQ_3_3, f3gQ_3_4, [], f3gQ_3_6],
    [f3gQ_4_0, f3gQ_4_1, f3gQ_4_2, f3gQ_4_3, f3gQ_4_4, f3gQ_4_5, []]] j) p

theorem f3gKin_ok : f3gKin.ok 6 = true := by decide +kernel

theorem f3gFinal_ok : finalCheck 6 f3gQ
    (rApp SetECert.f3gTarget f3gScalelessRemainder) = true := by
  decide +kernel

/-- **The trace identity of f3g at `d = 4`.** -/
theorem f3g_trace_identity (k₁ k₂ k₃ : Fin 4 → ℂ) (hD : ∀ i, seTraceDen 6 k₁ k₂ k₃ i ≠ 0) :
    ∑ j : Fin 5, seCovNumerator 6 j k₁ k₂ k₃ / seCovDenominator 6 j k₁ k₂ k₃ =
      1 / 48 * (LinComb.eval (seTraceEvalKiraLabel (seTraceDen 6 k₁ k₂ k₃)) 4 SetECert.f3gTarget +
        LinComb.eval (seTraceEvalKiraLabel (seTraceDen 6 k₁ k₂ k₃)) 4
          f3gScalelessRemainder) := by
  rw [trace_identity 6 k₁ k₂ k₃ f3gKin_ok f3gQ _ ?_ ?_ ?_ f3gFinal_ok hD, eval_rApp]
  · intro j
    fin_cases j
    exacts [f3gCheck_0_0, f3gCheck_1_0, f3gCheck_2_0, f3gCheck_3_0, f3gCheck_4_0]
  · intro j
    fin_cases j
    exacts [f3gCheck_0_1, f3gCheck_1_1, f3gCheck_2_1, f3gCheck_3_1, f3gCheck_4_1]
  · intro j s hs
    fin_cases j <;> fin_cases s
    · exact absurd rfl hs
    · exact f3gCheck_0_3
    · exact f3gCheck_0_4
    · exact f3gCheck_0_5
    · exact f3gCheck_0_6
    · exact f3gCheck_1_2
    · exact absurd rfl hs
    · exact f3gCheck_1_4
    · exact f3gCheck_1_5
    · exact f3gCheck_1_6
    · exact f3gCheck_2_2
    · exact f3gCheck_2_3
    · exact absurd rfl hs
    · exact f3gCheck_2_5
    · exact f3gCheck_2_6
    · exact f3gCheck_3_2
    · exact f3gCheck_3_3
    · exact f3gCheck_3_4
    · exact absurd rfl hs
    · exact f3gCheck_3_6
    · exact f3gCheck_4_2
    · exact f3gCheck_4_3
    · exact f3gCheck_4_4
    · exact f3gCheck_4_5
    · exact absurd rfl hs

end QED.ThreeLoopE.SetETrace
