/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceCheckMain
public import QED.ThreeLoopE.SetETraceRemainderABC
public import QED.ThreeLoopE.SetECertF3bData1
public import QED.ThreeLoopE.SetETraceF3bData0
public import QED.ThreeLoopE.SetETraceF3bData1
import QED.ThreeLoopE.SetETraceF3bJobs0
import QED.ThreeLoopE.SetETraceF3bJobs1
import QED.ThreeLoopE.SetETraceF3bJobs2
import QED.ThreeLoopE.SetETraceF3bJobs3
import QED.ThreeLoopE.SetETraceF3bJobs4
import Mathlib.Tactic.FinCases

/-!
# The four-dimensional trace identity of the family f3b

The sum over the five insertions of the projected numerator over its denominator is `1/48` of the
certificate target `f3bTarget` plus the scaleless terms `f3bScalelessRemainder`, both at `d = 4`.
The proof evaluates the traces in the kernel (`QED/ThreeLoopE/SetETraceCheckMain.lean`).
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector

/-- The claimed polynomials, by insertion and job. The job of the insertion segment is absent. -/
@[expose] def f3bQ (j p : ℕ) : List ℕ :=
  getDA [] (getDA [] [
    [f3bQ_0_0, f3bQ_0_1, [], f3bQ_0_3, f3bQ_0_4, f3bQ_0_5, f3bQ_0_6],
    [f3bQ_1_0, f3bQ_1_1, f3bQ_1_2, [], f3bQ_1_4, f3bQ_1_5, f3bQ_1_6],
    [f3bQ_2_0, f3bQ_2_1, f3bQ_2_2, f3bQ_2_3, [], f3bQ_2_5, f3bQ_2_6],
    [f3bQ_3_0, f3bQ_3_1, f3bQ_3_2, f3bQ_3_3, f3bQ_3_4, [], f3bQ_3_6],
    [f3bQ_4_0, f3bQ_4_1, f3bQ_4_2, f3bQ_4_3, f3bQ_4_4, f3bQ_4_5, []]] j) p

theorem f3bKin_ok : f3bKin.ok 1 = true := by decide +kernel

theorem f3bFinal_ok : finalCheck 1 f3bQ
    (rApp SetECert.f3bTarget f3bScalelessRemainder) = true := by
  decide +kernel

/-- **The trace identity of f3b at `d = 4`.** -/
theorem f3b_trace_identity (k₁ k₂ k₃ : Fin 4 → ℂ) (hD : ∀ i, seTraceDen 1 k₁ k₂ k₃ i ≠ 0) :
    ∑ j : Fin 5, seCovNumerator 1 j k₁ k₂ k₃ / seCovDenominator 1 j k₁ k₂ k₃ =
      1 / 48 * (LinComb.eval (seTraceEvalKiraLabel (seTraceDen 1 k₁ k₂ k₃)) 4 SetECert.f3bTarget +
        LinComb.eval (seTraceEvalKiraLabel (seTraceDen 1 k₁ k₂ k₃)) 4
          f3bScalelessRemainder) := by
  rw [trace_identity 1 k₁ k₂ k₃ f3bKin_ok f3bQ _ ?_ ?_ ?_ f3bFinal_ok hD, eval_rApp]
  · intro j
    fin_cases j
    exacts [f3bCheck_0_0, f3bCheck_1_0, f3bCheck_2_0, f3bCheck_3_0, f3bCheck_4_0]
  · intro j
    fin_cases j
    exacts [f3bCheck_0_1, f3bCheck_1_1, f3bCheck_2_1, f3bCheck_3_1, f3bCheck_4_1]
  · intro j s hs
    fin_cases j <;> fin_cases s
    · exact absurd rfl hs
    · exact f3bCheck_0_3
    · exact f3bCheck_0_4
    · exact f3bCheck_0_5
    · exact f3bCheck_0_6
    · exact f3bCheck_1_2
    · exact absurd rfl hs
    · exact f3bCheck_1_4
    · exact f3bCheck_1_5
    · exact f3bCheck_1_6
    · exact f3bCheck_2_2
    · exact f3bCheck_2_3
    · exact absurd rfl hs
    · exact f3bCheck_2_5
    · exact f3bCheck_2_6
    · exact f3bCheck_3_2
    · exact f3bCheck_3_3
    · exact f3bCheck_3_4
    · exact absurd rfl hs
    · exact f3bCheck_3_6
    · exact f3bCheck_4_2
    · exact f3bCheck_4_3
    · exact f3bCheck_4_4
    · exact f3bCheck_4_5
    · exact absurd rfl hs

end QED.ThreeLoopE.SetETrace
