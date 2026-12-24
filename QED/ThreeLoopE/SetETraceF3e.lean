/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceCheckMain
public import QED.ThreeLoopE.SetETraceRemainderDEFG
public import QED.ThreeLoopE.SetECertF3e
public import QED.ThreeLoopE.SetETraceF3eData0
public import QED.ThreeLoopE.SetETraceF3eData1
import QED.ThreeLoopE.SetETraceF3eJobs0
import QED.ThreeLoopE.SetETraceF3eJobs1
import QED.ThreeLoopE.SetETraceF3eJobs2
import QED.ThreeLoopE.SetETraceF3eJobs3
import QED.ThreeLoopE.SetETraceF3eJobs4
import Mathlib.Tactic.FinCases

/-!
# The four-dimensional trace identity of the family f3e

The sum over the five insertions of the projected numerator over its denominator is `1/48` of the
certificate target `f3eTarget` plus the scaleless terms `f3eScalelessRemainder`, both at `d = 4`.
The proof evaluates the traces in the kernel (`QED/ThreeLoopE/SetETraceCheckMain.lean`).
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector

/-- The claimed polynomials, by insertion and job. The job of the insertion segment is absent. -/
@[expose] def f3eQ (j p : ℕ) : List ℕ :=
  getDA [] (getDA [] [
    [f3eQ_0_0, f3eQ_0_1, [], f3eQ_0_3, f3eQ_0_4, f3eQ_0_5, f3eQ_0_6],
    [f3eQ_1_0, f3eQ_1_1, f3eQ_1_2, [], f3eQ_1_4, f3eQ_1_5, f3eQ_1_6],
    [f3eQ_2_0, f3eQ_2_1, f3eQ_2_2, f3eQ_2_3, [], f3eQ_2_5, f3eQ_2_6],
    [f3eQ_3_0, f3eQ_3_1, f3eQ_3_2, f3eQ_3_3, f3eQ_3_4, [], f3eQ_3_6],
    [f3eQ_4_0, f3eQ_4_1, f3eQ_4_2, f3eQ_4_3, f3eQ_4_4, f3eQ_4_5, []]] j) p

theorem f3eKin_ok : f3eKin.ok 4 = true := by decide +kernel

theorem f3eFinal_ok : finalCheck 4 f3eQ
    (rApp SetECert.f3eTarget f3eScalelessRemainder) = true := by
  decide +kernel

/-- **The trace identity of f3e at `d = 4`.** -/
theorem f3e_trace_identity (k₁ k₂ k₃ : Fin 4 → ℂ) (hD : ∀ i, seTraceDen 4 k₁ k₂ k₃ i ≠ 0) :
    ∑ j : Fin 5, seCovNumerator 4 j k₁ k₂ k₃ / seCovDenominator 4 j k₁ k₂ k₃ =
      1 / 48 * (LinComb.eval (seTraceEvalKiraLabel (seTraceDen 4 k₁ k₂ k₃)) 4 SetECert.f3eTarget +
        LinComb.eval (seTraceEvalKiraLabel (seTraceDen 4 k₁ k₂ k₃)) 4
          f3eScalelessRemainder) := by
  rw [trace_identity 4 k₁ k₂ k₃ f3eKin_ok f3eQ _ ?_ ?_ ?_ f3eFinal_ok hD, eval_rApp]
  · intro j
    fin_cases j
    exacts [f3eCheck_0_0, f3eCheck_1_0, f3eCheck_2_0, f3eCheck_3_0, f3eCheck_4_0]
  · intro j
    fin_cases j
    exacts [f3eCheck_0_1, f3eCheck_1_1, f3eCheck_2_1, f3eCheck_3_1, f3eCheck_4_1]
  · intro j s hs
    fin_cases j <;> fin_cases s
    · exact absurd rfl hs
    · exact f3eCheck_0_3
    · exact f3eCheck_0_4
    · exact f3eCheck_0_5
    · exact f3eCheck_0_6
    · exact f3eCheck_1_2
    · exact absurd rfl hs
    · exact f3eCheck_1_4
    · exact f3eCheck_1_5
    · exact f3eCheck_1_6
    · exact f3eCheck_2_2
    · exact f3eCheck_2_3
    · exact absurd rfl hs
    · exact f3eCheck_2_5
    · exact f3eCheck_2_6
    · exact f3eCheck_3_2
    · exact f3eCheck_3_3
    · exact f3eCheck_3_4
    · exact absurd rfl hs
    · exact f3eCheck_3_6
    · exact f3eCheck_4_2
    · exact f3eCheck_4_3
    · exact f3eCheck_4_4
    · exact f3eCheck_4_5
    · exact absurd rfl hs

end QED.ThreeLoopE.SetETrace
