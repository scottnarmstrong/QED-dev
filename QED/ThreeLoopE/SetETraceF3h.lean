/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceCheckMain
public import QED.ThreeLoopE.SetETraceRemainderHIJ
public import QED.ThreeLoopE.SetECertF3hData0
public import QED.ThreeLoopE.SetETraceF3hData0
public import QED.ThreeLoopE.SetETraceF3hData1
import QED.ThreeLoopE.SetETraceF3hJobs0
import QED.ThreeLoopE.SetETraceF3hJobs1
import QED.ThreeLoopE.SetETraceF3hJobs2
import QED.ThreeLoopE.SetETraceF3hJobs3
import QED.ThreeLoopE.SetETraceF3hJobs4
import Mathlib.Tactic.FinCases

/-!
# The four-dimensional trace identity of the family f3h

The sum over the five insertions of the projected numerator over its denominator is `1/48` of the
certificate target `f3hTarget` plus the scaleless terms `f3hScalelessRemainder`, both at `d = 4`.
The proof evaluates the traces in the kernel (`QED/ThreeLoopE/SetETraceCheckMain.lean`).
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector

/-- The claimed polynomials, by insertion and job. The job of the insertion segment is absent. -/
@[expose] def f3hQ (j p : ℕ) : List ℕ :=
  getDA [] (getDA [] [
    [f3hQ_0_0, f3hQ_0_1, [], f3hQ_0_3, f3hQ_0_4, f3hQ_0_5, f3hQ_0_6],
    [f3hQ_1_0, f3hQ_1_1, f3hQ_1_2, [], f3hQ_1_4, f3hQ_1_5, f3hQ_1_6],
    [f3hQ_2_0, f3hQ_2_1, f3hQ_2_2, f3hQ_2_3, [], f3hQ_2_5, f3hQ_2_6],
    [f3hQ_3_0, f3hQ_3_1, f3hQ_3_2, f3hQ_3_3, f3hQ_3_4, [], f3hQ_3_6],
    [f3hQ_4_0, f3hQ_4_1, f3hQ_4_2, f3hQ_4_3, f3hQ_4_4, f3hQ_4_5, []]] j) p

theorem f3hKin_ok : f3hKin.ok 7 = true := by decide +kernel

theorem f3hFinal_ok : finalCheck 7 f3hQ
    (rApp SetECert.f3hTarget f3hScalelessRemainder) = true := by
  decide +kernel

/-- **The trace identity of f3h at `d = 4`.** -/
theorem f3h_trace_identity (k₁ k₂ k₃ : Fin 4 → ℂ) (hD : ∀ i, seTraceDen 7 k₁ k₂ k₃ i ≠ 0) :
    ∑ j : Fin 5, seCovNumerator 7 j k₁ k₂ k₃ / seCovDenominator 7 j k₁ k₂ k₃ =
      1 / 48 * (LinComb.eval (seTraceEvalKiraLabel (seTraceDen 7 k₁ k₂ k₃)) 4 SetECert.f3hTarget +
        LinComb.eval (seTraceEvalKiraLabel (seTraceDen 7 k₁ k₂ k₃)) 4
          f3hScalelessRemainder) := by
  rw [trace_identity 7 k₁ k₂ k₃ f3hKin_ok f3hQ _ ?_ ?_ ?_ f3hFinal_ok hD, eval_rApp]
  · intro j
    fin_cases j
    exacts [f3hCheck_0_0, f3hCheck_1_0, f3hCheck_2_0, f3hCheck_3_0, f3hCheck_4_0]
  · intro j
    fin_cases j
    exacts [f3hCheck_0_1, f3hCheck_1_1, f3hCheck_2_1, f3hCheck_3_1, f3hCheck_4_1]
  · intro j s hs
    fin_cases j <;> fin_cases s
    · exact absurd rfl hs
    · exact f3hCheck_0_3
    · exact f3hCheck_0_4
    · exact f3hCheck_0_5
    · exact f3hCheck_0_6
    · exact f3hCheck_1_2
    · exact absurd rfl hs
    · exact f3hCheck_1_4
    · exact f3hCheck_1_5
    · exact f3hCheck_1_6
    · exact f3hCheck_2_2
    · exact f3hCheck_2_3
    · exact absurd rfl hs
    · exact f3hCheck_2_5
    · exact f3hCheck_2_6
    · exact f3hCheck_3_2
    · exact f3hCheck_3_3
    · exact f3hCheck_3_4
    · exact absurd rfl hs
    · exact f3hCheck_3_6
    · exact f3hCheck_4_2
    · exact f3hCheck_4_3
    · exact f3hCheck_4_4
    · exact f3hCheck_4_5
    · exact absurd rfl hs

end QED.ThreeLoopE.SetETrace
