/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceCheckMain
public import QED.ThreeLoopE.SetETraceRemainderABC
public import QED.ThreeLoopE.SetECertF3aData3
public import QED.ThreeLoopE.SetETraceF3aData0
public import QED.ThreeLoopE.SetETraceF3aData1
import QED.ThreeLoopE.SetETraceF3aJobs0
import QED.ThreeLoopE.SetETraceF3aJobs1
import QED.ThreeLoopE.SetETraceF3aJobs2
import QED.ThreeLoopE.SetETraceF3aJobs3
import QED.ThreeLoopE.SetETraceF3aJobs4
import Mathlib.Tactic.FinCases

/-!
# The four-dimensional trace identity of the family f3a

The sum over the five insertions of the projected numerator over its denominator is `1/48` of the
certificate target `f3aTarget` plus the scaleless terms `f3aScalelessRemainder`, both at `d = 4`.
The proof evaluates the traces in the kernel (`QED/ThreeLoopE/SetETraceCheckMain.lean`).
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector

/-- The claimed polynomials, by insertion and job. The job of the insertion segment is absent. -/
@[expose] def f3aQ (j p : ℕ) : List ℕ :=
  getDA [] (getDA [] [
    [f3aQ_0_0, f3aQ_0_1, [], f3aQ_0_3, f3aQ_0_4, f3aQ_0_5, f3aQ_0_6],
    [f3aQ_1_0, f3aQ_1_1, f3aQ_1_2, [], f3aQ_1_4, f3aQ_1_5, f3aQ_1_6],
    [f3aQ_2_0, f3aQ_2_1, f3aQ_2_2, f3aQ_2_3, [], f3aQ_2_5, f3aQ_2_6],
    [f3aQ_3_0, f3aQ_3_1, f3aQ_3_2, f3aQ_3_3, f3aQ_3_4, [], f3aQ_3_6],
    [f3aQ_4_0, f3aQ_4_1, f3aQ_4_2, f3aQ_4_3, f3aQ_4_4, f3aQ_4_5, []]] j) p

theorem f3aKin_ok : f3aKin.ok 0 = true := by decide +kernel

theorem f3aFinal_ok : finalCheck 0 f3aQ
    (rApp SetECert.f3aTarget f3aScalelessRemainder) = true := by
  decide +kernel

/-- **The trace identity of f3a at `d = 4`.** -/
theorem f3a_trace_identity (k₁ k₂ k₃ : Fin 4 → ℂ)
    (hD : ∀ i, seTraceDen 0 k₁ k₂ k₃ i ≠ 0) :
    ∑ j : Fin 5, seCovNumerator 0 j k₁ k₂ k₃ / seCovDenominator 0 j k₁ k₂ k₃ =
      1 / 48 * (LinComb.eval (seTraceEvalKiraLabel (seTraceDen 0 k₁ k₂ k₃)) 4
          SetECert.f3aTarget +
        LinComb.eval (seTraceEvalKiraLabel (seTraceDen 0 k₁ k₂ k₃)) 4
          f3aScalelessRemainder) := by
  rw [trace_identity 0 k₁ k₂ k₃ f3aKin_ok f3aQ _ ?_ ?_ ?_ f3aFinal_ok hD, eval_rApp]
  · intro j
    fin_cases j
    exacts [f3aCheck_0_0, f3aCheck_1_0, f3aCheck_2_0, f3aCheck_3_0, f3aCheck_4_0]
  · intro j
    fin_cases j
    exacts [f3aCheck_0_1, f3aCheck_1_1, f3aCheck_2_1, f3aCheck_3_1, f3aCheck_4_1]
  · intro j s hs
    fin_cases j <;> fin_cases s
    · exact absurd rfl hs
    · exact f3aCheck_0_3
    · exact f3aCheck_0_4
    · exact f3aCheck_0_5
    · exact f3aCheck_0_6
    · exact f3aCheck_1_2
    · exact absurd rfl hs
    · exact f3aCheck_1_4
    · exact f3aCheck_1_5
    · exact f3aCheck_1_6
    · exact f3aCheck_2_2
    · exact f3aCheck_2_3
    · exact absurd rfl hs
    · exact f3aCheck_2_5
    · exact f3aCheck_2_6
    · exact f3aCheck_3_2
    · exact f3aCheck_3_3
    · exact f3aCheck_3_4
    · exact absurd rfl hs
    · exact f3aCheck_3_6
    · exact f3aCheck_4_2
    · exact f3aCheck_4_3
    · exact f3aCheck_4_4
    · exact f3aCheck_4_5
    · exact absurd rfl hs

end QED.ThreeLoopE.SetETrace
