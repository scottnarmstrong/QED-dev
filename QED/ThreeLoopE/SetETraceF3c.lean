/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceCheckMain
public import QED.ThreeLoopE.SetETraceRemainderABC
public import QED.ThreeLoopE.SetECertF3cTarget4
public import QED.ThreeLoopE.SetETraceF3cData0
public import QED.ThreeLoopE.SetETraceF3cData1
import QED.ThreeLoopE.SetETraceF3cJobs0
import QED.ThreeLoopE.SetETraceF3cJobs1
import QED.ThreeLoopE.SetETraceF3cJobs2
import QED.ThreeLoopE.SetETraceF3cJobs3
import QED.ThreeLoopE.SetETraceF3cJobs4
import Mathlib.Tactic.FinCases

/-!
# The four-dimensional trace identity of the family f3c

The sum over the five insertions of the projected numerator over its denominator is `1/48` of the
certificate target `f3cTarget` plus the scaleless terms `f3cScalelessRemainder`, both at `d = 4`.
The proof evaluates the traces in the kernel (`QED/ThreeLoopE/SetETraceCheckMain.lean`).
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector

/-- The claimed polynomials, by insertion and job. The job of the insertion segment is absent. -/
@[expose] def f3cQ (j p : ℕ) : List ℕ :=
  getDA [] (getDA [] [
    [f3cQ_0_0, f3cQ_0_1, [], f3cQ_0_3, f3cQ_0_4, f3cQ_0_5, f3cQ_0_6],
    [f3cQ_1_0, f3cQ_1_1, f3cQ_1_2, [], f3cQ_1_4, f3cQ_1_5, f3cQ_1_6],
    [f3cQ_2_0, f3cQ_2_1, f3cQ_2_2, f3cQ_2_3, [], f3cQ_2_5, f3cQ_2_6],
    [f3cQ_3_0, f3cQ_3_1, f3cQ_3_2, f3cQ_3_3, f3cQ_3_4, [], f3cQ_3_6],
    [f3cQ_4_0, f3cQ_4_1, f3cQ_4_2, f3cQ_4_3, f3cQ_4_4, f3cQ_4_5, []]] j) p

theorem f3cKin_ok : f3cKin.ok 2 = true := by decide +kernel

theorem f3cFinal_ok : finalCheck 2 f3cQ
    (rApp SetECert.f3cTarget f3cScalelessRemainder) = true := by
  decide +kernel

/-- **The trace identity of f3c at `d = 4`.** -/
theorem f3c_trace_identity (k₁ k₂ k₃ : Fin 4 → ℂ)
    (hD : ∀ i, seTraceDen 2 k₁ k₂ k₃ i ≠ 0) :
    ∑ j : Fin 5, seCovNumerator 2 j k₁ k₂ k₃ / seCovDenominator 2 j k₁ k₂ k₃ =
      1 / 48 * (LinComb.eval (seTraceEvalKiraLabel (seTraceDen 2 k₁ k₂ k₃)) 4
          SetECert.f3cTarget +
        LinComb.eval (seTraceEvalKiraLabel (seTraceDen 2 k₁ k₂ k₃)) 4
          f3cScalelessRemainder) := by
  rw [trace_identity 2 k₁ k₂ k₃ f3cKin_ok f3cQ _ ?_ ?_ ?_ f3cFinal_ok hD, eval_rApp]
  · intro j
    fin_cases j
    exacts [f3cCheck_0_0, f3cCheck_1_0, f3cCheck_2_0, f3cCheck_3_0, f3cCheck_4_0]
  · intro j
    fin_cases j
    exacts [f3cCheck_0_1, f3cCheck_1_1, f3cCheck_2_1, f3cCheck_3_1, f3cCheck_4_1]
  · intro j s hs
    fin_cases j <;> fin_cases s
    · exact absurd rfl hs
    · exact f3cCheck_0_3
    · exact f3cCheck_0_4
    · exact f3cCheck_0_5
    · exact f3cCheck_0_6
    · exact f3cCheck_1_2
    · exact absurd rfl hs
    · exact f3cCheck_1_4
    · exact f3cCheck_1_5
    · exact f3cCheck_1_6
    · exact f3cCheck_2_2
    · exact f3cCheck_2_3
    · exact absurd rfl hs
    · exact f3cCheck_2_5
    · exact f3cCheck_2_6
    · exact f3cCheck_3_2
    · exact f3cCheck_3_3
    · exact f3cCheck_3_4
    · exact absurd rfl hs
    · exact f3cCheck_3_6
    · exact f3cCheck_4_2
    · exact f3cCheck_4_3
    · exact f3cCheck_4_4
    · exact f3cCheck_4_5
    · exact absurd rfl hs

end QED.ThreeLoopE.SetETrace
