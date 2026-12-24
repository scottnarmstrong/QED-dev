/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterForm
public import QED.ThreeLoopE.SetESplitF3cP
import QED.ChainProof.SetELetterSplit
import Mathlib.Tactic.FinCases

/-!
# The letters `P` and `Q` of f3c

The two subtraction terms of `SetEF3c.cSharp`, with their sign. The value of `P` is
`2 (d - 1) (d - 2) / d` times the Pauli part `fFix` of the massive one-loop vertex of the photon
`0` times the damped value `cPDamp` of the sharp two-loop block. `Q` is the mirror image of `P` and
has the same value after the mean over the photon names.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ThreeLoopE.SetEF3c

namespace QED.ChainProof.SetECrossMaj.F3c

/-- The sharp two-loop block of f3c with the damping of its photons. -/
noncomputable def cPDamp (d : ℂ) (a b : ℝ) : ℂ := (Real.exp (-(a + b)) * cPVal d.re a b : ℝ)

/-- The outer factor is `-1 / 2` times the Pauli part of the one-loop vertex. -/
theorem cPOut_eq (d a : ℝ) : cPOut d a = -1 / 2 * OneBlock.fFix d a := by
  rw [cPOut, OneBlock.fFix, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring

/-- The value of the letters `P` and `Q` of f3c. -/
noncomputable def cPQL : List LVal :=
  [.two (fun d => -2 * (d - 1) * (d - 2) / d) (cx OneBlock.fFix) cPDamp]

/-- **The letter `P` of f3c**, with its sign in `cSharp`. -/
theorem letter_P : LetterEq (q := 5) (fun d α => -cTermSharpP d α) cPQL := by
  refine letterEq_of fun d h4 _ a ha => ?_
  obtain ⟨i, e⟩ := cTermSharpP_value h4 ha
  refine ⟨i.neg, ?_⟩
  rw [eInt, integral_neg, e, cPOut_eq]
  simp only [cPQL, lsum, LVal.val, cx, cPDamp, List.map_cons, List.map_nil, List.sum_singleton,
    Complex.ofReal_re]
  push_cast
  ring

/-- **The letter `Q` of f3c**, with its sign in `cSharp`. -/
theorem letter_Q : LetterEq (q := 5) (fun d α => -cTermSharpQ d α) cPQL := by
  refine letter_P.rename (Equiv.swap 0 2) Fin.revPerm fun d a y => ?_
  rw [cTermSharpQ]
  congr 2
  funext i
  fin_cases i <;> rfl

end QED.ChainProof.SetECrossMaj.F3c
