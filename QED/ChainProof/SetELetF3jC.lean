/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterForm
public import QED.ThreeLoopE.SetEF3jPCLetter
import Mathlib.Tactic.FinCases

/-!
# The letters `C` and `PC` of f3j

The term of the forest `C` in `SetEF3j.jSharp`, with its sign. The value is `32 (d - 1) (d - 2)`
times the eikonal factor `eikFix` of the photon `0` times the integral `a2bBare` of the bare term of
`a₂` in the family f2b. The value of `PC` is zero.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.SetEF3j
open QED.ChainProof.SetECrossDom

namespace QED.ChainProof.SetECrossMaj.F3j

/-- The bare term of the data of `a₂` in the family f2b, at the photon parameters `a` (outer) and
`b` (inner). -/
noncomputable def a2bBare (d : ℂ) (a b : ℝ) : ℂ :=
  ∫ x in orth (Fin 2), LetC.bareA2 d.re ![a, b, x 0, x 1]

/-- The parameters of f3j, photons first. -/
theorem append_eq (a y : Fin 3 → ℝ) : Fin.append a y = ![a 0, a 1, a 2, y 0, y 1, y 2] := by
  funext i; fin_cases i <;> rfl

/-- **The letter `C` of f3j**, with its sign in `jSharp`. -/
theorem letter_C : LetterEq (q := 3) (fun d α => -jsTerm .C d α)
    [.two (fun d => 32 * (d - 1) * (d - 2)) (cx J2aFix.eikFix) a2bBare] := by
  refine letterEq_of fun d h4 _ a ha => ?_
  obtain ⟨i, -, e⟩ := LetC.integral_letC (d := d) (by linarith) (ha 0) (ha 1) (ha 2)
  simp only [append_eq, jsTerm_soft (S := .C) rfl rfl]
  refine ⟨i.neg, ?_⟩
  rw [eInt]
  simp only [append_eq]
  rw [integral_neg, e]
  simp only [lsum, LVal.val, cx, a2bBare, List.map_cons, List.map_nil, List.sum_singleton,
    Complex.ofReal_re]
  ring

/-- **The letter `PC` of f3j** vanishes. -/
theorem letter_PC : LetterEq (q := 3) (fun d α => jsTerm .PC d α) [] := by
  refine letterEq_of fun d h4 _ a ha => ?_
  obtain ⟨i, e⟩ := LetPC.integral_letPC h4 (ha 0) (ha 1) (ha 2)
  simp only [eInt, append_eq]
  exact ⟨i, by rw [e]; simp [lsum]⟩

end QED.ChainProof.SetECrossMaj.F3j
