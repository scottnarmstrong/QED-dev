/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetF3jC
import QED.ChainProof.SetELetterVtx
public import QED.ThreeLoopE.SetEF3jDLetter

/-!
# The letters `D` and `AD` of f3j

The value of `D` is the anomalous moment `fFix` of the photon `2` times the scalar integral `scalC`
of the massive rainbow with the photons `0, 1` and both electron lines doubled. The value of `AD` is
zero.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.SetEF3j
open QED.ChainProof.SetECrossDom

namespace QED.ChainProof.SetECrossMaj.F3j

/-- The scalar integral of the massive rainbow block with both electron lines doubled, at the photon
parameters `a` (outer) and `b` (inner), as a factor of `LVal`. -/
noncomputable def scalC (d : ℂ) (a b : ℝ) : ℂ := (LetD.scal d.re a b : ℝ)

/-- The cyclic permutation that sends `0, 1, 2` to `2, 0, 1`. -/
def rot : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

/-- **The letter `D` of f3j**, with its sign in `jSharp`. -/
theorem letter_D : LetterEq (q := 3) (fun d α => -jsTerm .D d α)
    [.two (fun d => -512 * (d - 1) * (d - 2)) (cx OneBlock.fFix) scalC] := by
  refine letterEq_perm rot fun d h4 _ a ha => ?_
  obtain ⟨i, e⟩ := LetD.integral_letD (d := d) (by linarith) (ha 0) (ha 1) (ha 2)
  simp only [eInt, append_eq]
  refine ⟨i.neg, ?_⟩
  rw [integral_neg, e]
  have h0 : rot 0 = 2 := rfl
  have h1 : rot 1 = 0 := rfl
  have h2 : rot 2 = 1 := rfl
  simp only [lsum, LVal.val, cx, scalC, List.map_cons, List.map_nil, List.sum_singleton,
    Complex.ofReal_re, Function.comp_apply, h0, h1, h2]
  push_cast
  ring

/-- **The letter `AD` of f3j** vanishes. -/
theorem letter_AD : LetterEq (q := 3) (fun d α => jsTerm .AD d α) [] := by
  refine letterEq_of fun d h4 _ a ha => ?_
  obtain ⟨i, e⟩ := LetD.integral_letAD (d := d) (by linarith) (ha 0) (ha 1) (ha 2)
  simp only [eInt, append_eq]
  exact ⟨i, by rw [e]; simp [lsum]⟩

end QED.ChainProof.SetECrossMaj.F3j
