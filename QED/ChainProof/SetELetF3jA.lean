/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetF3jD
public import QED.ChainProof.SetELetterMass
public import QED.ThreeLoopE.SetEF3jALetter
import QED.ChainProof.SetELetterVtx

/-!
# The letter `A` of f3j

The value has two summands, with the photon `2` in the one-loop factor and the photons `0, 1` in the
two-loop factor: the mass function `m1Fix` times the massive block with the numerator `jMN`, and
the sharp factor `expSh` times the bare integral `a2bBare` of `a₂` in the family f2b.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.SetEF3j
open QED.ChainProof.SetECrossDom

namespace QED.ChainProof.SetECrossMaj.F3j

/-- **The letter `A` of f3j**, with its sign in `jSharp`. -/
theorem letter_A : LetterEq (q := 3) (fun d α => -jsTerm .A d α)
    [.two (fun _ => 1) (cx OneFix.m1Fix) (massC [(1, 0), (1, 1)] LetA.jMN),
      .two (fun d => 16 * (d - 1) * (d - 2) ^ 2 / d) (cx expSh) a2bBare] := by
  refine letterEq_perm F3j.rot fun d h4 _ a ha => ?_
  obtain ⟨i, e⟩ := LetA.integral_letA (d := d) (by linarith) (ha 0) (ha 1) (ha 2)
  simp only [eInt, append_eq]
  refine ⟨i.neg, ?_⟩
  rw [integral_neg, e]
  have h0 : F3j.rot 0 = 2 := rfl
  have h1 : F3j.rot 1 = 0 := rfl
  have h2 : F3j.rot 2 = 1 := rfl
  have hM : ∫ x in orth (Fin 2), LetA.jMN.eval (fun i => Engine.mtAtom LetA.qA (a 0) (a 1) (d / 2) i
      x) * Engine.massTwoW LetA.qA (a 0) (a 1) (d / 2) x =
      massVal [(1, 0), (1, 1)] LetA.jMN d (a 0) (a 1) := rfl
  rw [hM]
  simp only [lsum, LVal.val, cx, massC, a2bBare, expSh, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Complex.ofReal_re, Function.comp_apply, h0, h1, h2]
  push_cast
  ring

end QED.ChainProof.SetECrossMaj.F3j
