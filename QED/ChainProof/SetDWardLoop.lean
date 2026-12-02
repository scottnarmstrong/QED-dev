/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardLine
public import QED.TwoLoop.ParametricBridge

/-!
# The Ward identity anchored at the dependent photon

The dependent photon has momentum `q - a - b`. The two independent photons remove `a` and `b`
from the fermion loop. Fix the line momentum `L` just after the dependent photon. Inserting the
external photon in each of the three gaps gives one cyclic orientation of the six boxes.
-/

public section

open Complex

namespace QED.ChainProof.SetDNest

open QED.OneLoop (electronPropagator)
open QED.TwoLoop.Bridge (propDenom propDenom_ne_zero)

/-- Spin matrices in the closed-loop traces. -/
abbrev SetDSpinMatrix := Matrix (Fin 4) (Fin 4) ℂ

/-- The triangle word with slot order opposite to the flow of fermion momentum. -/
@[expose] noncomputable def sdTriangleWord (A B C X Y Z : SetDSpinMatrix) : ℂ :=
  (C * Z * B * Y * A * X).trace

/-- The three insertions of a current into the triangle word. -/
@[expose] noncomputable def sdGapWords (A B C X Y _Z _X' Y' Z' U V W : SetDSpinMatrix) : ℂ :=
  sdTriangleWord A B C U Y' Z' + sdTriangleWord A B C X V Z' + sdTriangleWord A B C X Y W

private theorem sdGapWords_linear (A B C X Y Z X' Y' Z' U V W : SetDSpinMatrix) (z : ℂ) :
    sdGapWords A B C X Y Z X' Y' Z' (X - X' + z • U) (Y - Y' + z • V) (Z - Z' + z • W) =
      sdTriangleWord A B C X Y Z - sdTriangleWord A B C X' Y' Z' +
        z * sdGapWords A B C X Y Z X' Y' Z' U V W := by
  simp only [sdGapWords, sdTriangleWord, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul]
  ring

/-- Three gap insertions, anchored at the line after the dependent photon. -/
@[expose] noncomputable def sdAnchoredBoxes (M ε : ℝ) (A B C G : SetDSpinMatrix)
    (L a b q : Fin 4 → ℝ) : ℂ :=
  let S := electronPropagator M ε
  let x := L
  let y := L - a
  let z := L - a - b
  sdGapWords A B C (S x) (S y) (S z) (S (q + x)) (S (q + y)) (S (q + z))
    (S (q + x) * G * S x) (S (q + y) * G * S y) (S (q + z) * G * S z)

/-- The anchored triangle tensor for one cyclic orientation. -/
@[expose] noncomputable def sdAnchoredTriangle (M ε : ℝ) (A B C : SetDSpinMatrix)
    (L a b : Fin 4 → ℝ) : ℂ :=
  let S := electronPropagator M ε
  sdTriangleWord A B C (S L) (S (L - a)) (S (L - a - b))

/-- The three explicit regulated Ward remainders after the factor `iε` is extracted. -/
@[expose] noncomputable def sdAnchoredRemainder (M ε : ℝ) (A B C : SetDSpinMatrix)
    (L a b q : Fin 4 → ℝ) : ℂ :=
  let S := electronPropagator M ε
  let d := propDenom M ε
  let x := L
  let y := L - a
  let z := L - a - b
  let R k := (d (q + k) * d k)⁻¹ • Dirac.slash q
  sdGapWords A B C (S x) (S y) (S z) (S (q + x)) (S (q + y)) (S (q + z))
    (R x) (R y) (R z)

/-- The contracted insertions telescope to the difference of two full triangles. -/
theorem sd_anchoredWard (M ε : ℝ) (hε : 0 < ε) (A B C : SetDSpinMatrix) (L a b q : Fin 4 → ℝ) :
    sdAnchoredBoxes M ε A B C (Dirac.slash q) L a b q =
      sdAnchoredTriangle M ε A B C L a b - sdAnchoredTriangle M ε A B C (q + L) a b +
        ((ε : ℂ) * I) * sdAnchoredRemainder M ε A B C L a b q := by
  unfold sdAnchoredBoxes sdAnchoredTriangle sdAnchoredRemainder
  dsimp only
  rw [electronPropagator_ward M ε hε q L, electronPropagator_ward M ε hε q (L - a),
    electronPropagator_ward M ε hε q (L - a - b)]
  change sdGapWords _ _ _ _ _ _ _ _ _ (_ - _ + (((ε : ℂ) * I) *
      (propDenom M ε (q + L) * propDenom M ε L)⁻¹) • _) _ _ = _
  have hsmul (d : ℂ) : ((ε : ℂ) * I * d) • Dirac.slash q =
      ((ε : ℂ) * I) • (d • Dirac.slash q) := mul_smul _ _ _
  simp only [hsmul]
  rw [sdGapWords_linear]
  have hy : q + (L - a) = q + L - a := by abel
  have hz : q + (L - a - b) = q + L - a - b := by abel
  rw [hy, hz]
  rfl

end QED.ChainProof.SetDNest

end
