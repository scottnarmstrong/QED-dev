/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopPoly

/-!
# Leading Symanzik jets at the set (d) 567 face

In each Symanzik polynomial, the term of degree one in coordinates 5, 6, 7
at x₈ = 0 is their sum times the constant term of the x₈ derivative.
The sparse check uses the literal certified in `QED/DimReg/ThreeLoopPoly.lean`.
-/

@[expose] public section

namespace QED.DimReg.SetDBridge

open QED.DimReg.ThreeLoop

/-- Select the homogeneous degree, the x₈ power, and the total power in x₅,x₆,x₇,
then drop the x₈ factor. -/
def face8RadialJet (degree power8 order567 : ℕ) : ZPoly :=
  ((ZPoly.ofN lpPolyLit).filter fun t =>
    t.1.sum == degree && t.1.getD 8 0 == power8 &&
      t.1.getD 5 0 + t.1.getD 6 0 + t.1.getD 7 0 == order567).map
    fun t => (t.1.take 8, t.2)

/-- The sparse polynomial x₅ + x₆ + x₇. -/
def face8RadialSum : ZPoly :=
  [([0, 0, 0, 0, 0, 1, 0, 0], 1), ([0, 0, 0, 0, 0, 0, 1, 0], 1),
    ([0, 0, 0, 0, 0, 0, 0, 1], 1)]

theorem eval_face8RadialSum (x : Fin 8 → ℝ) :
    face8RadialSum.eval x = x 5 + x 6 + x 7 := by
  simp [face8RadialSum, ZPoly.eval, QED.DimReg.Sector.mono, Fin.prod_univ_succ, add_assoc]

/-- At x₈ = 0, neither U nor F has a term of degree zero in x₅,x₆,x₇. -/
theorem face8RadialJet_zero :
    face8RadialJet 3 0 0 = [] ∧ face8RadialJet 4 0 0 = [] := by decide +kernel

/-- The order-one U jet equals the radial sum times the order-zero x₈ jet. -/
theorem eval_face8RadialJet_U (x : Fin 8 → ℝ) :
    (face8RadialJet 3 0 1).eval x =
      (x 5 + x 6 + x 7) * (face8RadialJet 3 1 0).eval x := by
  rw [← eval_face8RadialSum, ← ZPoly.eval_mul]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- The order-one F jet equals the radial sum times the order-zero x₈ jet. -/
theorem eval_face8RadialJet_F (x : Fin 8 → ℝ) :
    (face8RadialJet 4 0 1).eval x =
      (x 5 + x 6 + x 7) * (face8RadialJet 4 1 0).eval x := by
  rw [← eval_face8RadialSum, ← ZPoly.eval_mul]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

end QED.DimReg.SetDBridge
