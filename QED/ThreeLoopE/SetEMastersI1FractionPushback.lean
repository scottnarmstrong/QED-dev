/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Scalar weights after returning from the ratio to the radial scale

The product of the anchored primitive and absolute Jacobian cancels
the shape gap in the directional derivative. The remaining factors
are the two reciprocal-square weights in the original scale.
-/

public section

namespace QED.ThreeLoopE

/-- Cancel the shape gap in the two adjusted simple coefficients. -/
theorem i1FractionPushback_weights {s W H Q L M p q z : ℝ}
    (hW : 0 < W) (hM : 0 < M) (hH : H ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hz : z ≠ 0) (hz₁ : z ≠ 1) (hm : Q*M = H) (hl : L = z*M) :
    let P := |Q| * s*W/(2*(z-1)*p*q*H)
    let J := |W*H|/M^2
    P*J/(W*H) = s*W/(2*(L-M)*p*q*M^2) ∧
      P*J/(W*H)/z^2 = s*W/(2*(L-M)*p*q*L^2) := by
  let P := |Q| * s*W/(2*(z-1)*p*q*H)
  let J := |W*H|/M^2
  have he : |Q| * |H| * M = H^2 := by
    calc
      _ = |H| * |Q*M| := by rw [abs_mul,abs_of_pos hM]; ring
      _ = _ := by rw [hm,← pow_two,sq_abs]
  have hK : L-M = (z-1)*M := by rw [hl]; ring
  have hz' : z-1 ≠ 0 := sub_ne_zero.mpr hz₁
  have h₁ : P*J/(W*H) = s*W/(2*(L-M)*p*q*M^2) := by
    unfold P J
    rw [hK,abs_mul,abs_of_pos hW]
    field_simp [hW.ne',hM.ne',hH,hp,hq,hz']
    linear_combination s*he
  refine ⟨h₁,?_⟩
  rw [h₁,hK,hl]
  field_simp [hM.ne',hp,hq,hz,hz']

end QED.ThreeLoopE
