/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SecondPhoton
public import QED.ThreeLoopE.SetEMastersI1ThirdWeights

/-!
# Affine logarithms in the last photon

Write a determinant ratio as a signed sum of four logs. Its constant and
linear terms vanish at the only pole that can lie on the integration ray.
-/

public section

open Real
open scoped BigOperators

namespace QED.ThreeLoopE

/-- Signs of the four factors in the determinant ratio. -/
@[expose] def i1LastEdgeSigns : Fin 4 → ℝ := ![1,-1,-1,1]

/-- Table entries in the determinant ratio. -/
@[expose] def i1LastEdgeIndex : Fin 4 → Fin 14 := ![0,2,4,6]

/-- Table entries in the other affine log ratios. -/
@[expose] def i1LastLogIndex (j : Fin 4) (i : Fin 3) : Fin 14 :=
  ![i1LastEdgeIndex j,9,i1LastRawIndex j] i

/-- Signs of the three factors in each of the other affine log ratios. -/
@[expose] def i1LastLogSigns : Fin 3 → ℝ := ![1,1,-1]

/-- Overall signs of the four logarithmic weights. -/
@[expose] def i1LastTermSigns : Fin 4 → ℝ := ![-1,1,1,-1]

/-- The determinant identity on the closed ray after the first photon specialization. -/
theorem i1LastValue_det (y : Fin 8 → ℝ) (x : ℝ) :
    i1LastValue y 0 x * i1LastValue y 6 x - i1LastValue y 2 x * i1LastValue y 4 x =
      (i1LastValue y 8 x)^2 := by
  simp only [i1LastValue, ← i1LastOriginal_update]
  let z := Function.update y 7 x
  change (i1RawA z).1 * (i1RawD z).1 - (i1RawB z).1 * (i1RawC z).1 = (i1RawQ z).1^2
  simpa only [i1AffineAt, mul_zero, zero_add] using i1SecondRaw_det z 0

/-- At the numerator root the affine numerator vanishes. -/
theorem i1LastValue_eight_root (y : Fin 8 → ℝ) (h : (i1LastAffine y 8).2 ≠ 0) :
    i1LastValue y 8 (i1LastEdgeRoot y 0) = 0 := by
  unfold i1LastValue i1AffineAt
  change (i1LastAffine y 8).2 * (-(i1LastAffine y 8).1/(i1LastAffine y 8).2) +
    (i1LastAffine y 8).1 = 0
  field_simp
  ring

/-- Logarithm of the determinant ratio as a signed sum. -/
theorem i1LastEdgeLogSum_eq {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1)
    (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4) {x : ℝ} (hx : 0 ≤ x) :
    (∑ i, i1LastEdgeSigns i * log (i1LastValue y (i1LastEdgeIndex i) x)) =
      log (i1LastValue y 0 x * i1LastValue y 6 x /
        (i1LastValue y 2 x * i1LastValue y 4 x)) := by
  have H (i : Fin 14) (hi : i ≠ 8) := (i1LastValue_pos h0 h1 h2 h3 h4 i hi hx).ne'
  rw [log_div (mul_ne_zero (H 0 (by decide)) (H 6 (by decide)))
    (mul_ne_zero (H 2 (by decide)) (H 4 (by decide))),
    log_mul (H 0 (by decide)) (H 6 (by decide)),
    log_mul (H 2 (by decide)) (H 4 (by decide))]
  simp [Fin.sum_univ_four, i1LastEdgeSigns, i1LastEdgeIndex]
  ring

private theorem i1LastValue_deriv (y : Fin 8 → ℝ) (i : Fin 14) (x : ℝ) :
    HasDerivAt (i1LastValue y i) (i1LastAffine y i).2 x := by
  change HasDerivAt (fun t => (i1LastAffine y i).2 * t + (i1LastAffine y i).1) _ x
  simpa only [mul_one] using
    ((hasDerivAt_id' x).const_mul (i1LastAffine y i).2).add_const (i1LastAffine y i).1

private def i1EdgeAtRootC (y : Fin 8 → ℝ) : ℝ :=
  y 0*y 2 + y 0*y 3 + y 1*y 3 + y 2*y 3

private def i1EdgeAtRootD (y : Fin 8 → ℝ) : ℝ :=
  i1EdgeAtRootC y + y 3^2 + y 3*y 4

private def i1EdgeAtRootE (y : Fin 8 → ℝ) : ℝ :=
  y 0*y 1*y 3 + y 0*y 1*y 4 + y 0*y 2*y 4 + y 0*y 3*y 4 + y 1*y 3*y 4 + y 2*y 3*y 4

private theorem i1EdgeAtRoot_cross (y : Fin 8 → ℝ) (i : Fin 4) :
    (i1LastAffine y (i1LastEdgeIndex i)).1 * (i1LastAffine y 8).2 -
      (i1LastAffine y (i1LastEdgeIndex i)).2 * (i1LastAffine y 8).1 =
      ![(y 3+y 4)*(y 0+y 1+y 2)*i1EdgeAtRootC y, i1EdgeAtRootC y*i1EdgeAtRootE y,
        (y 3+y 4)*(y 0+y 1+y 2)^2*i1EdgeAtRootD y,
        (y 0+y 1+y 2)*i1EdgeAtRootD y*i1EdgeAtRootE y] i := by
  fin_cases i <;>
    norm_num [i1LastAffine, i1LastEdgeIndex, i1EdgeAtRootC, i1EdgeAtRootD, i1EdgeAtRootE] <;> ring

/-- All four logarithmic arguments are positive at the numerator root. -/
theorem i1LastEdge_atRoot_pos {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1)
    (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4) (i : Fin 4) :
    0 < i1LastValue y (i1LastEdgeIndex i) (i1LastEdgeRoot y 0) := by
  have hm := i1LastAffine_slope_pos h0 h1 h2 h3 h4 8 (by decide)
  apply (mul_lt_mul_iff_right₀ hm).mp
  rw [mul_zero, mul_comm (i1LastAffine y 8).2]
  have he : i1LastValue y (i1LastEdgeIndex i) (i1LastEdgeRoot y 0) * (i1LastAffine y 8).2 =
      (i1LastAffine y (i1LastEdgeIndex i)).1 * (i1LastAffine y 8).2 -
        (i1LastAffine y (i1LastEdgeIndex i)).2 * (i1LastAffine y 8).1 := by
    change ((i1LastAffine y (i1LastEdgeIndex i)).2 *
      (-(i1LastAffine y 8).1/(i1LastAffine y 8).2) +
      (i1LastAffine y (i1LastEdgeIndex i)).1) * (i1LastAffine y 8).2 = _
    field_simp [hm.ne']
    ring
  rw [he, i1EdgeAtRoot_cross]
  fin_cases i <;> simp [i1EdgeAtRootC, i1EdgeAtRootD, i1EdgeAtRootE] <;> positivity

/-- At the numerator root both Taylor coefficients of the edge logarithm vanish. -/
theorem i1LastEdgeLog_vanish {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1)
    (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4) :
    let r := i1LastEdgeRoot y 0
    (∑ i, i1LastEdgeSigns i * log (i1LastValue y (i1LastEdgeIndex i) r)) = 0 ∧
    (∑ i, i1LastEdgeSigns i * ((i1LastAffine y (i1LastEdgeIndex i)).2 /
      i1LastValue y (i1LastEdgeIndex i) r)) = 0 := by
  let r := i1LastEdgeRoot y 0
  have hn := i1LastValue_eight_root y (i1LastAffine_slope_pos h0 h1 h2 h3 h4 8 (by decide)).ne'
  have hpos := i1LastEdge_atRoot_pos h0 h1 h2 h3 h4
  have hprod := i1LastValue_det y r
  change i1LastValue y 8 r = 0 at hn
  rw [hn, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_eq_zero] at hprod
  have hn0 : i1LastValue y 0 r ≠ 0 := (hpos 0).ne'
  have hn2 : i1LastValue y 2 r ≠ 0 := (hpos 1).ne'
  have hn4 : i1LastValue y 4 r ≠ 0 := (hpos 2).ne'
  have hn6 : i1LastValue y 6 r ≠ 0 := (hpos 3).ne'
  constructor
  · have H := congrArg log hprod
    rw [log_mul hn0 hn6, log_mul hn2 hn4] at H
    simp [Fin.sum_univ_four, i1LastEdgeSigns, i1LastEdgeIndex]
    linarith
  have H (i : Fin 14) := i1LastValue_deriv y i r
  have hd := ((H 0).mul (H 6)).sub ((H 2).mul (H 4))
  have hd' := (H 8).pow 2
  rw [show i1LastValue y 8 ^ 2 =
    i1LastValue y 0 * i1LastValue y 6 - i1LastValue y 2 * i1LastValue y 4 from
      funext (fun x => (i1LastValue_det y x).symm)]
    at hd'
  have hz := hd.unique hd'
  simp only [hn, Nat.reduceSub, pow_one, mul_zero, zero_mul] at hz
  change (∑ i, _) = _
  have aux (a b a' b' : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
      a'/a + b'/b = (a'*b+a*b')/(a*b) := by
    field_simp
  simp [Fin.sum_univ_four, i1LastEdgeSigns, i1LastEdgeIndex]
  calc
    _ = ((i1LastAffine y 0).2 / i1LastValue y 0 r +
         (i1LastAffine y 6).2 / i1LastValue y 6 r) -
        ((i1LastAffine y 2).2 / i1LastValue y 2 r +
         (i1LastAffine y 4).2 / i1LastValue y 4 r) := by ring
    _ = _ := by
      rw [aux _ _ _ _ hn0 hn6, aux _ _ _ _ hn2 hn4, hprod, ← sub_div]
      rw [show (i1LastAffine y 0).2 * i1LastValue y 6 r +
          i1LastValue y 0 r * (i1LastAffine y 6).2 -
          ((i1LastAffine y 2).2 * i1LastValue y 4 r +
            i1LastValue y 2 r * (i1LastAffine y 4).2) = 0 by linear_combination hz]
      exact zero_div _

end QED.ThreeLoopE
