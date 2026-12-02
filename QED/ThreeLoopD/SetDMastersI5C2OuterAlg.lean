/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2Outer
public import QED.ThreeLoopD.SetDMastersI5C2AngOffDiag
import QED.ThreeLoopD.SetDMastersI5C2AngDiagEq

/-!
# Outer integrand in the seven-pole variables

Use the diagonal and off-diagonal angular formulas and collect the terms
whose rational prefactors are products of the simple pole factors.
-/

public section

open Set Real QED.Polylog QED.ThreeLoopD.I5C2Pole

namespace QED.ThreeLoopD

/-- Rational expression for the lower endpoint in the outer variables. -/
@[expose] noncomputable def i5C2OuterCut (s v : ℝ) : ℝ :=
  s ^ 2 * v ^ 3 * (1 - s ^ 2 + s ^ 2 * v) / (1 - v + s ^ 2 * v)

/-- Common rational prefactor in the outer integral. -/
@[expose] noncomputable def i5C2OuterBase (s v : ℝ) : ℝ :=
  s ^ 2 / (2 * (1 - v) * (1 + s ^ 2 * v))

/-- The first and second inner log moments with the outer variables substituted. -/
@[expose] noncomputable def i5C2OuterMoment (s v : ℝ) (n : ℕ) : ℝ :=
  let r := s ^ 2 * v ^ 2
  let t := (1 - s ^ 2) ^ 2 / s ^ 2
  let C := log t - 4 * log (1 + r) + 3 * log r
  let P := if n = 1 then i5C2TriMom1Prim else i5C2TriMom2Prim
  P (1 / r) C 1 - P (1 / r) C (i5C2OuterCut s v)

/-- The off-diagonal minus the scaled diagonal quadratic moment. -/
@[expose] noncomputable def i5C2OuterAngular (s v : ℝ) : ℂ :=
  let C := (1 + s ^ 2) / s ^ 2
  let r := s ^ 2 * v ^ 2
  let E := (1 + r) / r
  let L0 := log (1 + s ^ 2)
  let L1 := log (1 + s ^ 2 * v)
  let L2 := log (1 + r)
  let l := log 2
  (((1 - v) * (4 * l ^ 2 + π ^ 2 / 3) + 2 * C * (Li₂ (-s ^ 2) + L0 ^ 2 - 2 * l * L0) -
    4 * l * C * L1 + 8 * l * v * E * L2 -
    (8 * v * E - 4 / (s ^ 2 * v)) * Li₂ (-r) - 8 * v * E * L2 ^ 2 : ℝ) : ℂ) +
  ((2 * C : ℝ) : ℂ) *
    (iterated s [.negInv, .negInv] v + iterated s [.one, .negInv] v +
      (L0 : ℂ) * (iterated s [.negInv] v + iterated s [.one] v)) +
  ((4 * C : ℝ) : ℂ) * (i5C2AngImagPair s .negInv v - i5C2AngImagPair s .one v) +
  ((4 * (1 / s ^ 2 - 1) : ℝ) : ℂ) * i5C2AngImagPair s .zero v

/-- The outer integrand with its rational prefactors and pole words exposed. -/
@[expose] noncomputable def i5C2OuterPoleTerms (s v : ℝ) : ℂ :=
  let C := (1 + s ^ 2) / s ^ 2
  let r := s ^ 2 * v ^ 2
  let E := (1 + r) / r
  let P1 := i5C2OuterMoment s v 1
  let P2 := i5C2OuterMoment s v 2
  let L0 := log (1 + s ^ 2)
  let L1 := log (1 + s ^ 2 * v)
  let L2 := log (1 + r)
  (i5C2OuterBase s v : ℂ) *
    ((((1 - v) * P2 + (2 * C * (L0 + L1) - 4 * v * E * L2 -
      4 * log 2 * (1 - v)) * P1 : ℝ) : ℂ) -
        i5C2OuterAngular s v * (log (i5C2OuterCut s v) : ℂ))

theorem i5C2_triCut_eq_outerCut {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    i5C2TriCut (s ^ 2) v = i5C2OuterCut s v := by
  have hs0 := hs.1
  have hs1 := hs.2
  have hv0 := hv.1
  have hv1 := hv.2
  have hsq : 0 < 1 - s ^ 2 := by nlinarith
  have hn : 0 < 1 - v + s ^ 2 * v := by
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr hv1) (by positivity)
  have he : v * (1 - s ^ 2) + i5U (s ^ 2) v =
      (1 - s ^ 2) * (1 - v + s ^ 2 * v) / (s ^ 2 * v) := by
    unfold i5U
    field_simp
    ring
  unfold i5C2TriCut i5C2OuterCut
  dsimp only
  rw [he]
  unfold i5U
  field_simp
  ring

private theorem i5C2_outerAngular_eq {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    ((i5C2AngularCorrection s (s * v) - v * i5C2AngularCorrection (s * v) (s * v) : ℝ) : ℂ) =
      i5C2OuterAngular s v := by
  have hs0 := hs.1
  have hv0 := hv.1
  have hsv : s * v ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (mul_lt_of_lt_one_right hs0 hv.2).trans hs.2⟩
  rw [Complex.ofReal_sub, Complex.ofReal_mul, i5C2_angularCorrection_offDiagonal hs hv,
    i5C2_angularCorrection_diagonal hsv]
  unfold i5C2AngularOffDiagonal i5C2AngOffBase i5C2AngularDiagonal i5C2OuterAngular
  unfold i5C2AngularW2 i5C2AngularW20
  dsimp only
  rw [iterated_negInv_log hs hv, show (s * v) ^ 2 = s ^ 2 * v ^ 2 by ring]
  push_cast
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv0.ne'
  have h1 : (1 : ℂ) + (s : ℂ) ^ 2 * (v : ℂ) ^ 2 ≠ 0 := by
    have hr : 0 < 1 + s ^ 2 * v ^ 2 := by positivity
    exact_mod_cast hr.ne'
  field_simp [hsC, hvC, h1]
  ring

theorem i5C2_kernelV_eq_pole_terms {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    (i5C2KernelV (s ^ 2) v : ℂ) = i5C2OuterPoleTerms s v := by
  have hs0 := hs.1
  have hs1 := hs.2
  have hv0 := hv.1
  have hv1 := hv.2
  have hy : 0 < 1 - s ^ 2 := by nlinarith
  let y := 1 - s ^ 2
  let t := y ^ 2 / s ^ 2
  have hy' : 0 < y := hy
  have hS : √t = y / s := by
    unfold t
    rw [← div_pow, sqrt_sq (div_nonneg hy.le hs0.le)]
  have hyS : y / √t = s := by rw [hS]; field_simp [hy'.ne']
  have hvS : v * y / √t = s * v := by rw [hS]; field_simp [hy'.ne']
  have hr : (v * y) ^ 2 / t = s ^ 2 * v ^ 2 := by unfold t; field_simp [hy'.ne']
  have hbase : y / (2 * i5U (s ^ 2) v * (v * y)) * y = i5C2OuterBase s v := by
    unfold i5C2OuterBase i5U y
    have h1 : 0 < 1 + s ^ 2 * v := by positivity
    have hv' := sub_pos.mpr hv1
    field_simp
  have hcoef :
      2 * (i5C2AngularJ s (s * v) + i5C2AngularW s -
        v * (i5C2AngularJ (s * v) (s * v) + i5C2AngularW (s * v))) =
      2 * ((1 + s ^ 2) / s ^ 2) * (log (1 + s ^ 2) + log (1 + s ^ 2 * v)) -
        4 * v * ((1 + s ^ 2 * v ^ 2) / (s ^ 2 * v ^ 2)) * log (1 + s ^ 2 * v ^ 2) -
        4 * log 2 * (1 - v) := by
    unfold i5C2AngularJ i5C2AngularW
    rw [show (s * v) ^ 2 = s ^ 2 * v ^ 2 by ring,
      show s * (s * v) = s ^ 2 * v by ring, show (s * v) * (s * v) = s ^ 2 * v ^ 2 by ring]
    field_simp
    ring
  have coeff (p1 p2 q : ℝ) :
      y / (2 * i5U (s ^ 2) v * (v * y)) *
          ((y - v * y) * p2 +
            2 * (y * (i5C2AngularJ s (s * v) + i5C2AngularW s) -
              v * y * (i5C2AngularJ (s * v) (s * v) + i5C2AngularW (s * v))) * p1 -
            (y * i5C2AngularCorrection s (s * v) -
              v * y * i5C2AngularCorrection (s * v) (s * v)) * log q) =
      i5C2OuterBase s v *
        ((1 - v) * p2 + (2 * (i5C2AngularJ s (s * v) + i5C2AngularW s -
          v * (i5C2AngularJ (s * v) (s * v) + i5C2AngularW (s * v)))) * p1 -
            (i5C2AngularCorrection s (s * v) - v * i5C2AngularCorrection (s * v) (s * v)) *
              log q) := by
    rw [← hbase]
    ring
  unfold i5C2KernelV
  dsimp only
  rw [← show y = 1 - s ^ 2 from rfl, ← show t = y ^ 2 / s ^ 2 from rfl,
    hyS, hvS, hr, i5C2_triCut_eq_outerCut hs hv, coeff, hcoef]
  unfold i5C2OuterPoleTerms i5C2OuterMoment
  norm_num only [ite_eq_left rfl, reduceCtorEq, ↓reduceIte]
  rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_mul, i5C2_outerAngular_eq hs hv]

end QED.ThreeLoopD
