/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadPhiSub
import QED.ThreeLoopD.SetDMastersI12RestBounds

/-!
# Set (d), master I₁₂: a regulator-independent majorant for the regular bulk

The subtracted density supplies a factor of the scale at zero.
Together with the ratio subtraction, this gives a product of integrable
powers, uniformly on the complex regulator disc.
-/

public section

open Set Filter MeasureTheory Complex

namespace QED.ThreeLoopD

/-- The subtracted bulk Mellin kernel before integrating the positive density. -/
@[expose] noncomputable def i12HSBadQregTriple (ε : ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  let c := p.1 * (1 - p.1)
  let z := p.2.1
  let x := p.2.2
  (c : ℂ) ^ (-ε - 1) * (z : ℂ) ^ (2 * ε - 1) * i12HSBadPhiSub ε (z / c) *
    (i12HSF1PosDensity ε z x - (x : ℂ) ^ (-ε))

/-- The two convergent powers in the scale direction. -/
@[expose] noncomputable def i12HSBadQregScaleMaj (z : ℝ) : ℝ :=
  if z ≤ 1 then z ^ (-(1 / 2) : ℝ) else z ^ (-(9 / 8) : ℝ)

/-- Absolute majorant for the triple bulk integral. -/
@[expose] noncomputable def i12HSBadQregMaj (p : ℝ × ℝ × ℝ) : ℝ :=
  135 * (p.1 * (1 - p.1)) ^ (-(7 / 8) : ℝ) * (i12HSBadQregScaleMaj p.2.1 *
    p.2.2 ^ (-(1 / 2) : ℝ))

private theorem i12HSBadQreg_density_power {a : ℂ} (ha : 1 < a.re) {y : ℝ}
    (hy : 0 < y) (hy₁ : y ≤ 1) : ‖(y : ℂ) ^ a - 1‖ ≤ ‖a‖ * (1 - y) := by
  have ha' : 0 < (a - 1).re := by simp; linarith
  have he := i12_cpow_sub_eq (1 : ℝ) y ha' 0
  simp only [mul_zero, sub_zero, ofReal_one, one_cpow] at he
  rw [norm_sub_rev, he]
  have h := i12_norm_int_le (M := 1) hy₁ (w := a)
    (f := fun u : ℝ => (u : ℂ) ^ (a - 1)) (fun u hu => by
      have h := hy.trans hu.1
      rw [norm_cpow_eq_rpow_re_of_pos h]
      exact Real.rpow_le_one h.le hu.2 ha'.le)
  simpa only [mul_one] using h

/-- The positive density and its zero-scale subtraction vanish linearly in the scale. -/
theorem norm_i12HSBadQreg_density_sub_le {ε : ℂ} (hε : ‖ε‖ < 1 / 100) {z x : ℝ}
    (hz : 0 ≤ z) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ‖i12HSF1PosDensity ε z x - (x : ℂ) ^ (-ε)‖ ≤
      5 * min z 1 * x ^ (-(1 / 2) : ℝ) := by
  have hX : 0 ≤ z * (1 - x) := mul_nonneg hz (sub_nonneg.mpr hx.2.le)
  let w := i12HSWofZ (z * (1 - x))
  let t := w / (1 + w)
  have hw : 0 ≤ w := i12HSWofZ_nonneg hX
  have hwp : 0 < 1 + w := by positivity
  have ht0 : 0 ≤ t := div_nonneg hw hwp.le
  have ht1 : t < 1 := (div_lt_one hwp).2 (by linarith)
  have htz : t ≤ z := by
    have H : w * (1 + w) = z * (1 - x) := i12HSWofZ_mul_one_add hX
    calc
      t ≤ w := div_le_self hw (by linarith)
      _ ≤ z * (1 - x) := by nlinarith [sq_nonneg w]
      _ ≤ z := by nlinarith [mul_nonneg hz hx.1.le]
  have ht : t ≤ min z 1 := le_min htz ht1.le
  have hv := sub_pos.mpr ht1
  have ha : 1 < (3 - 2 * ε).re := by
    have H := (re_le_norm ε).trans_lt hε
    simp
    linarith
  have hA : ‖3 - 2 * ε‖ + 1 ≤ 5 := by
    calc
      _ ≤ ‖(3 : ℂ)‖ + ‖2 * ε‖ + 1 := add_le_add_left (norm_sub_le _ _) _
      _ ≤ _ := by rw [norm_mul]; norm_num; linarith
  have hF := i12HSBadQreg_density_power ha hv (by linarith)
  have hc : 0 < 1 + t := by positivity
  have hc' := ofReal_ne_zero.mpr hc.ne'
  have he : ‖((1 - t : ℝ) : ℂ) ^ (3 - 2 * ε) / ((1 + t : ℝ) : ℂ) - 1‖ ≤ 5 * min z 1 := by
    rw [div_sub_one hc', norm_div, norm_real, Real.norm_of_nonneg hc.le,
      ofReal_add, ofReal_one, ← sub_sub]
    rw [div_le_iff₀ hc]
    refine (norm_sub_le _ _).trans ?_
    have hB : ‖((1 - t : ℝ) : ℂ) ^ (3 - 2 * ε) - 1‖ + ‖(t : ℂ)‖ ≤ 5 * min z 1 := by
      rw [norm_real, Real.norm_of_nonneg ht0]
      calc
        _ ≤ (‖3 - 2 * ε‖ + 1) * t := by linarith
        _ ≤ 5 * min z 1 := mul_le_mul hA ht ht0 (by norm_num)
    exact hB.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  change ‖(x : ℂ) ^ (-ε) * ((1 - t : ℝ) : ℂ) ^ (3 - 2 * ε) /
    ((1 + t : ℝ) : ℂ) - (x : ℂ) ^ (-ε)‖ ≤ _
  rw [mul_div_assoc, ← mul_sub_one, norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1, neg_re]
  have hR : x ^ (-ε.re) ≤ x ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith [re_le_norm ε])
  rw [mul_comm (5 * min z 1)]
  exact mul_le_mul hR he (norm_nonneg _) (Real.rpow_nonneg hx.1.le _)

/-- Uniform product bound on the entire integration domain. -/
theorem norm_i12HSBadQregTriple_le {ε : ℂ} (hε : ‖ε‖ < 1 / 100)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ Ioo 0 1 ×ˢ (Ioi 0 ×ˢ Ioo 0 1)) :
    ‖i12HSBadQregTriple ε p‖ ≤ i12HSBadQregMaj p := by
  let c := p.1 * (1 - p.1)
  let z := p.2.1
  let x := p.2.2
  have hc : 0 < c := mul_pos hp.1.1 (sub_pos.mpr hp.1.2)
  have hc₁ : c ≤ 1 := by dsimp [c]; nlinarith [hp.1.2, sq_nonneg p.1]
  have hz : 0 < z := hp.2.1
  have hx : x ∈ Ioo (0 : ℝ) 1 := hp.2.2
  have hAbs := (abs_re_le_norm ε).trans hε.le
  have hLo := (abs_le.mp hAbs).1
  have hHi := (abs_le.mp hAbs).2
  have h1 : c ^ (-ε.re - 3 / 4) ≤ c ^ (-(7 / 8) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hc hc₁ (by linarith)
  have h2 : z ^ (2 * ε.re - 5 / 4) * min z 1 ≤ i12HSBadQregScaleMaj z := by
    rcases le_or_gt z 1 with h | h
    · rw [i12HSBadQregScaleMaj, ite_eq_left h, min_eq_left h, ← Real.rpow_add_one hz.ne']
      exact Real.rpow_le_rpow_of_exponent_ge hz h (by linarith)
    · rw [i12HSBadQregScaleMaj, ite_eq_right h.not_ge, min_eq_right h.le, mul_one]
      exact Real.rpow_le_rpow_of_exponent_le h.le (by linarith)
  have h3 : z ^ (2 * ε.re - 5 / 4) * min z 1 ≥ 0 :=
    mul_nonneg (Real.rpow_nonneg hz.le _) (le_min hz.le zero_le_one)
  have h4 : 0 ≤ x ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hx.1.le _
  change ‖(c : ℂ) ^ (-ε - 1) * (z : ℂ) ^ (2 * ε - 1) * i12HSBadPhiSub ε (z / c) *
    (i12HSF1PosDensity ε z x - (x : ℂ) ^ (-ε))‖ ≤ _
  simp only [norm_mul, norm_cpow_eq_rpow_re_of_pos hc, norm_cpow_eq_rpow_re_of_pos hz,
    sub_re, neg_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
  calc
    _ ≤ c ^ (-ε.re - 1) * z ^ (2 * ε.re - 1) * (27 * (z / c) ^ (-(1 / 4) : ℝ)) *
        (5 * min z 1 * x ^ (-(1 / 2) : ℝ)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (norm_i12HSBadPhiSub_le hε (div_pos hz hc))
          (mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hz.le _))
      · exact norm_i12HSBadQreg_density_sub_le hε hz.le hx
      · exact norm_nonneg _
      · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hz.le _))
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (div_nonneg hz.le hc.le) _))
    _ = 135 * (c ^ (-ε.re - 3 / 4) * (z ^ (2 * ε.re - 5 / 4) * min z 1) *
        x ^ (-(1 / 2) : ℝ)) := by
      rw [Real.div_rpow hz.le hc.le,
        show c ^ (-ε.re - 3 / 4) = c ^ (-ε.re - 1) / c ^ (-(1 / 4) : ℝ) by
          rw [← Real.rpow_sub hc]; congr 1; ring,
        show z ^ (2 * ε.re - 5 / 4) = z ^ (2 * ε.re - 1) * z ^ (-(1 / 4) : ℝ) by
          rw [← Real.rpow_add hz]; congr 1; ring]
      ring
    _ ≤ 135 * (c ^ (-(7 / 8) : ℝ) * i12HSBadQregScaleMaj z * x ^ (-(1 / 2) : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 h3 (Real.rpow_nonneg hc.le _)) h4)
        (by norm_num)
    _ = _ := by unfold i12HSBadQregMaj c z x; ring

end QED.ThreeLoopD
