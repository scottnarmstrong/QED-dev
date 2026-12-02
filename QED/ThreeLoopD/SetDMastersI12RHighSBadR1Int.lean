/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadR1Cov
public import QED.ThreeLoopD.SetDMastersI12RHighDeriv
import QED.ThreeLoopD.SetDMastersI12RHighSRefl
import QED.ThreeLoopD.SetDMastersI12RHighSGood

/-!
# Set (d), master `I₁₂`: absolute convergence of the separated `Φ₀` terms

The homogeneity of `Φ₀` bounds its norm by scaling with the larger argument.
The separated terms of `R₁` then have a product majorant of three beta kernels
on the cube for `0 < Re ε` in the small disk.
-/

public section

open Set MeasureTheory Complex

namespace QED.ThreeLoopD

/-- Symmetric homogeneous bound on the positive quadrant. -/
theorem i12HS_norm_Phi0_prod {ε : ℂ} (hε : ‖ε‖ < 1 / 100) (hε₀ : 0 ≤ ε.re)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    ‖i12Phi0 ε X Y‖ ≤ 24 * (X * Y) ^ (-(3 * ε.re) / 2) := by
  have hRe : (-3 * ε).re = -(3 * ε.re) := by simp
  have hpow (m : ℝ) (hm : 0 < m) (hmul : X * Y ≤ m ^ 2) :
      m ^ (-(3 * ε.re)) ≤ (X * Y) ^ (-(3 * ε.re) / 2) := by
    have e : m ^ (-(3 * ε.re)) = (m ^ 2) ^ (-(3 * ε.re) / 2) := by
      rw [← Real.rpow_natCast_mul hm.le]
      congr 1
      push_cast
      ring
    rw [e]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hX hY) hmul (by linarith)
  rcases le_total Y X with hyx | hxy
  · have hYX : 0 < Y / X := div_pos hY hX
    have he := i12Phi0_mul_mul ε hX (by norm_num : (0 : ℝ) < 1) hYX
    rw [mul_one, show X * (Y / X) = Y by field_simp [hX.ne']] at he
    rw [he, norm_mul, norm_cpow_eq_rpow_re_of_pos hX, hRe]
    have hB := norm_i12Phi0_le_left hε (by norm_num : (0 : ℝ) < 1) hYX le_rfl
      ((div_le_one hX).2 hyx)
    rw [Real.sqrt_one, div_one] at hB
    calc
      _ ≤ X ^ (-(3 * ε.re)) * 24 := mul_le_mul_of_nonneg_left hB (by positivity)
      _ ≤ _ := by
        rw [mul_comm _ (24 : ℝ)]
        gcongr
        exact hpow X hX (by nlinarith [mul_le_mul_of_nonneg_left hyx hX.le])
  · have hXY : 0 < X / Y := div_pos hX hY
    have he := i12Phi0_mul_mul ε hY hXY (by norm_num : (0 : ℝ) < 1)
    rw [mul_one, show Y * (X / Y) = X by field_simp [hY.ne']] at he
    rw [he, norm_mul, norm_cpow_eq_rpow_re_of_pos hY, hRe]
    have hB := norm_i12Phi0_le_right hε hXY (by norm_num : (0 : ℝ) < 1)
      ((div_le_one hY).2 hxy) le_rfl
    rw [Real.sqrt_one, div_one] at hB
    calc
      _ ≤ Y ^ (-(3 * ε.re)) * 24 := mul_le_mul_of_nonneg_left hB (by positivity)
      _ ≤ _ := by
        rw [mul_comm _ (24 : ℝ)]
        gcongr
        exact hpow Y hY (by nlinarith [mul_le_mul_of_nonneg_left hxy hY.le])

private noncomputable def i12HSR1Maj (e c t u : ℝ) : ℝ :=
  24 * (c ^ (e / 2 - 1) * ((t ^ (e / 2 - 1) * (1 - t) ^ (-e)) *
    (u * (1 - u)) ^ (-e / 2)))

private theorem i12HSR1Maj_eq {e c t u : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    i12HSR1Maj e c t u =
      ((c * t) ^ (2 * e - 1) * (1 - t) ^ (-e) * (u * (1 - u)) ^ e) *
        (24 * (((c * t) * (u * (1 - u))) ^ (-(3 * e) / 2))) := by
  have hU : 0 < u * (1 - u) := mul_pos hu.1 (sub_pos.mpr hu.2)
  rw [Real.mul_rpow (mul_nonneg hc.le ht.le) hU.le]
  calc
    _ = 24 * (((c * t) ^ (2 * e - 1 + -(3 * e) / 2)) *
        (1 - t) ^ (-e) * (u * (1 - u)) ^ (e + -(3 * e) / 2)) := by
      rw [show 2 * e - 1 + -(3 * e) / 2 = e / 2 - 1 by ring,
        show e + -(3 * e) / 2 = -e / 2 by ring, Real.mul_rpow hc.le ht.le, i12HSR1Maj]
      ring
    _ = _ := by
      rw [Real.rpow_add (mul_pos hc ht), Real.rpow_add hU]
      ring

private theorem i12HS_norm_Wt (ε : ℂ) {c t u : ℝ} (hc : 0 < c)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ‖i12Wt ε c t u‖ = (c * t) ^ (2 * ε.re - 1) * (1 - t) ^ (-ε.re) *
      (u * (1 - u)) ^ ε.re := by
  simp only [i12Wt, norm_mul, norm_cpow_eq_rpow_re_of_pos (mul_pos hc ht.1),
    norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht.2),
    norm_cpow_eq_rpow_re_of_pos (mul_pos hu.1 (sub_pos.mpr hu.2)),
    sub_re, neg_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]

private theorem norm_i12HSR1Negative_le {ε : ℂ} (hε : ‖ε‖ < 1 / 100) (hε₀ : 0 ≤ ε.re)
    {c t u : ℝ} (hc : 0 < c) (ht : t ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ‖i12HSR1Negative ε c t u‖ ≤ i12HSR1Maj ε.re c t u := by
  rw [i12HSR1Negative, norm_mul, i12HSR1Maj_eq hc ht.1 hu, ← i12HS_norm_Wt ε hc ht hu,
    ← show u * t * ((1 - u) * c) = (c * t) * (u * (1 - u)) by ring]
  exact mul_le_mul_of_nonneg_left (i12HS_norm_Phi0_prod hε hε₀ (mul_pos hu.1 ht.1)
    (mul_pos (sub_pos.mpr hu.2) hc)) (norm_nonneg _)

private theorem norm_i12HSR1Positive_le {ε : ℂ} (hε : ‖ε‖ < 1 / 100) (hε₀ : 0 ≤ ε.re)
    {c t u : ℝ} (hc : 0 < c) (ht : t ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ‖i12HSR1Positive ε c t u‖ ≤ i12HSR1Maj ε.re c t u := by
  have hU : 0 < u * (1 - u) := mul_pos hu.1 (sub_pos.mpr hu.2)
  have hP : 0 < 1 - u * t := by nlinarith [mul_lt_mul_of_pos_left ht.2 hu.1, hu.2]
  have hP₁ : 1 - u * t ≤ 1 := by linarith [mul_nonneg hu.1.le ht.1.le]
  have hR : ε.re < 1 / 100 := (le_abs_self _).trans_lt ((abs_re_le_norm ε).trans_lt hε)
  have h := i12HS_norm_Phi0_prod hε hε₀ (div_pos (mul_pos hu.1 ht.1) hP)
    (mul_pos (sub_pos.mpr hu.2) hc)
  have hPow : (1 - u * t) ^ (1 - 3 * ε.re) *
      (((c * t) * (u * (1 - u))) / (1 - u * t)) ^ (-(3 * ε.re) / 2) ≤
      ((c * t) * (u * (1 - u))) ^ (-(3 * ε.re) / 2) := by
    rw [Real.div_rpow (mul_nonneg (mul_nonneg hc.le ht.1.le) hU.le) hP.le,
      div_eq_mul_inv, ← Real.rpow_neg hP.le, mul_left_comm, ← Real.rpow_add hP]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (mul_nonneg (mul_nonneg hc.le ht.1.le) hU.le) _)
      (Real.rpow_le_one hP.le hP₁ (by linarith))
  rw [i12HSR1Positive, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hP, i12HSR1Maj_eq hc ht.1 hu,
    ← i12HS_norm_Wt ε hc ht hu]
  simp only [sub_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
  have hEq : u * t / (1 - u * t) * ((1 - u) * c) =
      ((c * t) * (u * (1 - u))) / (1 - u * t) := by ring
  rw [hEq] at h
  calc
    _ ≤ ‖i12Wt ε c t u‖ * (1 - u * t) ^ (1 - 3 * ε.re) *
        (24 * (((c * t) * (u * (1 - u))) / (1 - u * t)) ^ (-(3 * ε.re) / 2)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = ‖i12Wt ε c t u‖ * (24 * ((1 - u * t) ^ (1 - 3 * ε.re) *
        (((c * t) * (u * (1 - u))) / (1 - u * t)) ^ (-(3 * ε.re) / 2))) := by ring
    _ ≤ _ := by gcongr

private theorem integrableOn_i12HSR1Maj {e : ℝ} (he : 0 < e) (h₁ : e < 1 / 100) :
    IntegrableOn (fun z : ℝ × ℝ × ℝ => i12HSR1Maj e (z.1 * (1 - z.1)) z.2.1 z.2.2)
      i12Cube := by
  have HB (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
      IntegrableOn (fun y : ℝ => y ^ a * (1 - y) ^ b) (Ioo 0 1) := by
    have h : IntegrableOn (fun y : ℝ => ‖(y : ℂ) ^ (a : ℂ) *
        ((1 - y : ℝ) : ℂ) ^ (b : ℂ)‖) (Ioo 0 1) :=
      (i12HS_beta_unit (p := (a : ℂ)) (q := (b : ℂ)) (by simpa using ha)
      (by simpa using hb)).1.norm
    refine h.congr_fun ?_ measurableSet_Ioo
    intro y hy
    dsimp only
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hy.1,
      norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hy.2), ofReal_re, ofReal_re]
  have H (a : ℝ) (ha : -1 < a) :
      IntegrableOn (fun y : ℝ => (y * (1 - y)) ^ a) (Ioo 0 1) := by
    refine (HB a a ha ha).congr_fun ?_ measurableSet_Ioo
    intro y hy
    exact (Real.mul_rpow hy.1.le (sub_pos.mpr hy.2).le).symm
  have hy : IntegrableOn (fun y : ℝ => (y * (1 - y)) ^ (e / 2 - 1)) (Ioo 0 1) :=
    H _ (by linarith)
  have ht : IntegrableOn (fun t : ℝ => t ^ (e / 2 - 1) * (1 - t) ^ (-e)) (Ioo 0 1) :=
    HB _ _ (by linarith) (by linarith)
  have hu : IntegrableOn (fun u : ℝ => (u * (1 - u)) ^ (-e / 2)) (Ioo 0 1) :=
    H _ (by linarith)
  unfold i12Cube IntegrableOn i12HSR1Maj
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  exact (hy.mul_prod (ht.mul_prod hu)).const_mul 24

/-- On the positive regulator strip the two separated `Φ₀` terms in `R₁`
are both absolutely integrable on the cube. -/
theorem integrableOn_i12HSR1Phi0_terms {ε : ℂ} (hε : ‖ε‖ < 1 / 100) (hε₀ : 0 < ε.re) :
    IntegrableOn (fun z : ℝ × ℝ × ℝ => i12HSR1Positive ε (z.1 * (1 - z.1)) z.2.1 z.2.2)
      i12Cube ∧
    IntegrableOn (fun z : ℝ × ℝ × ℝ => i12HSR1Negative ε (z.1 * (1 - z.1)) z.2.1 z.2.2)
      i12Cube := by
  have hR : ε.re < 1 / 100 := (le_abs_self _).trans_lt ((abs_re_le_norm ε).trans_lt hε)
  have hMaj := integrableOn_i12HSR1Maj hε₀ hR
  have hs : MeasurableSet i12Cube :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  constructor
  · refine hMaj.mono' ?_ ((ae_restrict_iff' hs).2 (ae_of_all _ fun z hz => ?_))
    · have h : Measurable (fun z : ℝ × ℝ × ℝ =>
          i12HSR1Positive ε (z.1 * (1 - z.1)) z.2.1 z.2.2) := by
        unfold i12HSR1Positive i12Wt i12Phi0
        fun_prop
      exact h.aestronglyMeasurable
    · exact norm_i12HSR1Positive_le hε hε₀.le
        (mul_pos hz.1.1 (sub_pos.mpr hz.1.2)) hz.2.1 hz.2.2
  · refine hMaj.mono' ?_ ((ae_restrict_iff' hs).2 (ae_of_all _ fun z hz => ?_))
    · have h : Measurable (fun z : ℝ × ℝ × ℝ =>
          i12HSR1Negative ε (z.1 * (1 - z.1)) z.2.1 z.2.2) := by
        unfold i12HSR1Negative i12Wt i12Phi0
        fun_prop
      exact h.aestronglyMeasurable
    · exact norm_i12HSR1Negative_le hε hε₀.le
        (mul_pos hz.1.1 (sub_pos.mpr hz.1.2)) hz.2.1 hz.2.2

end QED.ThreeLoopD
