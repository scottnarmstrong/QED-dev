/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI9Def
import QED.ThreeLoopD.SetDMastersI9Analytic
import QED.DimReg.BetaPrimeNested
import QED.DimReg.OneLoopBridge

/-!
# The unsubtracted I₉ integral on a strip

The polynomial in `QED/ThreeLoopD/SetDMastersI9Def.lean` is bounded above
by one and below by the product of the last two parameters. The lower
bound controls the change of sign of the polynomial exponent.
-/

public section

open Complex Filter Metric MeasureTheory Set QED.DimReg

namespace QED.ThreeLoopD

private abbrev i9Cube : Set (ℝ × ℝ × ℝ) := Ioo 0 1 ×ˢ (Ioo 0 1 ×ˢ Ioo 0 1)

private noncomputable def i9Density (ε : ℂ) (z : ℝ × ℝ × ℝ) : ℂ :=
  i9Wt ε z.1 z.2.1 * i9WtY ε z.2.2 * (i9Poly z.1 z.2.1 z.2.2 : ℂ) ^ (1 - 3 * ε)

private noncomputable def i9Majorant (a b : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  (z.1 * (1 - z.1)) ^ (2 * a - 1) * (z.2.1 ^ min (2 * a - 1) (-b) *
    (z.2.2 ^ min (a - 1) (-2 * b) * (1 - z.2.2) ^ (a - 1)))

private theorem i9Poly_bounds {x w y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) : w * y ≤ i9Poly x w y ∧ i9Poly x w y ≤ 1 := by
  let c := x * (1 - x)
  have hc : 0 < c := i9_c_pos hx
  have hc₁ : c ≤ 1 := (i9_c_le x).trans (by norm_num)
  change w * y ≤ c * (1 - w) ^ 2 + w * y ∧ c * (1 - w) ^ 2 + w * y ≤ 1
  refine ⟨le_add_of_nonneg_left (mul_nonneg hc.le (sq_nonneg _)), ?_⟩
  have hs : (1 - w) ^ 2 ≤ 1 - w := by nlinarith [mul_nonneg hw.1.le (sub_nonneg.mpr hw.2.le)]
  calc
    _ ≤ 1 * (1 - w) ^ 2 + w * 1 :=
      add_le_add (mul_le_mul_of_nonneg_right hc₁ (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hy.2.le hw.1.le)
    _ ≤ 1 := by linarith

private theorem i9Density_norm_le {ε : ℂ} {a b : ℝ} (ha : a ≤ ε.re) (hb : ε.re ≤ b)
    {z : ℝ × ℝ × ℝ} (hz : z ∈ i9Cube) : ‖i9Density ε z‖ ≤ i9Majorant a b z := by
  let c := z.1 * (1 - z.1)
  let w := z.2.1
  let y := z.2.2
  let p := i9Poly z.1 w y
  have hc : 0 < c := i9_c_pos hz.1
  have hc₁ : c ≤ 1 := (i9_c_le z.1).trans (by norm_num)
  have hw : w ∈ Ioo (0 : ℝ) 1 := hz.2.1
  have hy : y ∈ Ioo (0 : ℝ) 1 := hz.2.2
  have hy' : 0 < 1 - y := sub_pos.mpr hy.2
  obtain ⟨hp₀, hp₁⟩ := i9Poly_bounds hz.1 hw hy
  have hp : 0 < p := (mul_pos hw.1 hy.1).trans_le hp₀
  change ‖((c : ℂ) ^ (2 * ε - 1) * (w : ℂ) ^ (2 * ε - 1)) *
    ((y : ℂ) ^ (ε - 1) * ((1 - y : ℝ) : ℂ) ^ (ε - 1)) * (p : ℂ) ^ (1 - 3 * ε)‖ ≤ _
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hc,
    norm_cpow_eq_rpow_re_of_pos hw.1, norm_cpow_eq_rpow_re_of_pos hy.1,
    norm_cpow_eq_rpow_re_of_pos hy', norm_cpow_eq_rpow_re_of_pos hp]
  simp only [sub_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
  let s := ε.re
  change c ^ (2 * s - 1) * w ^ (2 * s - 1) * (y ^ (s - 1) * (1 - y) ^ (s - 1)) *
    p ^ (1 - 3 * s) ≤ _
  have E {t u v : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (h : u ≤ v) : t ^ v ≤ t ^ u :=
    Real.rpow_le_rpow_of_exponent_ge ht ht' h
  have hc' := E hc hc₁ (show 2 * a - 1 ≤ 2 * s - 1 by linarith)
  have hy₀ := E hy' (show 1 - y ≤ 1 by linarith [hy.1]) (show a - 1 ≤ s - 1 by linarith)
  have hnon (u v : ℝ) : 0 ≤ w ^ u * (y ^ v * (1 - y) ^ (s - 1)) :=
    mul_nonneg (Real.rpow_nonneg hw.1.le _) (mul_nonneg (Real.rpow_nonneg hy.1.le _)
      (Real.rpow_nonneg hy'.le _))
  have hbase : 0 ≤ c ^ (2 * s - 1) * w ^ (2 * s - 1) *
      (y ^ (s - 1) * (1 - y) ^ (s - 1)) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hw.1.le _))
      (mul_nonneg (Real.rpow_nonneg hy.1.le _) (Real.rpow_nonneg hy'.le _))
  have bound {u v : ℝ} (hu : min (2 * a - 1) (-b) ≤ u)
      (hv : min (a - 1) (-2 * b) ≤ v) :
      c ^ (2 * s - 1) * (w ^ u * (y ^ v * (1 - y) ^ (s - 1))) ≤ i9Majorant a b z := by
    exact mul_le_mul hc' (mul_le_mul (E hw.1 hw.2.le hu)
      (mul_le_mul (E hy.1 hy.2.le hv) hy₀ (Real.rpow_nonneg hy'.le _)
        (Real.rpow_nonneg hy.1.le _))
      (mul_nonneg (Real.rpow_nonneg hy.1.le _) (Real.rpow_nonneg hy'.le _))
      (Real.rpow_nonneg hw.1.le _)) (hnon u v) (Real.rpow_nonneg hc.le _)
  by_cases hs : 0 ≤ 1 - 3 * s
  · have hP := Real.rpow_le_one hp.le hp₁ hs
    calc
      _ ≤ (c ^ (2 * s - 1) * w ^ (2 * s - 1)) *
          (y ^ (s - 1) * (1 - y) ^ (s - 1)) := mul_le_of_le_one_right hbase hP
      _ = c ^ (2 * s - 1) * (w ^ (2 * s - 1) * (y ^ (s - 1) * (1 - y) ^ (s - 1))) := by ring
      _ ≤ _ := bound ((min_le_left _ _).trans (by linarith))
        ((min_le_left _ _).trans (by linarith))
  · have hP : p ^ (1 - 3 * s) ≤ (w * y) ^ (1 - 3 * s) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hw.1 hy.1) hp₀ (le_of_not_ge hs)
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hP hbase
      _ = c ^ (2 * s - 1) * (w ^ (-s) * (y ^ (-2 * s) * (1 - y) ^ (s - 1))) := by
        rw [Real.mul_rpow hw.1.le hy.1.le, ← show 2 * s - 1 + (1 - 3 * s) = -s by ring,
          ← show s - 1 + (1 - 3 * s) = -2 * s by ring, Real.rpow_add hw.1, Real.rpow_add hy.1]
        ring
      _ ≤ _ := bound ((min_le_right _ _).trans (by linarith))
        ((min_le_right _ _).trans (by linarith))

private theorem i9Majorant_integrable {a b : ℝ} (ha : 0 < a) (hb : b < 1 / 2) :
    IntegrableOn (i9Majorant a b) i9Cube := by
  have hA := integrableOn_mul_one_sub_rpow_Ioo (show -1 < 2 * a - 1 by linarith)
  have hB := integrableOn_rpow_Ioo (show -1 < min (2 * a - 1) (-b) by
    rw [lt_min_iff]; constructor <;> linarith)
  have hF : IntegrableOn (fun y : ℝ => y ^ min (a - 1) (-2 * b) * (1 - y) ^ (a - 1))
      (Ioo 0 1) := by
    let m := min (a - 1) (-2 * b)
    have hm : -1 < m := lt_min (by linarith) (by linarith)
    have h := integrableOn_mul_one_sub_rpow_Ioo hm
    refine h.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy => ?_)
    have hy' : 0 < 1 - y := sub_pos.mpr hy.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hy.1.le _)
      (Real.rpow_nonneg hy'.le _)), Real.mul_rpow hy.1.le hy'.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hy'
      (sub_le_self _ hy.1.le) (min_le_left _ _)) (Real.rpow_nonneg hy.1.le _)
  unfold IntegrableOn i9Cube
  rw [volume_restrict_prod3]
  exact hA.mul_prod (hB.mul_prod hF)

/-- The unsubtracted I₉ integral is absolutely convergent on the positive strip below one half. -/
theorem d8_i9Density_integrable {ε : ℂ} (ha : 0 < ε.re) (hb : ε.re < 1 / 2) :
    IntegrableOn (fun z : ℝ × ℝ × ℝ => i9Wt ε z.1 z.2.1 * i9WtY ε z.2.2 *
      (i9Poly z.1 z.2.1 z.2.2 : ℂ) ^ (1 - 3 * ε))
      (Ioo 0 1 ×ˢ (Ioo 0 1 ×ˢ Ioo 0 1)) := by
  have hM : Measurable (i9Density ε) := by
    unfold i9Density i9Wt i9WtY i9Poly
    fun_prop
  refine (i9Majorant_integrable ha hb).mono' hM.aestronglyMeasurable
    (ae_restrict_of_forall_mem (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
      fun z hz => i9Density_norm_le le_rfl le_rfl hz)

/-- The unsubtracted I₉ integral is analytic on the positive strip below one half. -/
theorem d8_analyticAt_i9Feyn {ε : ℂ} (ha : 0 < ε.re) (hb : ε.re < 1 / 2) :
    AnalyticAt ℂ i9Feyn ε := by
  let S : Set ℂ := {z | 0 < z.re ∧ z.re < 1 / 2}
  have hS : IsOpen S := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)
  apply DifferentiableOn.analyticAt (s := S) ?_ (hS.mem_nhds ⟨ha, hb⟩)
  intro w hw
  change 0 < w.re ∧ w.re < 1 / 2 at hw
  let R := min (w.re / 2) ((1 / 2 - w.re) / 2)
  have hR : 0 < R := lt_min (by linarith [hw.1]) (by linarith [hw.2])
  have ha' : 0 < w.re - R := by linarith [min_le_left (w.re / 2) ((1 / 2 - w.re) / 2), hw.1]
  have hb' : w.re + R < 1 / 2 := by
    linarith [min_le_right (w.re / 2) ((1 / 2 - w.re) / 2), hw.2]
  have hm : MeasurableSet i9Cube :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  apply DifferentiableAt.differentiableWithinAt
  change DifferentiableAt ℂ (fun ω => ∫ z in i9Cube, i9Density ω z) w
  refine differentiableAt_integral_of_holomorphic hR (b := i9Majorant (w.re - R) (w.re + R))
    (i9Majorant_integrable ha' hb') (fun ω _ => ?_) ?_ ?_
  · have h : Measurable (i9Density ω) := by unfold i9Density i9Wt i9WtY i9Poly; fun_prop
    exact h.aestronglyMeasurable
  · refine ae_restrict_of_forall_mem hm fun z hz ω hω => ?_
    have he := (abs_re_le_norm (ω - w)).trans_lt (by rwa [mem_ball, dist_eq_norm] at hω)
    rw [sub_re, abs_sub_lt_iff] at he
    exact i9Density_norm_le (by linarith [he.2]) (by linarith [he.1]) hz
  · refine ae_restrict_of_forall_mem hm fun z hz ω _ => ?_
    have hp := (mul_pos hz.2.1.1 hz.2.2.1).trans_le (i9Poly_bounds hz.1 hz.2.1 hz.2.2).1
    have hP : Differentiable ℂ (fun u : ℂ => (i9Poly z.1 z.2.1 z.2.2 : ℂ) ^ (1 - 3 * u)) :=
      Differentiable.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr hp.ne'))
    exact (((differentiableAt_i9Wt (i9_c_pos hz.1) hz.2.1.1 ω).mul
      (differentiableAt_i9WtY hz.2.2 ω)).mul hP.differentiableAt).differentiableWithinAt

end QED.ThreeLoopD
