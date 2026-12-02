/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadKCov
import QED.ThreeLoopD.SetDMastersI12RestSector

/-!
# Set (d), master I₁₂: bounds for the quadratic moments

The endpoint subtraction gains one power of (1-sigma^2). This
gives integrable derivatives and vanishing boundary terms for the
two contiguous identities of the quadratic beta moments.
-/

public section

open Set Filter MeasureTheory Complex
open scoped Topology

namespace QED.ThreeLoopD

/-- Power of (1-sigma^2) in the beta weight. -/
@[expose] noncomputable def i12HSBadKWeight (b : ℂ) (σ : ℝ) : ℂ :=
  ((i12HSBadKUnit σ : ℝ) : ℂ) ^ b

/-- Power of (1-x^2 sigma^2) in the quadratic moment. -/
@[expose] noncomputable def i12HSBadKPower (a : ℂ) (x σ : ℝ) : ℂ :=
  ((i12HSBadKQuadratic x σ : ℝ) : ℂ) ^ a

/-- Quadratic power with its value at (sigma=1) removed. -/
@[expose] noncomputable def i12HSBadKDifference (a : ℂ) (x σ : ℝ) : ℂ :=
  i12HSBadKPower a x σ - i12HSBadKWeight a x

/-- Bounds for the beta base and the quadratic base on the closed interval. -/
theorem i12HSBadK_base_bounds {x σ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hs : σ ∈ Icc (0 : ℝ) 1) :
    0 < i12HSBadKUnit x ∧ i12HSBadKUnit x ≤ i12HSBadKQuadratic x σ ∧
      i12HSBadKQuadratic x σ ≤ 1 := by
  have hx2 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
  have hs2 : σ ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  unfold i12HSBadKUnit i12HSBadKQuadratic
  exact ⟨sub_pos.mpr hx2, sub_le_sub_left (mul_le_of_le_one_right (sq_nonneg x) hs2) _,
    sub_le_self _ (mul_nonneg (sq_nonneg x) (sq_nonneg σ))⟩

theorem i12HSBadKUnit_pos {σ : ℝ} (hs : σ ∈ Ioo (0 : ℝ) 1) : 0 < i12HSBadKUnit σ := by
  unfold i12HSBadKUnit
  nlinarith [hs.1, hs.2]

theorem i12HSBadKUnit_le_one (σ : ℝ) : i12HSBadKUnit σ ≤ 1 := by
  unfold i12HSBadKUnit
  linarith [sq_nonneg σ]

/-- Beta weight integrability throughout its convergence half-plane. -/
theorem integrableOn_i12HSBadKWeight {b : ℂ} (hb : -1 < b.re) :
    IntegrableOn (i12HSBadKWeight b) (Ioo 0 1) := by
  have hm : Measurable (i12HSBadKWeight b) := by
    unfold i12HSBadKWeight i12HSBadKUnit
    fun_prop
  by_cases hn : 0 ≤ b.re
  · have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 1) := integrableOn_const (by simp)
    exact hi.mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun σ hs => by
        unfold i12HSBadKWeight
        rw [norm_cpow_eq_rpow_re_of_pos (i12HSBadKUnit_pos hs)]
        exact Real.rpow_le_one (i12HSBadKUnit_pos hs).le (i12HSBadKUnit_le_one σ) hn)
  · have hi : IntervalIntegrable (fun y : ℝ => y ^ b.re) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' hb
    have hh := hi.comp_sub_left 1
    have hh' : IntegrableOn (fun σ : ℝ => (1 - σ) ^ b.re) (Ioo 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (by simpa using hh.symm)
    exact hh'.mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun σ hs => by
        unfold i12HSBadKWeight
        rw [norm_cpow_eq_rpow_re_of_pos (i12HSBadKUnit_pos hs)]
        exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2)
          (by unfold i12HSBadKUnit; nlinarith [hs.1, hs.2]) (le_of_not_ge hn))

/-- Uniform power bound in the angular coordinate at fixed scale. -/
theorem norm_i12HSBadKPower_le (a : ℂ) {x σ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hs : σ ∈ Ioo (0 : ℝ) 1) :
    ‖i12HSBadKPower a x σ‖ ≤ 1 + (i12HSBadKUnit x) ^ a.re := by
  obtain ⟨hq, hg, hg₁⟩ := i12HSBadK_base_bounds hx (Ioo_subset_Icc_self hs)
  rw [i12HSBadKPower, norm_cpow_eq_rpow_re_of_pos (hq.trans_le hg)]
  by_cases hn : 0 ≤ a.re
  · exact (Real.rpow_le_one (hq.trans_le hg).le hg₁ hn).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hq.le _))
  · exact (Real.rpow_le_rpow_of_nonpos hq hg (le_of_not_ge hn)).trans
      (le_add_of_nonneg_left zero_le_one)

/-- The endpoint power difference carries one vanishing factor of the beta base. -/
theorem norm_i12HSBadKDifference_le {a : ℂ} (ha : a.re ≤ 1)
    {x σ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hs : σ ∈ Ioo (0 : ℝ) 1) :
    ‖i12HSBadKDifference a x σ‖ ≤
      (‖a‖ * x ^ 2 * (i12HSBadKUnit x) ^ (a.re - 1)) * i12HSBadKUnit σ := by
  obtain ⟨hq, hg, -⟩ := i12HSBadK_base_bounds hx (Ioo_subset_Icc_self hs)
  have he : i12HSBadKQuadratic x σ - i12HSBadKUnit x = x ^ 2 * i12HSBadKUnit σ := by
    unfold i12HSBadKQuadratic i12HSBadKUnit
    ring
  unfold i12HSBadKDifference i12HSBadKPower i12HSBadKWeight
  exact (i12_norm_cpow_sub_le_lip hq le_rfl hg ha).trans_eq (by rw [he]; ring)

/-- Integrability of the ordinary quadratic moment. -/
theorem integrableOn_i12HSBadKMoment {b : ℂ} (hb : -1 < b.re) (a : ℂ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun σ => i12HSBadKWeight b σ * i12HSBadKPower a x σ) (Ioo 0 1) := by
  have hm : Measurable (fun σ => i12HSBadKWeight b σ * i12HSBadKPower a x σ) := by
    unfold i12HSBadKWeight i12HSBadKPower i12HSBadKUnit i12HSBadKQuadratic
    fun_prop
  exact ((integrableOn_i12HSBadKWeight hb).norm.mul_const
    (1 + (i12HSBadKUnit x) ^ a.re)).mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun σ hs => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_i12HSBadKPower_le a hx hs) (norm_nonneg _))

/-- Integrability with an additional angular square. -/
theorem integrableOn_i12HSBadKMoment_sq {b : ℂ} (hb : -1 < b.re) (a : ℂ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun σ => ((σ ^ 2 : ℝ) : ℂ) * i12HSBadKWeight b σ *
      i12HSBadKPower a x σ) (Ioo 0 1) := by
  have hm : Measurable (fun σ => ((σ ^ 2 : ℝ) : ℂ) * i12HSBadKWeight b σ *
      i12HSBadKPower a x σ) := by
    unfold i12HSBadKWeight i12HSBadKPower i12HSBadKUnit i12HSBadKQuadratic
    fun_prop
  exact (integrableOn_i12HSBadKMoment hb a hx).norm.mono' hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun σ hs => by
      rw [mul_assoc, norm_mul, norm_real, Real.norm_of_nonneg (sq_nonneg σ)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [hs.1, hs.2]))

/-- The subtracted quadratic moment converges one exponent further than the ordinary moment. -/
theorem integrableOn_i12HSBadKDelta {b a : ℂ} (hb : -2 < b.re) (ha : a.re ≤ 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun σ => i12HSBadKWeight b σ * i12HSBadKDifference a x σ) (Ioo 0 1) := by
  let C := ‖a‖ * x ^ 2 * (i12HSBadKUnit x) ^ (a.re - 1)
  have hb' : -1 < (b + 1).re := by simp; linarith
  have hm : Measurable (fun σ => i12HSBadKWeight b σ * i12HSBadKDifference a x σ) := by
    unfold i12HSBadKDifference i12HSBadKWeight i12HSBadKPower i12HSBadKUnit i12HSBadKQuadratic
    fun_prop
  refine ((integrableOn_i12HSBadKWeight hb').norm.const_mul C).mono' hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun σ hs => ?_)
  let t := i12HSBadKUnit σ
  have ht := i12HSBadKUnit_pos hs
  change ‖(t : ℂ) ^ b * i12HSBadKDifference a x σ‖ ≤ C * ‖(t : ℂ) ^ (b + 1)‖
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_cpow_eq_rpow_re_of_pos ht,
    add_re, one_re, Real.rpow_add_one ht.ne']
  calc
    _ ≤ t ^ b.re * (C * t) := mul_le_mul_of_nonneg_left
      (norm_i12HSBadKDifference_le ha hx hs) (Real.rpow_nonneg ht.le _)
    _ = _ := by ring

/-- Real derivative of a complex power of a positive differentiable base. -/
theorem i12HSBad_hasDerivAt_cpow_real {f : ℝ → ℝ} {a d : ℝ} (hf : HasDerivAt f d a)
    (hp : 0 < f a) (b : ℂ) :
    HasDerivAt (fun t => (f t : ℂ) ^ b) ((d : ℂ) * (b * (f a : ℂ) ^ (b - 1))) a := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [cpow_zero, zero_mul, mul_zero]
    exact hasDerivAt_const _ _
  · simpa only [Complex.real_smul, Function.comp_def] using
      (hasDerivAt_ofReal_cpow_const hp.ne' hb).scomp a hf

end QED.ThreeLoopD
