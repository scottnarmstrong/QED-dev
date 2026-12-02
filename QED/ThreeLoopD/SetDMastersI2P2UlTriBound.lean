/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlSlice
import QED.ThreeLoopD.SetDMastersI2P2UlLogPair
import QED.ThreeLoopD.SetDMastersI2P1FWS
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrable angular majorant on each shifted-photon slice

After integrating in the second simplex coordinate, the possible
divergences are logarithms of a quadratic. Below its discriminant
threshold the quadratic factors into two affine terms, whose squared
logarithms are integrable. Above the threshold the logarithm is bounded.
-/

public section

open Set Real MeasureTheory Filter
open scoped Interval

namespace QED.ThreeLoopD

/-- Admissible simplex at fixed shifted photon variable. -/
@[expose] def i2P2UlTri (q : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 (1-p.1) ∧ p.1*p.2/(p.1+p.2) < q}

theorem measurableSet_i2P2UlTri (q : ℝ) : MeasurableSet (i2P2UlTri q) :=
  (measurableSet_Ioo.preimage measurable_fst).inter
    (((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_const.sub measurable_fst))).inter
      (measurableSet_lt ((measurable_fst.mul measurable_snd).div
        (measurable_fst.add measurable_snd)) measurable_const))

theorem i2P2Ul_tri_s_pos {q u v : ℝ} (h : (u,v) ∈ i2P2UlTri q) : 0 < q-u*v := by
  obtain ⟨hu, hv, hq⟩ := h
  have hUV := mul_pos hu.1 hv.1
  have hd := add_pos hu.1 hv.1
  have hlt : u*v < u*v/(u+v) := by
    rw [lt_div_iff₀ hd]
    nlinarith only [mul_pos hUV (sub_pos.mpr hv.2)]
  exact sub_pos.mpr (hlt.trans hq)

/-- Positive majorant for the separated angular terms at fixed `q`. -/
@[expose] noncomputable def i2P2Ul_triBound (q C : ℝ) : ℝ × ℝ → ℝ :=
  (i2P2UlTri q).indicator fun p =>
    (C+|log (q-p.1*p.2)|)/(q-p.1*p.2)

private theorem i2P2Ul_endpoint_lower {q u : ℝ} (hq : 0 < q) (hu : u ∈ Ioo (0 : ℝ) 1) :
    q/(q+1) * |q-u*(1-u)| ≤ q-u*i2P2Ul_V q u := by
  have hq1 : 0 < q+1 := by positivity
  have hu0 := hu.1
  unfold i2P2Ul_V
  split_ifs with h
  · have hd : 0 < u-q := by nlinarith [sq_pos_of_pos hu0]
    rw [abs_of_neg (sub_neg.mpr h)]
    have he : q-u*(q*u/(u-q)) = q*(u*(1-u)-q)/(u-q) := by
      field_simp [hd.ne']
      ring
    rw [he, div_mul_eq_mul_div, neg_sub]
    exact div_le_div_of_nonneg_left (mul_nonneg hq.le (sub_nonneg.mpr h.le)) hd
      (by linarith [hu.2])
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))]
    exact mul_le_of_le_one_left (sub_nonneg.mpr (le_of_not_gt h))
      ((div_le_one hq1).2 (by linarith))

private theorem i2P2Ul_quad_log_square (q : ℝ) :
    IntegrableOn (fun u : ℝ => log (q-u*(1-u))^2) (Ioo 0 1) := by
  rcases le_or_gt q (1/4) with hq | hq
  · let d := sqrt (1-4*q)
    let l := (1-d)/2
    let r := (1+d)/2
    have hs : d^2 = 1-4*q := sq_sqrt (by linarith)
    have hfact (u : ℝ) : q-u*(1-u) = (u-l)*(u-r) := by
      unfold l r
      nlinarith only [hs]
    have hi (a : ℝ) : IntegrableOn (fun u => log (u-a)^2) (Ioo 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
        (intervalIntegrable_i2P2Ul_log_sq a 0 1)
    have hl := (hi l).add (hi r)
    refine (hl.const_mul 2).mono' (by fun_prop : Measurable
      (fun u : ℝ => log (q-u*(1-u))^2)).aestronglyMeasurable ?_
    have he : ∀ᵐ u : ℝ, u ≠ l ∧ u ≠ r :=
      (by simp [ae_iff] : ∀ᵐ u : ℝ, u ≠ l).and (by simp [ae_iff])
    filter_upwards [ae_restrict_of_ae he] with u hu
    change ‖log (q-u*(1-u))^2‖ ≤ 2*(log (u-l)^2 + log (u-r)^2)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hfact,
      log_mul (sub_ne_zero.mpr hu.1) (sub_ne_zero.mpr hu.2)]
    nlinarith only [sq_nonneg (log (u-l) - log (u-r))]
  · have hc : ContinuousOn (fun u : ℝ => q-u*(1-u)) (Icc 0 1) := by fun_prop
    have hpos u (_ : u ∈ Icc (0 : ℝ) 1) : 0 < q-u*(1-u) := by
      nlinarith only [hq, sq_nonneg (u-1/2)]
    exact (((hc.log fun u hu => (hpos u hu).ne').pow 2).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self

private theorem i2P2Ul_integral_majorant_slice {q u V D : ℝ} (hu : 0 < u) (hV : 0 < V)
    (hs : 0 < q-u*V) :
    (∫ v in Ioo 0 V, (D-log (q-u*v))/(q-u*v)) =
      (D*(log q-log (q-u*V)) - (log q^2-log (q-u*V)^2)/2)/u := by
  let s (v : ℝ) := q-u*v
  have hp v (hv : v ∈ Icc 0 V) : 0 < s v :=
    hs.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hv.2 hu.le) q)
  have hc : ContinuousOn s (Icc 0 V) := by unfold s; fun_prop
  have hl := hc.log fun v hv => (hp v hv).ne'
  have hi : ContinuousOn (fun v => (D-log (s v))/s v) (Icc 0 V) :=
    (continuousOn_const.sub hl).div hc (fun v hv => (hp v hv).ne')
  let F (v : ℝ) := -(D*log (s v) - log (s v)^2/2)/u
  have hd v (hv : v ∈ Icc 0 V) : HasDerivAt F ((D-log (s v))/s v) v := by
    have dS : HasDerivAt s (-u) v := by
      simpa only [s, mul_one] using ((hasDerivAt_id' v).const_mul u).const_sub q
    have dl := dS.log (hp v hv).ne'
    refine ((((dl.const_mul D).sub ((dl.pow 2).div_const 2)).neg).div_const u).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    field_simp [hu.ne', (hp v hv).ne']
    ring
  change (∫ v in Ioo 0 V, (D-log (s v))/s v) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hV.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le hV.le] using hd) (hi.intervalIntegrable_of_Icc hV.le)]
  simp only [F, s, mul_zero, sub_zero]
  ring

private theorem i2P2Ul_majorant_slice_le {q C u : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    (hu : u ∈ Ioo (0 : ℝ) 1) (he : q ≠ u*(1-u)) :
    let V := i2P2Ul_V q u
    let A := |log q| + |log (q/(q+1))| + |log (q-u*(1-u))|
    let D := C + 2*|log q|
    let B := (2/q)*(C+|log (q/2)|+|log q|)
    (∫ v in Ioo 0 V, (C+|log (q-u*v)|)/(q-u*v)) ≤
      B + (2/q)*(2*D*A+A^2/2) := by
  let V := i2P2Ul_V q u
  let r := q-u*V
  let A := |log q| + |log (q/(q+1))| + |log (q-u*(1-u))|
  let D := C + 2*|log q|
  let B := (2/q)*(C+|log (q/2)|+|log q|)
  have hA : 0 ≤ A := by unfold A; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨hV, hr⟩ := i2P2Ul_V_pos hq hu he
  have hl v (hv : v ∈ Icc 0 V) : 0 < q-u*v :=
    hr.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hv.2 hu.1.le) q)
  have hc : ContinuousOn (fun v : ℝ => q-u*v) (Icc 0 V) := by fun_prop
  have hlog := hc.log fun v hv => (hl v hv).ne'
  have hci : ContinuousOn (fun v : ℝ => (C+|log (q-u*v)|)/(q-u*v)) (Icc 0 V) :=
    ((continuousOn_const (c := C)).add hlog.abs).div hc (fun v hv => (hl v hv).ne')
  have hi : IntegrableOn (fun v : ℝ => (C+|log (q-u*v)|)/(q-u*v)) (Ioo 0 V) :=
    (hci.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hVle : V ≤ 1 := by
    have hvmax : V ≤ 1-u := by
      by_contra hn
      have hh : (V+(1-u))/2 ∈ Ioo 0 V := by
        have h1 := hu.2
        constructor <;> linarith
      have h := (i2P2Ul_V_slice hu).1 hh
      linarith [h.1.2]
    linarith [hu.1]
  have hsup v (hv : v ∈ Ioo 0 V) : q-u*v ≤ q := by
    exact sub_le_self _ (mul_nonneg hu.1.le hv.1.le)
  change (∫ v in Ioo 0 V, (C+|log (q-u*v)|)/(q-u*v)) ≤ B+(2/q)*(2*D*A+A^2/2)
  by_cases hu' : u < q/2
  · have hsmall v (hv : v ∈ Ioo 0 V) : q/2 < q-u*v := by
      have hh := (i2P2Ul_V_slice hu).1 hv
      have hv1 : v ≤ 1 := by linarith [hu.1, hh.1.2]
      nlinarith only [hu', mul_le_mul_of_nonneg_left hv1 hu.1.le]
    have hhalf : 0 < q/2 := by positivity
    have hI : IntegrableOn (fun _ : ℝ => B) (Ioo 0 V) :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hb v (hv : v ∈ Ioo 0 V) :
        (C+|log (q-u*v)|)/(q-u*v) ≤ B := by
      have hls := log_le_log hhalf (hsmall v hv).le
      have hhs := log_le_log (hhalf.trans (hsmall v hv)) (hsup v hv)
      have hh : |log (q-u*v)| ≤ |log (q/2)|+|log q| := by
        rw [abs_le]
        constructor <;> linarith [neg_abs_le (log (q/2)), le_abs_self (log q),
          abs_nonneg (log q), abs_nonneg (log (q/2))]
      calc
        _ ≤ (C+|log (q/2)|+|log q|)/(q-u*v) := div_le_div_of_nonneg_right (by linarith)
          (hhalf.trans (hsmall v hv)).le
        _ ≤ (C+|log (q/2)|+|log q|)/(q/2) :=
          div_le_div_of_nonneg_left (by positivity) hhalf (hsmall v hv).le
        _ = B := by unfold B; ring
    calc
      _ ≤ ∫ v in Ioo 0 V, B :=
        integral_mono_ae hi hI (ae_restrict_of_forall_mem measurableSet_Ioo hb)
      _ ≤ B := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hV.le, sub_zero]
        exact mul_le_of_le_one_left hB hVle
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hR : |log r| ≤ A := by
      have hr' : 0 < r := hr
      have hcoef : 0 < q/(q+1) := by positivity
      have hquad : 0 < |q-u*(1-u)| := abs_pos.mpr (sub_ne_zero.mpr he)
      have hlow := log_le_log (mul_pos hcoef hquad) (i2P2Ul_endpoint_lower hq hu)
      have hhi := log_le_log hr' (sub_le_self q (mul_nonneg hu.1.le hV.le))
      rw [log_mul hcoef.ne' hquad.ne', log_abs] at hlow
      change _ ≤ log r at hlow
      rw [abs_le]
      constructor <;> unfold A <;>
        linarith [le_abs_self (log q), neg_abs_le (log (q/(q+1))),
          neg_abs_le (log (q-u*(1-u))), abs_nonneg (log q),
          abs_nonneg (log (q/(q+1))), abs_nonneg (log (q-u*(1-u)))]
    have hqA : |log q| ≤ A := by
      unfold A
      linarith [abs_nonneg (log (q/(q+1))), abs_nonneg (log (q-u*(1-u)))]
    have hcont : ContinuousOn (fun v : ℝ => (D-log (q-u*v))/(q-u*v)) (Icc 0 V) :=
      ((continuousOn_const (c := D)).sub hlog).div hc (fun v hv => (hl v hv).ne')
    have hI : IntegrableOn (fun v : ℝ => (D-log (q-u*v))/(q-u*v)) (Ioo 0 V) :=
      (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hb v (hv : v ∈ Ioo 0 V) :
        (C+|log (q-u*v)|)/(q-u*v) ≤ (D-log (q-u*v))/(q-u*v) := by
      have hv' := hl v (Ioo_subset_Icc_self hv)
      apply div_le_div_of_nonneg_right _ hv'.le
      have hh := log_le_log hv' (hsup v hv)
      unfold D
      rcases le_or_gt 0 (log (q-u*v)) with hh' | hh'
      · rw [abs_of_nonneg hh']
        linarith [le_abs_self (log q)]
      · rw [abs_of_nonpos hh'.le]
        linarith [abs_nonneg (log q)]
    have heval := i2P2Ul_integral_majorant_slice (D := D) hu.1 hV hr
    have hqL : log q ≤ A := (le_abs_self _).trans hqA
    have hrL : -A ≤ log r := (abs_le.mp hR).1
    have hsq : log r^2 ≤ A^2 := sq_le_sq' (abs_le.mp hR).1 (abs_le.mp hR).2
    calc
      _ ≤ ∫ v in Ioo 0 V, (D-log (q-u*v))/(q-u*v) :=
        integral_mono_ae hi hI (ae_restrict_of_forall_mem measurableSet_Ioo hb)
      _ = (D*(log q-log r) - (log q^2-log r^2)/2)/u := heval
      _ ≤ (2*D*A + A^2/2)/u := by
        apply div_le_div_of_nonneg_right _ hu.1.le
        have hh := mul_le_mul_of_nonneg_left (show log q-log r ≤ 2*A by linarith) hD
        linarith [sq_nonneg (log q)]
      _ ≤ (2/q)*(2*D*A + A^2/2) := by
        rw [show (2/q)*(2*D*A+A^2/2) = (2*D*A+A^2/2)/(q/2) by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (le_of_not_gt hu')
      _ ≤ _ := le_add_of_nonneg_left hB

/-- The angular majorant is integrable over the simplex at each fixed positive `q`. -/
theorem integrable_i2P2Ul_triBound {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C) :
    Integrable (i2P2Ul_triBound q C) := by
  let a := |log q| + |log (q/(q+1))|
  let D := C + 2*|log q|
  let B := (2/q)*(C+|log (q/2)|+|log q|)
  let A (u : ℝ) := a+|log (q-u*(1-u))|
  let G (u : ℝ) := B+(2/q)*(2*D*A u+A u^2/2)
  have hm : Measurable (i2P2Ul_triBound q C) := by
    unfold i2P2Ul_triBound
    exact (by fun_prop : Measurable (fun p : ℝ × ℝ =>
      (C+|log (q-p.1*p.2)|)/(q-p.1*p.2))).indicator (measurableSet_i2P2UlTri q)
  rw [Measure.volume_eq_prod, integrable_prod_iff hm.aestronglyMeasurable]
  have hme : ∀ᵐ u : ℝ, q ≠ u*(1-u) := i2P1FWS_ae q
  have hslice u (hu : u ∈ Ioo (0 : ℝ) 1) :
      (fun v => i2P2Ul_triBound q C (u,v)) =
        (Ioo 0 (i2P2Ul_V q u)).indicator (fun v => (C+|log (q-u*v)|)/(q-u*v)) := by
    ext v
    unfold i2P2Ul_triBound
    by_cases hv : v ∈ Ioo 0 (i2P2Ul_V q u)
    · obtain ⟨ha,hb⟩ := (i2P2Ul_V_slice hu).1 hv
      rw [indicator_of_mem (show (u,v) ∈ i2P2UlTri q from ⟨hu,ha,hb⟩), indicator_of_mem hv]
    · rw [indicator_of_notMem
          (show (u,v) ∉ i2P2UlTri q from fun h => hv ((i2P2Ul_V_slice hu).2 h.2)),
        indicator_of_notMem hv]
  have hout u (hu : u ∉ Ioo (0 : ℝ) 1) (v : ℝ) : i2P2Ul_triBound q C (u,v) = 0 :=
    indicator_of_notMem (fun h => hu h.1) _
  constructor
  · filter_upwards [hme] with u he
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · obtain ⟨hV, hR⟩ := i2P2Ul_V_pos hq hu he
      rw [hslice u hu, integrable_indicator_iff measurableSet_Ioo]
      have hpos v (hv : v ∈ Icc 0 (i2P2Ul_V q u)) : 0 < q-u*v :=
        hR.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hv.2 hu.1.le) q)
      have hc : ContinuousOn (fun v => q-u*v) (Icc 0 (i2P2Ul_V q u)) := by fun_prop
      refine (((((continuousOn_const (c := C)).add
        (hc.log fun v hv => (hpos v hv).ne').abs).div hc
          (fun v hv => (hpos v hv).ne')).integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self)
    · simp only [hout u hu]
      exact integrable_zero _ _ _
  · have hC0 (c : ℝ) : IntegrableOn (fun _ : ℝ => c) (Ioo 0 1) :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hz2 := i2P2Ul_quad_log_square q
    have hz : IntegrableOn (fun u : ℝ => |log (q-u*(1-u))|) (Ioo 0 1) := by
      refine (hz2.add (hC0 1)).mono' (by fun_prop : Measurable
        (fun u : ℝ => |log (q-u*(1-u))|)).aestronglyMeasurable ?_
      filter_upwards with u
      rw [Real.norm_eq_abs, abs_abs]
      change |log (q-u*(1-u))| ≤ log (q-u*(1-u))^2+1
      nlinarith only [sq_nonneg (|log (q-u*(1-u))|-1/2), sq_abs (log (q-u*(1-u)))]
    have hA : IntegrableOn A (Ioo 0 1) := (hC0 a).add hz
    have hA2 : IntegrableOn (fun u => A u^2) (Ioo 0 1) := by
      have hi := ((hC0 (a^2)).add (hz.const_mul (2*a))).add hz2
      refine hi.congr_fun (fun u _ => ?_) measurableSet_Ioo
      change a^2 + 2*a*|log (q-u*(1-u))| + log (q-u*(1-u))^2 = A u^2
      unfold A
      rw [← sq_abs (log (q-u*(1-u)))]
      ring
    have hG : IntegrableOn G (Ioo 0 1) :=
      (hC0 B).add (((hA.const_mul (2*D)).add (hA2.div_const 2)).const_mul (2/q))
    refine (hG.integrable_indicator measurableSet_Ioo).mono'
      hm.aestronglyMeasurable.norm.integral_prod_right' ?_
    filter_upwards [hme] with u he
    have hN v : ‖i2P2Ul_triBound q C (u,v)‖ = i2P2Ul_triBound q C (u,v) := by
      rw [Real.norm_eq_abs]
      apply abs_of_nonneg
      unfold i2P2Ul_triBound
      by_cases h : (u,v) ∈ i2P2UlTri q
      · rw [indicator_of_mem h]
        exact div_nonneg (by positivity) (i2P2Ul_tri_s_pos h).le
      · rw [indicator_of_notMem h]
    simp_rw [hN]
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hu, hslice u hu, integral_indicator measurableSet_Ioo,
        Real.norm_eq_abs, abs_of_nonneg]
      · exact i2P2Ul_majorant_slice_le hq hC hu he
      · exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv =>
          div_nonneg (by positivity)
            (i2P2Ul_tri_s_pos (show (u,v) ∈ i2P2UlTri q from
              ⟨hu, (i2P2Ul_V_slice hu).1 hv⟩)).le)
    · simp only [hout u hu, integral_zero, indicator_of_notMem hu, norm_zero, le_rfl]

end QED.ThreeLoopD
