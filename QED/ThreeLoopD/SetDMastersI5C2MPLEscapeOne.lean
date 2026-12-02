/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2MPLEscape
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Endpoint values with escaping poles

A convergent word containing an escaping pole tends to zero when its
parameter tends to zero. The only convergent outer kernel which grows
at the right endpoint is the pole above one. The factor from an escaping
pole compensates its growth and gives an integrable majorant.
-/

public section

open Set Filter Topology MeasureTheory
open QED.Polylog.HPL

namespace QED.ThreeLoopD.I5C2Pole

private theorem abs_hpl_mul_half_integrable (w : List Letter) :
    IntegrableOn (fun t => (1 - t) ^ (-(1 / 2) : ℝ) * |hpl w t|) (Ioo (0 : ℝ) 1) := by
  let f := fun t => (1 - t) ^ (-(1 / 2) : ℝ) * |hpl w t|
  have hc : ContinuousOn f (Ioo 0 1) :=
    ((continuousOn_const.sub continuousOn_id).rpow_const
      (fun _ ht => Or.inl (sub_pos.mpr ht.2).ne')).mul (continuousOn_hpl w).abs
  have hintL : IntervalIntegrable f volume 0 (1 / 2) := by
    obtain ⟨C, hC, h⟩ := abs_hpl_le_rpow_neg w (δ := 1 / 2) (b := 1 / 2) (by norm_num)
      (by norm_num)
    exact intervalIntegrable_of_le_rpow (by norm_num) (by norm_num) hc (fun t ht => by
      have ht0 := ht.1
      have ht1 : 0 < 1 - t := by linarith [ht.2]
      have hpow : (1 - t) ^ (-(1 / 2) : ℝ) ≤ 2 := by
        rw [Real.rpow_neg ht1.le, inv_le_comm₀ (Real.rpow_pos_of_pos ht1 _) (by norm_num)]
        have he : (1 / 2 : ℝ) ≤ (1 - t) ^ (1 / 2 : ℝ) := by
          calc
            _ ≤ 1 - t := by linarith [ht.2]
            _ = (1 - t) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ht1 (by linarith) (by norm_num)
        simpa using he
      change abs ((1 - t) ^ (-(1 / 2) : ℝ) * |hpl w t|) ≤ (2 * C) * t ^ (-(1 / 2) : ℝ)
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul hpow (h t ht) (abs_nonneg _) (by norm_num)).trans_eq (by ring))
  have hintR : IntervalIntegrable f volume (1 / 2) 1 := by
    obtain ⟨D, hD, h⟩ := abs_hpl_le_one_sub_rpow w (ε := 1 / 4) (by norm_num)
    have hdom := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2)
      (show (-1 : ℝ) < -(3 / 4) by norm_num)).comp_sub_left 1).symm.const_mul D
    norm_num at hdom
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hdom ⊢
    have hf : ContinuousOn f (Ioo (1 / 2 : ℝ) 1) :=
      hc.mono fun _ ht => ⟨by linarith [ht.1], ht.2⟩
    refine hdom.mono' (hf.aestronglyMeasurable measurableSet_Ioo) ?_
    apply (ae_restrict_iff' measurableSet_Ioo).2
    exact ae_of_all _ fun t ht => by
      have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
      rw [Real.norm_eq_abs]
      change abs ((1 - t) ^ (-(1 / 2) : ℝ) * |hpl w t|) ≤ D * (1 - t) ^ (-(3 / 4) : ℝ)
      rw [abs_of_nonneg (by positivity)]
      calc
        _ ≤ (1 - t) ^ (-(1 / 2) : ℝ) * (D * (1 - t) ^ (-(1 / 4) : ℝ)) :=
          mul_le_mul_of_nonneg_left (h t ⟨ht.1.le, ht.2⟩) (by positivity)
        _ = _ := by
          rw [mul_left_comm, ← Real.rpow_add ht1]
          norm_num
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (hintL.trans hintR)

private theorem norm_sub_aboveOne_ge {s t : ℝ} (hs : s ∈ Ioo 0 1) :
    1 - t + s ^ 2 ≤ ‖(t : ℂ) - position s .aboveOne‖ := by
  have hs0 := hs.1
  have hs1 := hs.2
  have hsq : 0 < 1 - s ^ 2 := by nlinarith
  have h : 1 + s ^ 2 ≤ (1 - s ^ 2)⁻¹ := by
    rw [← one_div, le_div_iff₀ hsq]
    nlinarith [sq_nonneg (s ^ 2)]
  rw [position, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (by linarith : 1 - t + s ^ 2 ≤ -(t - (1 - s ^ 2)⁻¹)).trans (neg_le_abs _)

private theorem mul_norm_kernel_aboveOne_le {s t : ℝ}
    (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1) :
    s * ‖kernel s .aboveOne t‖ ≤ (1 - t) ^ (-(1 / 2) : ℝ) := by
  have hs0 := hs.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have H := norm_sub_aboveOne_ge (t := t) hs
  have hn : 0 < ‖(t : ℂ) - position s .aboveOne‖ := norm_pos_iff.mpr
    (sub_position_ne_zero hs ht .aboveOne)
  have h : s * √(1 - t) ≤ 1 - t + s ^ 2 := by
    have H := Real.sq_sqrt ht1.le
    nlinarith [sq_nonneg (s - √(1 - t)), Real.sqrt_nonneg (1 - t)]
  rw [kernel, norm_inv, ← div_eq_mul_inv, Real.rpow_neg ht1.le, Real.sqrt_eq_rpow] at *
  rw [← one_div, div_le_div_iff₀ hn (Real.rpow_pos_of_pos ht1 _), one_mul]
  exact h.trans H

private theorem escaping_word_nonzero {w : List I5C2Pole} (he : ∃ a ∈ w, Escapes a) :
    ¬AllZero (w.map shadow) := by
  obtain ⟨a, ha, he⟩ := he
  exact fun h => escaping_nonzero_shadow he (h _ (List.mem_map_of_mem ha))

private theorem escaping_head_bound {s t : ℝ} (hs : s ∈ Ioc 0 (1 / 2)) (ht : t ∈ Ioo 0 1)
    {a : I5C2Pole} {w : List I5C2Pole} (he : ∃ b ∈ a :: w, Escapes b) :
    ‖kernel s a t * iterated s w t‖ ≤
      (4 ^ (a :: w).length * s) * (a.shadow.kernel t * |hpl (w.map shadow) t|) := by
  have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_lt (by norm_num)⟩
  have hk : 0 ≤ a.shadow.kernel t :=
    (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (half_le_shadow_kernel a ht)
  rw [norm_mul]
  obtain ⟨b, hb, he⟩ := he
  rcases List.mem_cons.1 hb with rfl | hb
  · calc
      _ ≤ (4 * s * b.shadow.kernel t) * (4 ^ w.length * |hpl (w.map shadow) t|) :=
        mul_le_mul (norm_kernel_le_of_escaping hs ht he)
          (norm_iterated_le_of_normFactor_le hs' ht (normFactor_le_four hs) w)
          (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hs.1.le) hk)
      _ = _ := by rw [List.length_cons, pow_succ]; ring
  · have hk' := (norm_kernel_le hs' ht a).trans <|
      mul_le_mul_of_nonneg_right (normFactor_le_four hs) hk
    calc
      _ ≤ (4 * a.shadow.kernel t) * (4 ^ w.length * s * |hpl (w.map shadow) t|) :=
        mul_le_mul hk' (norm_iterated_le_of_escaping hs ht w ⟨b, hb, he⟩)
          (norm_nonneg _) (by positivity)
      _ = _ := by rw [List.length_cons, pow_succ]; ring

/-- At parameter zero, a convergent endpoint value with an escaping letter vanishes. -/
theorem tendsto_iterated_one_of_escaping (w : List I5C2Pole)
    (hw : ∀ u, w ≠ .one :: u) (he : ∃ a ∈ w, Escapes a) :
    Tendsto (fun s => iterated s w 1) (𝓝[>] 0) (𝓝 0) := by
  cases w with
  | nil => simp at he
  | cons a w =>
    have ha : a ≠ .one := fun h => hw w (by rw [h])
    have hn := escaping_word_nonzero he
    have hloc : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc (0 : ℝ) (1 / 2) := Ioc_mem_nhdsGT (by norm_num)
    have hs' {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) : s ∈ Ioo (0 : ℝ) 1 :=
      ⟨hs.1, hs.2.trans_lt (by norm_num)⟩
    let F (s t : ℝ) := kernel s a t * iterated s w t
    let μ := volume.restrict (Ioo (0 : ℝ) 1)
    have hmeas : ∀ᶠ s in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F s) μ := by
      filter_upwards [hloc] with s hs using
        ((continuousOn_kernel (hs' hs) a).mul
          (continuousOn_iterated (hs' hs) w)).aestronglyMeasurable measurableSet_Ioo
    have hlim : ∀ᵐ t ∂μ, Tendsto (fun s => F s t) (𝓝[>] 0) (𝓝 0) := by
      apply (ae_restrict_iff' measurableSet_Ioo).2
      exact ae_of_all _ fun t ht => by
        have h0 : Tendsto (fun s : ℝ => (4 ^ (a :: w).length * s) *
            (a.shadow.kernel t * |hpl (w.map shadow) t|)) (𝓝[>] 0) (𝓝 0) := by
          have h : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
            tendsto_id.mono_left nhdsWithin_le_nhds
          simpa using (h.const_mul (4 ^ (a :: w).length)).mul_const
            (a.shadow.kernel t * |hpl (w.map shadow) t|)
        refine squeeze_zero_norm' ?_ h0
        filter_upwards [hloc] with s hs using escaping_head_bound hs ht he
    have hdom : ∃ G : ℝ → ℝ, Integrable G μ ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
        ∀ᵐ t ∂μ, ‖F s t‖ ≤ G t := by
      by_cases hA : a = .aboveOne
      · subst a
        have hw' : ∃ b ∈ w, Escapes b := by
          obtain ⟨b, hb, hB⟩ := he
          rcases List.mem_cons.1 hb with rfl | hb
          · exact hB.elim
          · exact ⟨b, hb, hB⟩
        refine ⟨fun t => 4 ^ w.length * ((1 - t) ^ (-(1 / 2) : ℝ) * |hpl (w.map shadow) t|),
          (abs_hpl_mul_half_integrable (w.map shadow)).const_mul _, ?_⟩
        filter_upwards [hloc] with s hs
        apply (ae_restrict_iff' measurableSet_Ioo).2
        exact ae_of_all _ fun t ht => by
          change ‖kernel s .aboveOne t * iterated s w t‖ ≤ _
          rw [norm_mul]
          calc
            _ ≤ ‖kernel s .aboveOne t‖ * (4 ^ w.length * s * |hpl (w.map shadow) t|) :=
              mul_le_mul_of_nonneg_left (norm_iterated_le_of_escaping hs ht w hw') (norm_nonneg _)
            _ = 4 ^ w.length * ((s * ‖kernel s .aboveOne t‖) * |hpl (w.map shadow) t|) := by ring
            _ ≤ _ := by
              gcongr
              exact mul_norm_kernel_aboveOne_le (hs' hs) ht
      · have ha' : a.shadow ≠ Letter.one := by cases a <;> simp_all [shadow]
        let G := fun t => 4 ^ (a :: w).length * (a.shadow.kernel t * |hpl (w.map shadow) t|)
        refine ⟨G, ?_, ?_⟩
        · have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
            ((intervalIntegrable_kernel_mul_hpl_one ha' hn).norm.const_mul (4 ^ (a :: w).length))
          apply hi.congr
          apply (ae_restrict_iff' measurableSet_Ioo).2
          exact ae_of_all _ fun t ht => by
            have hk : 0 ≤ a.shadow.kernel t :=
              (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (half_le_shadow_kernel a ht)
            change 4 ^ (a :: w).length * ‖a.shadow.kernel t * hpl (w.map shadow) t‖ = G t
            simp only [G, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
        · filter_upwards [hloc] with s hs
          apply (ae_restrict_iff' measurableSet_Ioo).2
          exact ae_of_all _ fun t ht => by
            apply (escaping_head_bound hs ht he).trans
            unfold G
            have hk : 0 ≤ a.shadow.kernel t :=
              (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (half_le_shadow_kernel a ht)
            have hs1 : s ≤ 1 := hs.2.trans (by norm_num)
            calc
              _ ≤ (4 ^ (a :: w).length * 1) * (a.shadow.kernel t * |hpl (w.map shadow) t|) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 (by positivity))
                  (mul_nonneg hk (abs_nonneg _))
              _ = _ := by rw [mul_one]
    obtain ⟨G, hG, hdom⟩ := hdom
    have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence G hmeas hdom hG hlim
    rw [integral_zero] at h
    apply h.congr'
    filter_upwards [] with s
    rw [congrFun (iterated_cons_of_not_allZero hn s) 1,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

end QED.ThreeLoopD.I5C2Pole
