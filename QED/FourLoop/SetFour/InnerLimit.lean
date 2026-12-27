/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerMass
public import QED.ChainProof.RegDecouple

/-!
# Group IV(d): the limit of all regulators

The photon mass goes to zero and the photon cutoff to infinity at fixed loop masses. Then the two
regulator masses of the loop go to infinity. Their weights are not bounded when the masses are
close to each other, and the change of the value with the loop mass has a factor which vanishes
with the difference of the masses.

* `massValue`: the value without photon regulators as a function of the inverse loop mass;
* `tendsto_valueReg`: the limit of the photon regulators at a fixed loop mass;
* `massValue_sub_le`: the change of the value with the loop mass;
* `regLimitPV_IVd`: the limit of all regulators is `a1EightSetIVd`.
-/

@[expose] public section

open Complex Filter MeasureTheory
open QED.TotalProof.Lbl (castE)
open scoped Topology

namespace QED.FourLoop.InnerLight

/-- The mean over the axes of the integrand without photon regulators. -/
noncomputable def meanAt (s : ℝ) (a : Fin 3 → Fin 4 → ℝ) : ℝ :=
  (1 / 4) * ∑ n, (kernelAt s fun j => path (turn n a j)).re

/-- The value without photon regulators; `s` is the inverse mass of the loop. -/
noncomputable def massValue (s : ℝ) : ℝ :=
  -(1 / (256 * Real.pi ^ 6)) * ∫ a : Fin 3 → Fin 4 → ℝ, meanAt s a

theorem massValue_one : massValue 1 = a1EightSetIVd := by
  have h (a : Fin 3 → Fin 4 → ℝ) : meanAt 1 a = (1 / 4) * ∑ n, density (turn n a) := by
    simp only [meanAt, density, kernelAt, kernel, ofReal_one, one_smul]
  simp only [massValue, a1EightSetIVd, h]

/-! ### Integrability over the turned momenta -/

private theorem ae_turn {P : (Fin 3 → Fin 4 → ℝ) → Prop} (h : ∀ᵐ a, P a) :
    ∀ᵐ a : Fin 3 → Fin 4 → ℝ, ∀ n : Fin 4, P (turn n a) :=
  ae_all_iff.2 fun n => (measurePreserving_turn n).quasiMeasurePreserving.ae h

private theorem integrable_turn {f : (Fin 3 → Fin 4 → ℝ) → ℝ} (h : Integrable f) :
    Integrable fun a : Fin 3 → Fin 4 → ℝ => ∑ n, f (turn n a) :=
  integrable_finsetSum _ fun n _ =>
    ((measurePreserving_turn n).integrable_comp_emb (turnEquiv n).measurableEmbedding).2 h

private theorem integrable_massTail (t : ℝ) : Integrable (massTail t) :=
  integrable_majorant.mono' (measurable_massTail t).aestronglyMeasurable
    (Eventually.of_forall fun a => by
      rw [Real.norm_of_nonneg (massTail_nonneg t a)]
      exact massTail_le_majorant t a)

private theorem measurable_meanAt (s : ℝ) : Measurable (meanAt s) := by
  have hz (n : Fin 4) : Measurable fun a : Fin 3 → Fin 4 → ℝ => fun j => path (turn n a j) :=
    measurable_pi_iff.2 fun j => measurable_path.comp
      ((measurable_pi_apply j).comp (turnEquiv n).measurable)
  have hp (j : Fin 4) : Measurable fun z : Fin 3 → Fin 4 → ℂ => (sqC (photon z j))⁻¹ := by
    have h : Measurable fun z : Fin 3 → Fin 4 → ℂ => photon z j :=
      (measurable_pi_apply j).comp measurable_photon
    unfold sqC
    fun_prop
  have hk : Measurable (kernelAt s) := by
    refine Measurable.mul (Finset.measurable_prod _ fun j _ => hp j)
      (Finset.measurable_sum _ fun ν _ => (measurable_lineProj ν).mul ?_)
    exact Measurable.comp (g := fun k => box k ν) (measurable_box ν)
      (measurable_photon.const_smul (s : ℂ))
  exact (Finset.measurable_sum _ fun n _ =>
    Complex.measurable_re.comp (hk.comp (hz n))).const_mul _

/-! ### The change with the loop mass -/

private theorem meanAt_zero (a : Fin 3 → Fin 4 → ℝ) : meanAt 0 a = 0 := by
  simp [meanAt, kernelAt, box_zero]

private theorem meanAt_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → 0 < t → t ≤ 1 →
    ∀ᵐ a, ‖meanAt t a - meanAt s a‖ ≤
      C * ((t ^ 2 - s ^ 2) / t ^ 2) * ∑ n, massTail t (turn n a) := by
  obtain ⟨C, hC, h⟩ := kernelAt_sub_le
  refine ⟨C, hC, fun s t hs hst ht0 ht => ?_⟩
  have hr0 : 0 ≤ (t ^ 2 - s ^ 2) / t ^ 2 :=
    div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hs hst 2)) (by positivity)
  filter_upwards [ae_turn ae_form_ne] with a ha
  have e : meanAt t a - meanAt s a = (1 / 4) * ∑ n,
      ((kernelAt t (fun j => path (turn n a j)) - kernelAt s fun j => path (turn n a j)) -
        (leadAt t (turn n a) - leadAt s (turn n a))).re := by
    have h1 := congrArg Complex.re (sum_leadAt_turn (hs.trans hst) a)
    have h2 := congrArg Complex.re (sum_leadAt_turn hs a)
    simp only [re_sum, zero_re] at h1 h2
    simp only [meanAt, sub_re, Finset.sum_sub_distrib, h1, h2]
    ring
  rw [e, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), Finset.mul_sum]
  have h3 := norm_sum_le_of_le Finset.univ fun n (_ : n ∈ Finset.univ) =>
    ((Real.norm_eq_abs _).trans_le (Complex.abs_re_le_norm _)).trans
      (h s t hs hst ht0 ht (turn n a) (ha n))
  have h4 : 0 ≤ ∑ n, C * ((t ^ 2 - s ^ 2) / t ^ 2) * massTail t (turn n a) :=
    Finset.sum_nonneg fun n _ => mul_nonneg (mul_nonneg hC hr0) (massTail_nonneg t _)
  refine (mul_le_mul_of_nonneg_left h3 (by norm_num)).trans ?_
  linarith

private theorem integrable_meanAt {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) : Integrable (meanAt s) := by
  rcases hs.eq_or_lt with rfl | h0
  · exact (integrable_zero _ _ _).congr (Eventually.of_forall fun a => (meanAt_zero a).symm)
  obtain ⟨C, -, h⟩ := meanAt_sub_le
  refine ((integrable_turn (integrable_massTail s)).const_mul
    (C * ((s ^ 2 - 0 ^ 2) / s ^ 2))).mono' (measurable_meanAt s).aestronglyMeasurable ?_
  filter_upwards [h 0 s le_rfl hs h0 hs1] with a ha
  rwa [meanAt_zero, sub_zero] at ha

/-- The integral which bounds the change of the value. -/
private noncomputable def tailInt (t : ℝ) : ℝ :=
  ∫ a : Fin 3 → Fin 4 → ℝ, ∑ n, massTail t (turn n a)

private theorem tailInt_nonneg (t : ℝ) : 0 ≤ tailInt t :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => massTail_nonneg t _

private theorem tendsto_tailInt : Tendsto tailInt (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto tailInt (𝓝[>] 0) (𝓝 (∫ _ : Fin 3 → Fin 4 → ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun a => ∑ n, majorant (turn n a)) (Eventually.of_forall fun t =>
        (integrable_turn (integrable_massTail t)).aestronglyMeasurable)
      (Eventually.of_forall fun t => Eventually.of_forall fun a => ?_)
      (integrable_turn integrable_majorant) (Eventually.of_forall fun a => ?_)
    · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun n _ => massTail_nonneg t _)]
      exact Finset.sum_le_sum fun n _ => massTail_le_majorant t _
    · simpa using tendsto_finsetSum Finset.univ fun n (_ : n ∈ Finset.univ) =>
        tendsto_massTail (turn n a)
  rwa [integral_zero] at h

/-- **The change of the value with the mass of the loop.** The bound has a factor which vanishes
with the difference of the masses, and a factor which vanishes for large masses. -/
theorem massValue_sub_le : ∃ ω : ℝ → ℝ, (∀ t, 0 ≤ ω t) ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → 0 < t → t ≤ 1 →
      |massValue t - massValue s| ≤ (t ^ 2 - s ^ 2) / t ^ 2 * ω t := by
  obtain ⟨C, hC, h⟩ := meanAt_sub_le
  refine ⟨fun t => 1 / (256 * Real.pi ^ 6) * C * tailInt t,
    fun t => mul_nonneg (by positivity) (tailInt_nonneg t), ?_, fun s t hs hst ht0 ht => ?_⟩
  · have h1 := tendsto_tailInt.const_mul (1 / (256 * Real.pi ^ 6) * C)
    rwa [mul_zero] at h1
  · have h1 := norm_integral_le_of_norm_le
      ((integrable_turn (integrable_massTail t)).const_mul (C * ((t ^ 2 - s ^ 2) / t ^ 2)))
      (h s t hs hst ht0 ht)
    rw [integral_const_mul, integral_sub (integrable_meanAt (hs.trans hst) ht)
      (integrable_meanAt hs (hst.trans ht)), Real.norm_eq_abs] at h1
    rw [massValue, massValue, ← mul_sub, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (256 * Real.pi ^ 6))]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    simp only [tailInt]
    ring

theorem massValue_zero : massValue 0 = 0 := by simp [massValue, meanAt_zero]

/-! ### The limit of the photon regulators -/

private theorem tendsto_photonReg_pair {s : ℂ} (hs : s ≠ 0) :
    Tendsto (fun r : ℝ × ℝ => photonReg r.1 r.2 s) (𝓝[>] 0 ×ˢ atTop) (𝓝 s⁻¹) := by
  have h1 : Tendsto (fun r : ℝ × ℝ => (s + (r.1 : ℂ) ^ 2)⁻¹) (𝓝[>] 0 ×ˢ atTop) (𝓝 s⁻¹) := by
    have h : Tendsto (fun x : ℝ => (s + (x : ℂ) ^ 2)⁻¹) (𝓝[>] 0) (𝓝 s⁻¹) := by
      have hc : ContinuousAt (fun x : ℝ => (s + (x : ℂ) ^ 2)⁻¹) 0 :=
        ContinuousAt.inv₀ (by fun_prop) (by simpa using hs)
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact h.comp tendsto_fst
  have h2 : Tendsto (fun r : ℝ × ℝ => (s + (r.2 : ℂ) ^ 2)⁻¹) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := s⁻¹)).sub (tendsto_photonReg s)
    rw [sub_self] at h
    have e (x : ℝ) : s⁻¹ - photonReg 0 x s = (s + (x : ℂ) ^ 2)⁻¹ := by simp [photonReg]
    simp only [e] at h
    exact h.comp tendsto_snd
  simpa [photonReg] using h1.sub h2

/-- **The limit of the photon regulators** at a fixed loop mass. -/
theorem tendsto_valueReg {M : ℝ} (hM : 1 ≤ M) :
    Tendsto (fun r : ℝ × ℝ => valueReg r.1 r.2 M) (𝓝[>] 0 ×ˢ atTop) (𝓝 (massValue M⁻¹)) := by
  obtain ⟨C, hC⟩ := kernelReg_sub_lead
  have hev : ∀ᶠ r : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 < r.1 ∧ r.1 ≤ r.2 := by
    have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [h1.prod_mk (eventually_ge_atTop (1 : ℝ))] with r hr
    exact ⟨hr.1.1, hr.1.2.le.trans hr.2⟩
  have hint : Tendsto (fun r : ℝ × ℝ => ∫ a : Fin 3 → Fin 4 → ℝ,
      (1 / 4) * ∑ n, (kernelReg r.1 r.2 M fun j => path (turn n a j)).re)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (∫ a, meanAt M⁻¹ a)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun a => ∑ n, C * majorant (turn n a)) (hev.mono fun r hr => ?_) (hev.mono fun r hr => ?_)
      (integrable_turn (integrable_majorant.const_mul C)) ?_
    · exact ((integrable_turn (integrable_kernelReg hr.1 hr.2 hM).re).const_mul
        _).aestronglyMeasurable
    · filter_upwards [ae_turn ae_form_ne] with a ha
      have hb (n : Fin 4) := hC r.1 r.2 M hr.1.le hr.2 hM (turn n a)
        (fun j => by fin_cases j; exacts [ha n 0, ha n 1, ha n 2])
        (sub_ne_zero.1 (ha n 3)) (sub_ne_zero.1 (ha n 4))
      have e : ∑ n, (kernelReg r.1 r.2 M fun j => path (turn n a j)).re = ∑ n,
          (kernelReg r.1 r.2 M (fun j => path (turn n a j)) - leadReg r.1 r.2 M (turn n a)).re := by
        have h1 := congrArg Complex.re (sum_leadReg_turn r.1 r.2 M a)
        simp only [re_sum, zero_re] at h1
        simp only [sub_re, Finset.sum_sub_distrib, h1, sub_zero]
      rw [e, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have h2 := norm_sum_le_of_le Finset.univ fun n (_ : n ∈ Finset.univ) =>
        ((Real.norm_eq_abs _).trans_le (Complex.abs_re_le_norm _)).trans (hb n)
      have h3 := (norm_nonneg _).trans h2
      refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans ?_
      linarith
    · filter_upwards [ae_turn ae_form_ne] with a ha
      refine (tendsto_finsetSum _ fun n _ => ?_).const_mul _
      refine (Complex.continuous_re.tendsto _).comp ?_
      refine (tendsto_finsetProd _ fun j _ => tendsto_photonReg_pair ?_).mul_const _
      have hT := tame_path (turn n a)
      have hne : photonSize (turn n a) j ≠ 0 := by
        fin_cases j
        exacts [norm_ne_zero_iff.2 (ha n 0), norm_ne_zero_iff.2 (ha n 3),
          norm_ne_zero_iff.2 (ha n 4), norm_ne_zero_iff.2 (ha n 2)]
      have hpos : 0 < ‖photon (fun j => path (turn n a j)) j‖ := by
        rw [← norm_photon_castE, ← realPart_photon] at hne
        exact ((norm_nonneg _).lt_of_ne hne.symm).trans_le (norm_realPart_le _ j)
      intro h0
      have h1 := hT.le_re j
      rw [h0, zero_re] at h1
      nlinarith [pow_pos hpos 2]
  refine (hint.const_mul (-(1 / (256 * Real.pi ^ 6)))).congr' ?_
  filter_upwards [hev] with r hr
  exact (valueReg_eq_mean hr.1 hr.2 hM).symm

/-! ### All regulators -/

/-- **The limit of all regulators**, in the order of the existing groups. -/
theorem regLimitPV_IVd {m : ℝ} (hm : 0 < m) :
    ChainProof.RegLink.RegLimitPV a1EightSetIVd (ChainProof.RegDecouple.pvValue m
      fun μ Λ M => valueReg (μ / m) (Λ / m) (M / m)) := by
  obtain ⟨ω, hω0, hω, hsub⟩ := massValue_sub_le
  have hinv : Tendsto (fun M : ℝ => m / M) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with M hM using div_pos hm hM
  have hωM : Tendsto (fun M => 2 * ω (m / M)) atTop (𝓝 0) := by
    simpa using (hω.comp hinv).const_mul 2
  refine ChainProof.RegDecouple.regLimitPV_pvValue_of_logLipschitz (M₀ := m)
    (Ainf := fun M => massValue (m / M)) (ω := fun M => 2 * ω (m / M)) (fun M hM => ?_)
    (by simp only [div_self hm.ne', massValue_one]) ?_ hωM fun M₁ M₂ h1 h12 => ?_
  · have hr : Tendsto (fun r : ℝ × ℝ => (r.1 / m, r.2 / m)) (𝓝[>] 0 ×ˢ atTop)
        (𝓝[>] 0 ×ˢ atTop) := by
      refine Tendsto.prodMap (f := fun x : ℝ => x / m) (g := fun x : ℝ => x / m) ?_
        (tendsto_id.atTop_div_const hm)
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Tendsto (fun x : ℝ => x / m) (𝓝 0) (𝓝 (0 / m)) :=
          (continuous_id.div_const m).tendsto 0
        rw [zero_div] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx using div_pos hx hm
    have h := (tendsto_valueReg ((one_le_div hm).2 hM)).comp hr
    rwa [inv_div] at h
  · refine squeeze_zero_norm' ?_ (hω.comp hinv)
    filter_upwards [eventually_ge_atTop m] with M hM
    have hM0 := hm.trans_le hM
    have h := hsub 0 (m / M) le_rfl (by positivity) (by positivity) ((div_le_one hM0).2 hM)
    rw [massValue_zero, sub_zero, zero_pow two_ne_zero, sub_zero,
      div_self (by positivity), one_mul] at h
    exact h
  · have hM₁ : 0 < M₁ := hm.trans h1
    have hM₂ : 0 < M₂ := hM₁.trans_le h12
    have h := hsub (m / M₂) (m / M₁) (by positivity) (by gcongr) (by positivity)
      ((div_le_one hM₁).2 h1.le)
    rw [abs_sub_comm] at h
    refine h.trans ?_
    have e : ((m / M₁) ^ 2 - (m / M₂) ^ 2) / (m / M₁) ^ 2 = 1 - (M₁ / M₂) ^ 2 := by
      field_simp
    have hlog : 1 - (M₁ / M₂) ^ 2 ≤ 2 * Real.log (M₂ / M₁) := by
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < (M₁ / M₂) ^ 2)
      rw [Real.log_pow, ← inv_div M₂ M₁, Real.log_inv, inv_div] at h2
      push_cast at h2
      linarith
    rw [e]
    have := mul_le_mul_of_nonneg_right hlog (hω0 (m / M₁))
    linarith

end QED.FourLoop.InnerLight

end
