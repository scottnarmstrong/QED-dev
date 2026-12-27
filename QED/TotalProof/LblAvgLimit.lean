/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblMaster
public import QED.TotalProof.LeptonAssembly
public import QED.ChainProof.SetDPauliValue
import QED.ChainProof.SetDPhotonLim
import QED.TotalProof.LeptonDScaling

/-!
# Removal of the photon regulators in the light-by-light integral

If the light-by-light term at fixed photon regulators is the master integral with one regulator
factor for each photon, and the master integrand is absolutely integrable, then the light-by-light
coefficient is the master integral.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open QED.ChainProof.SetDPauli (sdPauliFlavour)

namespace QED.TotalProof.Lbl

/-- The regulator factor of one photon: `Q² (1/(Q²+μ²) - 1/(Q²+Λ²))` as a function of `s = Q²`. -/
noncomputable def reg (μ Λ s : ℝ) : ℝ := s * (1 / (s + μ ^ 2) - 1 / (s + Λ ^ 2))

/-- The integrand of `lblMaster`. -/
noncomputable def integrand (m : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  weight q.1 q.2.1 q.2.2 * ∑ i, kernel q.1 q.2.1 q.2.2 m i * loopFun q.1 q.2.1 q.2.2 i

theorem reg_nonneg {μ Λ s : ℝ} (hμ : 0 < μ) (h : μ ≤ Λ) (hs : 0 < s) : 0 ≤ reg μ Λ s := by
  refine mul_nonneg hs.le (sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) ?_))
  gcongr

theorem reg_le_one {μ Λ s : ℝ} (hs : 0 < s) : reg μ Λ s ≤ 1 := by
  have h1 : s * (1 / (s + μ ^ 2)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    nlinarith [sq_nonneg μ]
  have h2 : 0 ≤ s * (1 / (s + Λ ^ 2)) := by positivity
  rw [reg, mul_sub]
  linarith

theorem tendsto_reg {s : ℝ} (hs : 0 < s) :
    Tendsto (fun r : ℝ × ℝ => reg r.1 r.2 s) (𝓝[>] 0 ×ˢ atTop) (𝓝 1) := by
  have h1 : Tendsto (fun μ : ℝ => 1 / (s + μ ^ 2)) (𝓝[>] 0) (𝓝 (1 / s)) := by
    have hc : ContinuousAt (fun μ : ℝ => 1 / (s + μ ^ 2)) 0 := by
      refine continuousAt_const.div (by fun_prop) ?_
      simpa using hs.ne'
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun Λ : ℝ => 1 / (s + Λ ^ 2)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left _ s (tendsto_pow_atTop two_ne_zero))
  have h := ((h1.comp (tendsto_fst (g := (atTop : Filter ℝ)))).sub
    (h2.comp tendsto_snd)).const_mul s
  simpa [reg, Function.comp_def, hs.ne'] using h

theorem measurable_reg (μ Λ : ℝ) : Measurable (reg μ Λ) := by unfold reg; fun_prop

theorem domain_measurableSet : MeasurableSet domain :=
  measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioo)

theorem thirdSq_pos {Q₁ Q₂ t : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : -1 < t) :
    0 < thirdSq Q₁ Q₂ t := by
  have := mul_pos (mul_pos h1 h2) (by linarith : 0 < 1 + t)
  unfold thirdSq
  nlinarith [sq_nonneg (Q₁ - Q₂)]

/-- **Removal of the photon regulators** at one mass ratio `y ≤ 1`. The massless light-by-light
coefficient is the master integral, given the representation at fixed regulators and absolute
convergence. -/
theorem lblLepton_eq_lblMaster_of_reg_at {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1)
    (hreg : ∀ᶠ r in 𝓝[>] (0 : ℝ) ×ˢ atTop,
      sdPauliFlavour 1 y r.1 r.2 1 = 1 / (24 * Real.pi) * ∫ q in domain,
        reg r.1 r.2 (q.1 ^ 2) * reg r.1 r.2 (q.2.1 ^ 2) *
          reg r.1 r.2 (thirdSq q.1 q.2.1 q.2.2) * integrand y q)
    (hint : IntegrableOn (integrand y) domain) : lblLepton y = lblMaster y := by
  have hval : lblLepton y = ChainProof.SetDPauli.Ainf (m := y) 1 :=
    (LeptonD.Ainf_eq_ratio hy 1).symm
  have hlim := ChainProof.SetDPauli.tendsto_sdPauliFlavour (e := 1) hy hy1 one_ne_zero
  rw [hval]
  refine tendsto_nhds_unique (hlim.congr' hreg) (Tendsto.const_mul _ ?_)
  have hr : ∀ᶠ r : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ atTop, 0 < r.1 ∧ r.1 ≤ r.2 := by
    have h1 : ∀ᶠ μ : ℝ in 𝓝[>] 0, 0 < μ ∧ μ ≤ 1 :=
      Filter.Eventually.filter_mono le_rfl (Ioc_mem_nhdsGT one_pos)
    filter_upwards [h1.prod_mk (eventually_ge_atTop (1 : ℝ))] with r h
    exact ⟨h.1.1, h.1.2.trans h.2⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun q => ‖integrand y q‖) ?_ ?_
    hint.norm ?_
  · refine Eventually.of_forall fun r => ?_
    refine AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable ?_)
      hint.aestronglyMeasurable
    have h3 : Measurable fun q : ℝ × ℝ × ℝ => thirdSq q.1 q.2.1 q.2.2 := by
      unfold thirdSq; fun_prop
    exact (((measurable_reg _ _).comp (by fun_prop)).mul
      ((measurable_reg _ _).comp (by fun_prop))).mul ((measurable_reg _ _).comp h3)
  · filter_upwards [hr] with r h
    filter_upwards [ae_restrict_mem domain_measurableSet] with q hq
    obtain ⟨h1, h2, h3, -⟩ := hq
    have b (s : ℝ) (hs : 0 < s) : ‖reg r.1 r.2 s‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (reg_nonneg h.1 h.2 hs)]
      exact reg_le_one hs
    rw [norm_mul, norm_mul, norm_mul]
    have h12 := (mul_le_of_le_one_left (norm_nonneg _) (b _ (pow_pos h1 2))).trans
      (b _ (pow_pos h2 2))
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) h12).trans (b _ (thirdSq_pos h1 h2 h3)))
  · filter_upwards [ae_restrict_mem domain_measurableSet] with q hq
    obtain ⟨h1, h2, h3, -⟩ := hq
    have h := (((tendsto_reg (pow_pos h1 2)).mul (tendsto_reg (pow_pos h2 2))).mul
      (tendsto_reg (thirdSq_pos h1 h2 h3))).mul_const (integrand y q)
    rw [one_mul, one_mul, one_mul] at h
    exact h

/-- **Removal of the photon regulators.** The massless light-by-light coefficient is the master
integral, given the representation at fixed regulators and absolute convergence. -/
theorem lblLepton_eq_lblMaster_of_reg
    (hreg : ∀ y : ℝ, 0 < y → y ≤ 1 / 100 → ∀ᶠ r in 𝓝[>] (0 : ℝ) ×ˢ atTop,
      sdPauliFlavour 1 y r.1 r.2 1 = 1 / (24 * Real.pi) * ∫ q in domain,
        reg r.1 r.2 (q.1 ^ 2) * reg r.1 r.2 (q.2.1 ^ 2) *
          reg r.1 r.2 (thirdSq q.1 q.2.1 q.2.2) * integrand y q)
    (hint : ∀ y : ℝ, 0 < y → y ≤ 1 / 100 → IntegrableOn (integrand y) domain) :
    ∀ y : ℝ, 0 < y → y ≤ 1 / 100 → lblLepton y = lblMaster y := fun y hy hy1 =>
  lblLepton_eq_lblMaster_of_reg_at hy (by linarith) (hreg y hy hy1) (hint y hy hy1)

end QED.TotalProof.Lbl

end
