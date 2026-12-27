/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRedStatements
public import QED.TotalProof.LblAvgLimit
public import QED.TotalProof.LblPhoton
import QED.TotalProof.LblRedPoint

/-!
# The light-by-light value at fixed photon regulators as a three-dimensional integral

From `LblEuclidForm` and `TraceForm` the value at fixed regulators is the integral of the averaged
polynomial `startLoop` over the lengths and the angle (`sdPauliFlavour_eq_startLoop`). With the
certificate this is the regulated 12-term integral:

* `targetReg_of_forms`: from `CertForm`, given the absolute convergence of the master integral,
  which the exchange of the two photons needs. The certificate holds only after the
  symmetrization in the two lengths;
* `lblLepton_eq_lblMaster_of_forms`: the light-by-light coefficient is the 12-term integral, from
  the same inputs;
* `integral_euclidWith`, `euclidWith_eq_lblWith`: the same steps with an arbitrary photon function.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Complex
open QED.ChainProof.SetDPauli (sdPauliFlavour)

namespace QED.TotalProof.Lbl

/-- The product of the three regulated photon propagators. -/
noncomputable def photon₃ (μ Λ : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  photonE μ Λ (q.1 ^ 2) * photonE μ Λ (thirdSq q.1 q.2.1 q.2.2) * photonE μ Λ (q.2.1 ^ 2)

/-- The product of the three regulator factors. -/
noncomputable def reg₃ (μ Λ : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  reg μ Λ (q.1 ^ 2) * reg μ Λ (q.2.1 ^ 2) * reg μ Λ (thirdSq q.1 q.2.1 q.2.2)

theorem reg₃_eq (μ Λ : ℝ) (q : ℝ × ℝ × ℝ) : reg₃ μ Λ q =
    q.1 ^ 2 * q.2.1 ^ 2 * thirdSq q.1 q.2.1 q.2.2 * photon₃ μ Λ q := by
  unfold reg₃ photon₃ reg photonE
  ring

/-! ### The integral over the direction -/

private theorem invThird_ref (q : ℝ × ℝ × ℝ) (d : ℝ × ℝ) :
    invThird (pairRef q d) = thirdSq q.1 q.2.1 q.2.2 := by
  simp only [invThird, pairRef, thirdSq]
  ring

private theorem invEl_ref (q : ℝ × ℝ × ℝ) (m : ℝ) (d : ℝ × ℝ) :
    invEl m (pairRef q d) = den₁ q.1 m d * den₂ q.2.1 q.2.2 m d := by
  simp only [invEl, pairRef, den₁, den₂, axisU, axisV]
  push_cast
  ring

private theorem invInt_ref (q : ℝ × ℝ × ℝ) (m : ℝ) (d p : ℝ × ℝ) :
    invInt m (pairRef q d) p = startSum (refPow q.1 q.2.1 q.2.2 m d)
      (fun k => (startPoint (q.1 ^ 2) (q.2.1 ^ 2) (-(q.1 * q.2.1 * q.2.2)) m p.1 p.2 k : ℂ))
      (denA (thirdSq q.1 q.2.1 q.2.2) (q.1 ^ 2) (q.2.1 ^ 2) p.1 p.2 : ℂ) /
        (den₁ q.1 m d * den₂ q.2.1 q.2.2 m d) := by
  rw [invInt, invThird_ref, invEl_ref]
  rfl

private theorem disc_subset : disc ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun p hp => by
  have h : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
  exact ⟨abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg p.2])),
    abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg p.1]))⟩

/-- The integral over the direction of the axis gives the average, integrated over the triangle. -/
private theorem setIntegral_redWith {m : ℝ} (hm : 0 < m) (G : ℝ → ℝ → ℝ → ℝ) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ domain) :
    ∫ d in disc, redWith G m (pairRef q d) =
      -(Real.pi * m) * (G (q.1 ^ 2) (thirdSq q.1 q.2.1 q.2.2) (q.2.1 ^ 2) *
        startLoop q.1 q.2.1 q.2.2 m) := by
  obtain ⟨h1, h2, ht⟩ := hq
  have h1 : 0 < q.1 := h1
  have h2 : 0 < q.2.1 := h2
  have h3 := thirdSq_pos h1 h2 ht.1
  have hD (p : ℝ × ℝ) (hp : p ∈ redTri) :
      0 < denA (thirdSq q.1 q.2.1 q.2.2) (q.1 ^ 2) (q.2.1 ^ 2) p.1 p.2 :=
    zero_lt_one.trans_le (one_le_denA_of_mem h3.le (sq_nonneg _) (sq_nonneg _) hp)
  have hr : Continuous (pairRef q) := by unfold pairRef; fun_prop
  -- joint integrability over the disc and the triangle
  have hJ : Integrable (fun u : (ℝ × ℝ) × (ℝ × ℝ) => invInt m (pairRef q u.1) u.2)
      ((volume.restrict disc).prod (volume.restrict redTri)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hc : ContinuousOn (fun u : (ℝ × ℝ) × (ℝ × ℝ) => invInt m (pairRef q u.1) u.2)
        ((Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ redTri) := by
      refine continuousOn_invInt m (hr.comp continuous_fst) continuous_snd (fun u hu => ?_)
        fun u _ => ?_
      · rw [invThird_ref]
        exact (hD u.2 hu.2).ne'
      · rw [invEl_ref]
        exact mul_ne_zero (den₁_ne_zero h1 m _) (den₂_ne_zero h2 _ m _)
    exact (hc.integrableOn_compact ((isCompact_Icc.prod isCompact_Icc).prod
      isCompact_redTri)).mono_set (prod_mono disc_subset Subset.rfl)
  have hin : Integrable (fun d => -(m : ℂ) * ∫ p in redTri, invInt m (pairRef q d) p)
      (volume.restrict disc) := hJ.integral_prod_left.const_mul _
  have hph (d : ℝ × ℝ) : G (pairRef q d).1 (invThird (pairRef q d)) (pairRef q d).2.1 =
      G (q.1 ^ 2) (thirdSq q.1 q.2.1 q.2.2) (q.2.1 ^ 2) := by
    rw [invThird_ref]; rfl
  have hav (p : ℝ × ℝ) : ∫ d in disc, invInt m (pairRef q d) p =
      ((Real.pi * startAvg q.1 q.2.1 q.2.2 m p.1 p.2 : ℝ) : ℂ) := by
    have h := dirAvg_startSum h1 h2 ht hm
      (startPoint (q.1 ^ 2) (q.2.1 ^ 2) (-(q.1 * q.2.1 * q.2.2)) m p.1 p.2)
      (denA (thirdSq q.1 q.2.1 q.2.2) (q.1 ^ 2) (q.2.1 ^ 2) p.1 p.2)
    simp only [← invInt_ref] at h
    rw [dirAvg, inv_mul_eq_iff_eq_mul₀ (ofReal_ne_zero.2 Real.pi_ne_zero)] at h
    rw [h, ofReal_mul]
    rfl
  have hsc : ContinuousOn (fun p : ℝ × ℝ => startAvg q.1 q.2.1 q.2.2 m p.1 p.2) redTri := by
    have hv (k : Fin 6) : Continuous fun p : ℝ × ℝ =>
        startPoint (q.1 ^ 2) (q.2.1 ^ 2) (-(q.1 * q.2.1 * q.2.2)) m p.1 p.2 k := by
      fin_cases k <;> simp only [startPoint] <;> dsimp <;> fun_prop
    have he (l : QED.ChainProof.SetDModel.DomPoly) :=
      (continuous_startEval (M := fun _ : ℝ × ℝ => startMoment q.1 q.2.1 q.2.2 m)
        (fun _ _ => continuous_const) hv l).continuousOn (s := redTri)
    have hd : ContinuousOn (fun p : ℝ × ℝ =>
        denA (thirdSq q.1 q.2.1 q.2.2) (q.1 ^ 2) (q.2.1 ^ 2) p.1 p.2) redTri := by
      unfold denA; fun_prop
    unfold startAvg startSum
    exact (((he _).div (hd.pow 3) fun p hp => (pow_pos (hD p hp) 3).ne').add
      ((he _).div (hd.pow 2) fun p hp => (pow_pos (hD p hp) 2).ne')).add
        ((he _).div hd fun p hp => (hD p hp).ne')
  have hL : ∫ p in redTri, startAvg q.1 q.2.1 q.2.2 m p.1 p.2 =
      startLoop q.1 q.2.1 q.2.2 m :=
    (integral_redTri (f := fun p : ℝ × ℝ => startAvg q.1 q.2.1 q.2.2 m p.1 p.2) hsc).symm
  have hre : ∫ d in disc, (-(m : ℂ) * ∫ p in redTri, invInt m (pairRef q d) p).re =
      (∫ d in disc, -(m : ℂ) * ∫ p in redTri, invInt m (pairRef q d) p).re :=
    Complex.reCLM.integral_comp_comm hin
  simp only [redWith, hph]
  rw [integral_const_mul, hre, integral_const_mul, integral_integral_swap hJ]
  simp only [hav]
  rw [integral_complex_ofReal, integral_const_mul, hL, ← ofReal_neg, ← ofReal_mul, ofReal_re]
  ring

/-! ### The value at fixed regulators -/

/-- The integrand after the average over the directions. -/
noncomputable def startIntegrand (m μ Λ : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  weight q.1 q.2.1 q.2.2 * (photon₃ μ Λ q * startLoop q.1 q.2.1 q.2.2 m)

private theorem weight_nonneg {q : ℝ × ℝ × ℝ} (hq : q ∈ domain) : 0 ≤ weight q.1 q.2.1 q.2.2 := by
  have h1 : 0 < q.1 := hq.1
  have h2 : 0 < q.2.1 := hq.2.1
  unfold weight; positivity

/-- The integrand after the average over the directions, with the photon function `G`. -/
noncomputable def startWith (G : ℝ → ℝ → ℝ → ℝ) (m : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  weight q.1 q.2.1 q.2.2 *
    (G (q.1 ^ 2) (thirdSq q.1 q.2.1 q.2.2) (q.2.1 ^ 2) * startLoop q.1 q.2.1 q.2.2 m)

/-- The Euclidean integral with a photon function as an integral of the averaged polynomial. -/
theorem integral_euclidWith (hT : TraceForm) {m : ℝ} (hm : 0 < m) {G : ℝ → ℝ → ℝ → ℝ}
    (hGm : Measurable fun s : ℝ × ℝ × ℝ => G s.1 s.2.1 s.2.2) (hI : Integrable (euclidWith G m)) :
    IntegrableOn (startWith G m) domain ∧
      ∫ k, euclidWith G m k = -(8 * Real.pi ^ 3 * m) * ∫ q in domain, startWith G m q := by
  have hπ := Real.pi_ne_zero
  have hneg : MeasurePreserving (fun k : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (k.1, -k.2)) :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have hemb : MeasurableEmbedding (fun k : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (k.1, -k.2)) :=
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.neg (Fin 4 → ℝ))).measurableEmbedding
  have hG := stronglyMeasurable_redWith hGm m
  have hI' : Integrable fun k => redWith G m (pairInv k) := by
    have h := (hneg.integrable_comp_emb hemb).2 hI
    exact h.congr (Eventually.of_forall fun k => euclidWith_eq hT G m k)
  have hval' : ∫ k, euclidWith G m k = ∫ k, redWith G m (pairInv k) := by
    rw [← hneg.integral_comp hemb]
    exact integral_congr_ae (Eventually.of_forall fun k => euclidWith_eq hT G m k)
  -- the integrand after the integral over the disc
  have he (q : ℝ × ℝ × ℝ) (hq : q ∈ domain) :
      (8 * Real.pi ^ 2 * weight q.1 q.2.1 q.2.2) • ∫ d in disc, redWith G m (pairRef q d) =
        -(8 * Real.pi ^ 3 * m) * startWith G m q := by
    rw [setIntegral_redWith hm G hq, startWith, smul_eq_mul]
    ring
  constructor
  · have h := ((integrable_pairInv_iff hG).1 hI').integral_prod_left
    have hw : Measurable fun q : ℝ × ℝ × ℝ => 8 * Real.pi ^ 2 * weight q.1 q.2.1 q.2.2 :=
      weight_measurable.const_mul _
    rw [pairMeasure] at h
    simp only [ENNReal.ofReal] at h
    rw [integrable_withDensity_iff_integrable_smul hw.real_toNNReal] at h
    have h' : IntegrableOn (fun q => -(8 * Real.pi ^ 3 * m) * startWith G m q) domain := by
      refine h.congr ?_
      filter_upwards [ae_restrict_mem domain_measurableSet] with q hq
      have : 0 ≤ 8 * Real.pi ^ 2 * weight q.1 q.2.1 q.2.2 := by
        have := weight_nonneg hq
        positivity
      rw [← he q hq, NNReal.smul_def, Real.coe_toNNReal _ this]
    have hne : -(8 * Real.pi ^ 3 * m) ≠ 0 := neg_ne_zero.2 (by positivity)
    exact (h'.const_mul (-(8 * Real.pi ^ 3 * m))⁻¹).congr
      (Eventually.of_forall fun q => inv_mul_cancel_left₀ hne _)
  · rw [hval', integral_pairInv hG hI', setIntegral_congr_fun domain_measurableSet he,
      integral_const_mul]

/-- The value at fixed regulators as an integral of the averaged polynomial. -/
theorem sdPauliFlavour_eq_startLoop (hE : LblEuclidForm) (hT : TraceForm) {m μ Λ : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) (hΛ : μ ≤ Λ) :
    IntegrableOn (startIntegrand m μ Λ) domain ∧
      sdPauliFlavour 1 m μ Λ 1 =
        1 / (384 * Real.pi) * ∫ q in domain, startIntegrand m μ Λ q := by
  obtain ⟨hI, hval⟩ := hE m μ Λ hm hμ hΛ
  obtain ⟨h1, h2⟩ := integral_euclidWith hT hm
    (G := fun s₀ s₁ s₂ => photonE μ Λ s₀ * photonE μ Λ s₁ * photonE μ Λ s₂)
    (by unfold photonE; fun_prop) hI
  refine ⟨h1, ?_⟩
  rw [euclidWith_photonE] at h2
  have hπ := Real.pi_ne_zero
  have e : startIntegrand m μ Λ =
      startWith (fun s₀ s₁ s₂ => photonE μ Λ s₀ * photonE μ Λ s₁ * photonE μ Λ s₂) m := rfl
  rw [hval, h2, e]
  field_simp
  ring

/-! ### The exchange of the two lengths -/

/-- The exchange of the two lengths. -/
def swapQ (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (q.2.1, q.1, q.2.2)

private theorem swapQ_preserving : MeasurePreserving swapQ (volume.restrict domain)
    (volume.restrict domain) := by
  have h1 : MeasurePreserving swapQ := by
    refine ⟨by unfold swapQ; fun_prop, ?_⟩
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hs : Measurable swapQ := by unfold swapQ; fun_prop
    have hfs : Measurable fun q => f (swapQ q) := hf.comp hs
    have e (g : ℝ × ℝ × ℝ → ENNReal) (hg : Measurable g) :
        ∫⁻ q, g q = ∫⁻ a, ∫⁻ b, ∫⁻ c, g (a, b, c) := by
      rw [Measure.volume_eq_prod, lintegral_prod _ hg.aemeasurable]
      refine lintegral_congr fun a => ?_
      have hg' : Measurable fun u : ℝ × ℝ => g (a, u) := hg.comp measurable_prodMk_left
      rw [Measure.volume_eq_prod, lintegral_prod _ hg'.aemeasurable]
    rw [lintegral_map hf hs, e _ hfs, e _ hf]
    have hm : Measurable fun p : ℝ × ℝ => ∫⁻ c, f (p.2, p.1, c) :=
      Measurable.lintegral_prod_right' (f := fun p : (ℝ × ℝ) × ℝ => f (p.1.2, p.1.1, p.2))
        (by fun_prop)
    exact lintegral_lintegral_swap (f := fun a b => ∫⁻ c, f (b, a, c)) hm.aemeasurable
  have h2 := h1.restrict_preimage domain_measurableSet
  have h3 : swapQ ⁻¹' domain = domain := by
    ext q
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  rwa [h3] at h2

private theorem swapQ_swapQ (q : ℝ × ℝ × ℝ) : swapQ (swapQ q) = q := rfl

private theorem swapQ_embedding : MeasurableEmbedding swapQ := by
  have hs : Measurable swapQ := by unfold swapQ; fun_prop
  exact (MeasurableEquiv.mk ⟨swapQ, swapQ, swapQ_swapQ, swapQ_swapQ⟩ hs hs).measurableEmbedding

/-- An integral over the domain only depends on the symmetrized integrand. -/
private theorem integral_symm {f g : ℝ × ℝ × ℝ → ℝ} (hf : IntegrableOn f domain)
    (hg : IntegrableOn g domain) (h : ∀ q ∈ domain, f q + f (swapQ q) = g q + g (swapQ q)) :
    ∫ q in domain, f q = ∫ q in domain, g q := by
  have key {f : ℝ × ℝ × ℝ → ℝ} (hf : IntegrableOn f domain) :
      ∫ q in domain, (f q + f (swapQ q)) = 2 * ∫ q in domain, f q := by
    have hf' : Integrable (fun q => f (swapQ q)) (volume.restrict domain) :=
      (swapQ_preserving.integrable_comp_emb swapQ_embedding).2 hf
    rw [integral_add hf hf', swapQ_preserving.integral_comp swapQ_embedding, two_mul]
  have h2 : ∫ q in domain, (f q + f (swapQ q)) = ∫ q in domain, (g q + g (swapQ q)) :=
    setIntegral_congr_fun domain_measurableSet h
  rw [key hf, key hg] at h2
  exact mul_left_cancel₀ two_ne_zero h2

private theorem integrand_eq (m : ℝ) (q : ℝ × ℝ × ℝ) :
    integrand m q = weight q.1 q.2.1 q.2.2 * masterSum q.1 q.2.1 q.2.2 m := rfl

/-- The product of the regulator factors is bounded, so it keeps integrability. -/
theorem integrableOn_reg₃_mul {f : ℝ × ℝ × ℝ → ℝ} (hf : IntegrableOn f domain) {μ Λ : ℝ}
    (hμ : 0 < μ) (hΛ : μ ≤ Λ) : IntegrableOn (fun q => reg₃ μ Λ q * f q) domain := by
  have h3 : Measurable fun q : ℝ × ℝ × ℝ => thirdSq q.1 q.2.1 q.2.2 := by
    unfold thirdSq; fun_prop
  have hr : Measurable (reg₃ μ Λ) := (((measurable_reg _ _).comp (by fun_prop)).mul
    ((measurable_reg _ _).comp (by fun_prop))).mul ((measurable_reg _ _).comp h3)
  refine Integrable.bdd_mul (c := 1) hf hr.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem domain_measurableSet] with q hq
  obtain ⟨h1, h2, h3, -⟩ := hq
  have b (s : ℝ) (hs : 0 < s) : ‖reg μ Λ s‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (reg_nonneg hμ hΛ hs)]
    exact reg_le_one hs
  rw [reg₃, norm_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _)
    (b _ (pow_pos h1 2))).trans (b _ (pow_pos h2 2)))).trans (b _ (thirdSq_pos h1 h2 h3))

/-! ### The regulated master integral -/

/-- The value at fixed regulators, from the symmetrized certificate. The absolute convergence of the
master integral is used in the exchange of the two lengths. -/
theorem sdPauliFlavour_eq_reg (hE : LblEuclidForm) (hT : TraceForm) (hC : CertForm) {m μ Λ : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) (hΛ : μ ≤ Λ) (hint : IntegrableOn (integrand m) domain) :
    sdPauliFlavour 1 m μ Λ 1 =
      1 / (24 * Real.pi) * ∫ q in domain, reg₃ μ Λ q * integrand m q := by
  obtain ⟨hI, hval⟩ := sdPauliFlavour_eq_startLoop hE hT hm hμ hΛ
  have hg : IntegrableOn (fun q => 16 * (reg₃ μ Λ q * integrand m q)) domain :=
    (integrableOn_reg₃_mul hint hμ hΛ).const_mul 16
  rw [hval, integral_symm hI hg fun q hq => ?_, integral_const_mul]
  · ring
  · have h := hC q.1 q.2.1 q.2.2 m hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 hm
    have hT3 : thirdSq q.2.1 q.1 q.2.2 = thirdSq q.1 q.2.1 q.2.2 := by unfold thirdSq; ring
    simp only [startIntegrand, integrand_eq, reg₃_eq, photon₃, weight, swapQ, hT3]
    linear_combination (√(1 - q.2.2 ^ 2) * q.1 ^ 3 * q.2.1 ^ 3 * (photonE μ Λ (q.1 ^ 2) *
      photonE μ Λ (thirdSq q.1 q.2.1 q.2.2) * photonE μ Λ (q.2.1 ^ 2))) * h

/-- **The 12-term integral with a photon function.** For a photon function that is symmetric in the
two outer photons, the Euclidean integral is `lblWith`. The certificate holds only after the
exchange of the two lengths, and so the symmetry is needed. -/
theorem euclidWith_eq_lblWith (hT : TraceForm) (hC : CertForm) {m : ℝ} (hm : 0 < m)
    {G : ℝ → ℝ → ℝ → ℝ} (hGm : Measurable fun s : ℝ × ℝ × ℝ => G s.1 s.2.1 s.2.2)
    (hsymm : ∀ a b c, G a b c = G c b a) (hI : Integrable (euclidWith G m))
    (hint : IntegrableOn (fun q => photonFactor G q * integrand m q) domain) :
    -(1 / (3072 * Real.pi ^ 4 * m)) * ∫ k, euclidWith G m k = lblWith G m := by
  obtain ⟨h1, h2⟩ := integral_euclidWith hT hm hGm hI
  have hπ := Real.pi_ne_zero
  rw [h2, integral_symm h1 (hint.const_mul 16) fun q hq => ?_, integral_const_mul, lblWith]
  · field_simp
    ring
  · have h := hC q.1 q.2.1 q.2.2 m hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 hm
    have hT3 : thirdSq q.2.1 q.1 q.2.2 = thirdSq q.1 q.2.1 q.2.2 := by unfold thirdSq; ring
    simp only [startWith, integrand_eq, photonFactor, weight, swapQ, hT3,
      hsymm (q.2.1 ^ 2) _ (q.1 ^ 2)]
    linear_combination (√(1 - q.2.2 ^ 2) * q.1 ^ 3 * q.2.1 ^ 3 *
      G (q.1 ^ 2) (thirdSq q.1 q.2.1 q.2.2) (q.2.1 ^ 2)) * h

private theorem eventually_reg : ∀ᶠ r : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ atTop, 0 < r.1 ∧ r.1 ≤ r.2 := by
  have h1 : ∀ᶠ μ : ℝ in 𝓝[>] 0, 0 < μ ∧ μ ≤ 1 := Ioc_mem_nhdsGT one_pos
  filter_upwards [h1.prod_mk (eventually_ge_atTop (1 : ℝ))] with r h
  exact ⟨h.1.1, h.1.2.trans h.2⟩

/-- **The representation at fixed photon regulators**, from the Euclidean form, the trace, the
symmetrized certificate and the absolute convergence of the master integral. -/
theorem targetReg_of_forms (hE : LblEuclidForm) (hT : TraceForm) (hC : CertForm)
    (hint : ∀ y : ℝ, 0 < y → y ≤ 1 / 100 → IntegrableOn (integrand y) domain) :
    ∀ y : ℝ, 0 < y → y ≤ 1 / 100 → ∀ᶠ r in 𝓝[>] (0 : ℝ) ×ˢ atTop,
      sdPauliFlavour 1 y r.1 r.2 1 = 1 / (24 * Real.pi) * ∫ q in domain,
        reg r.1 r.2 (q.1 ^ 2) * reg r.1 r.2 (q.2.1 ^ 2) *
          reg r.1 r.2 (thirdSq q.1 q.2.1 q.2.2) * integrand y q := by
  intro y hy hy1
  filter_upwards [eventually_reg] with r hr
  exact sdPauliFlavour_eq_reg hE hT hC hy hr.1 hr.2 (hint y hy hy1)

/-- The light-by-light coefficient is the master integral, from the three algebraic and analytic
statements and absolute convergence. -/
theorem lblLepton_eq_lblMaster_of_forms (hE : LblEuclidForm) (hT : TraceForm) (hC : CertForm)
    (hint : ∀ y : ℝ, 0 < y → y ≤ 1 / 100 → IntegrableOn (integrand y) domain) :
    ∀ y : ℝ, 0 < y → y ≤ 1 / 100 → lblLepton y = lblMaster y :=
  lblLepton_eq_lblMaster_of_reg (targetReg_of_forms hE hT hC hint) hint

end QED.TotalProof.Lbl

end
