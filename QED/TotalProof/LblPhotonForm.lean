/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblPhoton
import QED.TotalProof.LblEuclidAssembly
import QED.TotalProof.LblEuclidSoft
import QED.TotalProof.LblForm
import QED.TotalProof.LblRedMain
import QED.TotalProof.LblRemInt
import QED.TotalProof.LeptonDLink
import QED.TotalProof.LeptonDScaling

/-!
# The light-by-light value with separate photon masses and photon functions

* `lblMassValue_scale`: only the ratios of the masses matter;
* `lblMassValue_eq_euclid`: at positive photon masses the value is a Euclidean integral;
* `integral_lblMassValue`: a superposition of values in the photon masses is the Euclidean integral
  with the superposition of the propagators;
* `euclid_eq_lblWith`: the Euclidean integral with a photon function that is symmetric in the outer
  photons and dominated by propagators is the 12-term integral with this function;
* `lblMassValue_add_swap`: the value plus the one with the two outer photon masses exchanged is the
  12-term integral with the factors `Q² / (Q² + γ²)`.
-/

public section

open MeasureTheory Set Filter Topology
open QED.ChainProof.SetDPauli

namespace QED.TotalProof.Lbl

/-! ### Ratios -/

/-- The value does not change when all masses are multiplied by the same number. -/
theorem lblMassValue_scale {t m : ℝ} (ht : 0 < t) (hm : m ≠ 0) (M : ℝ) (γ : Fin 3 → ℝ) :
    lblMassValue (t * m) (t * M) (t • γ) = lblMassValue m M γ := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  unfold lblMassValue
  rw [LeptonD.physicalSoftTensor_scale ht, LeptonD.covariantPauliValue_scale ht.ne' hm,
    LeptonD.covariantPauliValue_smul, mul_inv_cancel_left₀ htC]

/-- The value in units of the loop mass. -/
theorem lblMassValue_ratio {m M : ℝ} (hm : m ≠ 0) (hM : 0 < M) (γ : Fin 3 → ℝ) :
    lblMassValue m M γ = lblMassValue (m / M) 1 (M⁻¹ • γ) := by
  have h := lblMassValue_scale (inv_pos.2 hM) hm M γ
  rw [inv_mul_cancel₀ hM.ne', inv_mul_eq_div] at h
  exact h.symm

/-! ### Photon functions that are dominated by propagators -/

theorem poles_pos {γ : Fin 3 → ℝ} (hγ : ∀ i, 0 < γ i) {s₀ s₁ s₂ : ℝ} (h0 : 0 ≤ s₀) (h1 : 0 ≤ s₁)
    (h2 : 0 ≤ s₂) : 0 < poles γ s₀ s₁ s₂ := by
  have := hγ 0
  have := hγ 1
  have := hγ 2
  unfold poles
  positivity

/-- The propagators decrease in the masses. -/
theorem poles_anti {γ δ : Fin 3 → ℝ} (hγ : ∀ i, 0 < γ i) (h : ∀ i, γ i ≤ δ i) {s₀ s₁ s₂ : ℝ}
    (h0 : 0 ≤ s₀) (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) : poles δ s₀ s₁ s₂ ≤ poles γ s₀ s₁ s₂ := by
  have a0 := hγ 0
  have a1 := hγ 1
  have a2 := hγ 2
  have b0 := h 0
  have b1 := h 1
  have b2 := h 2
  unfold poles
  gcongr

theorem measurable_poles (γ : Fin 3 → ℝ) :
    Measurable fun s : ℝ × ℝ × ℝ => poles γ s.1 s.2.1 s.2.2 := by unfold poles; fun_prop

/-- On the domain the factor of the propagators lies between `0` and `1`. -/
theorem photonFactor_poles_mem {γ : Fin 3 → ℝ} (hγ : ∀ i, 0 < γ i) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ domain) : photonFactor (poles γ) q ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2, h3, -⟩ := hq
  have a1 : 0 < q.1 ^ 2 := pow_pos h1 2
  have a2 : 0 < q.2.1 ^ 2 := pow_pos h2 2
  have a3 := thirdSq_pos h1 h2 h3
  have b0 := hγ 0
  have b1 := hγ 1
  have b2 := hγ 2
  unfold photonFactor poles
  refine ⟨by positivity, ?_⟩
  rw [mul_one_div, div_le_one (by positivity)]
  calc _ = q.1 ^ 2 * thirdSq q.1 q.2.1 q.2.2 * q.2.1 ^ 2 := by ring
    _ ≤ _ := by gcongr <;> exact le_add_of_nonneg_right (sq_nonneg _)

section Dominated

variable {G : ℝ → ℝ → ℝ → ℝ} {γ : Fin 3 → ℝ} {C m : ℝ}

theorem measurable_photonFactor (hGm : Measurable fun s : ℝ × ℝ × ℝ => G s.1 s.2.1 s.2.2) :
    Measurable (photonFactor G) := by
  have h : Measurable fun q : ℝ × ℝ × ℝ => (q.1 ^ 2, thirdSq q.1 q.2.1 q.2.2, q.2.1 ^ 2) := by
    unfold thirdSq; fun_prop
  have h' : Measurable fun q : ℝ × ℝ × ℝ => q.1 ^ 2 * q.2.1 ^ 2 * thirdSq q.1 q.2.1 q.2.2 := by
    unfold thirdSq; fun_prop
  exact h'.mul (hGm.comp h)

/-- The factor of a photon function dominated by propagators is bounded. -/
theorem abs_photonFactor_le (hγ : ∀ i, 0 < γ i)
    (hG : ∀ s₀ s₁ s₂, 0 ≤ s₀ → 0 ≤ s₁ → 0 ≤ s₂ → |G s₀ s₁ s₂| ≤ C * poles γ s₀ s₁ s₂)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ domain) : |photonFactor G q| ≤ C := by
  have hb := photonFactor_poles_mem hγ hq
  obtain ⟨h1, h2, h3, -⟩ := hq
  have a1 : 0 < q.1 ^ 2 := pow_pos h1 2
  have a2 : 0 < q.2.1 ^ 2 := pow_pos h2 2
  have a3 := thirdSq_pos h1 h2 h3
  have g := hG _ _ _ a1.le a3.le a2.le
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans g)
    (poles_pos hγ a1.le a3.le a2.le)
  unfold photonFactor at hb ⊢
  rw [abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ q.1 ^ 2 * q.2.1 ^ 2 * thirdSq q.1 q.2.1 q.2.2 *
        (C * poles γ (q.1 ^ 2) (thirdSq q.1 q.2.1 q.2.2) (q.2.1 ^ 2)) := by gcongr
    _ = C * (q.1 ^ 2 * q.2.1 ^ 2 * thirdSq q.1 q.2.1 q.2.2 *
        poles γ (q.1 ^ 2) (thirdSq q.1 q.2.1 q.2.2) (q.2.1 ^ 2)) := by ring
    _ ≤ C := mul_le_of_le_one_right hC hb.2

/-- A photon function dominated by propagators gives an absolutely convergent Euclidean integral. -/
theorem integrable_euclidWith (hm : 0 < m) (hγ : ∀ i, 0 < γ i)
    (hGm : Measurable fun s : ℝ × ℝ × ℝ => G s.1 s.2.1 s.2.2)
    (hG : ∀ s₀ s₁ s₂, 0 ≤ s₀ → 0 ≤ s₁ → 0 ≤ s₂ → |G s₀ s₁ s₂| ≤ C * poles γ s₀ s₁ s₂) :
    Integrable (euclidWith G m) := by
  have hI := (massEuclid hm hγ).1
  have hs : Measurable fun k : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      (sqE k.1, sqE (k.2 - k.1), sqE k.2) := by unfold sqE; fun_prop
  -- the contraction is the integrand divided by the propagators
  have hc : AEStronglyMeasurable fun k : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      (euclidContraction m k.1 k.2).re := by
    refine ((((measurable_poles γ).comp hs).inv.aestronglyMeasurable).mul hI.1).congr
      (Eventually.of_forall fun k => ?_)
    simp only [Pi.mul_apply, Pi.inv_apply, Function.comp_apply, euclidWith]
    exact inv_mul_cancel_left₀
      (poles_pos hγ (sqE_nonneg _) (sqE_nonneg _) (sqE_nonneg _)).ne' _
  refine (hI.norm.const_mul C).mono' (((hGm.comp hs).aestronglyMeasurable).mul hc)
    (Eventually.of_forall fun k => ?_)
  have hp := poles_pos hγ (sqE_nonneg k.1) (sqE_nonneg (k.2 - k.1)) (sqE_nonneg k.2)
  simp only [euclidWith, norm_mul, Real.norm_eq_abs, abs_of_pos hp]
  rw [← mul_assoc]
  gcongr
  exact hG _ _ _ (sqE_nonneg _) (sqE_nonneg _) (sqE_nonneg _)

/-- The 12-term integrand with a dominated photon function is absolutely integrable. -/
theorem integrableOn_photonFactor_mul (hm : 0 < m) (hγ : ∀ i, 0 < γ i)
    (hGm : Measurable fun s : ℝ × ℝ × ℝ => G s.1 s.2.1 s.2.2)
    (hG : ∀ s₀ s₁ s₂, 0 ≤ s₀ → 0 ≤ s₁ → 0 ≤ s₂ → |G s₀ s₁ s₂| ≤ C * poles γ s₀ s₁ s₂) :
    IntegrableOn (fun q => photonFactor G q * integrand m q) domain := by
  refine Integrable.bdd_mul (c := C) (integrableOn_lblMaster hm)
    (measurable_photonFactor hGm).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem domain_measurableSet] with q hq
  exact abs_photonFactor_le hγ hG hq

/-- **The Euclidean integral with a photon function is the 12-term integral with this function.**
The function is symmetric in the two outer photons and dominated by propagators with positive
masses; no other condition is used. -/
theorem euclid_eq_lblWith (hm : 0 < m) (hγ : ∀ i, 0 < γ i)
    (hGm : Measurable fun s : ℝ × ℝ × ℝ => G s.1 s.2.1 s.2.2)
    (hsymm : ∀ a b c, G a b c = G c b a)
    (hG : ∀ s₀ s₁ s₂, 0 ≤ s₀ → 0 ≤ s₁ → 0 ≤ s₂ → |G s₀ s₁ s₂| ≤ C * poles γ s₀ s₁ s₂) :
    -(1 / (3072 * Real.pi ^ 4 * m)) * ∫ k, euclidWith G m k = lblWith G m :=
  euclidWith_eq_lblWith traceForm certForm hm hGm hsymm (integrable_euclidWith hm hγ hGm hG)
    (integrableOn_photonFactor_mul hm hγ hGm hG)

end Dominated

/-! ### Separate photon masses -/

/-- At positive photon masses the value is an absolutely convergent Euclidean integral. -/
theorem lblMassValue_eq_euclid {m : ℝ} (hm : 0 < m) {γ : Fin 3 → ℝ} (hγ : ∀ i, 0 < γ i) :
    Integrable (euclidWith (poles γ) m) ∧
      lblMassValue m 1 γ = -(1 / (3072 * Real.pi ^ 4 * m)) * ∫ k, euclidWith (poles γ) m k :=
  massEuclid hm hγ

/-- **Three separate photon masses.** The value plus the value with the two outer photon masses
exchanged is the 12-term integral with one factor `Q² / (Q² + γ²)` for each photon. -/
theorem lblMassValue_add_swap {m : ℝ} (hm : 0 < m) {γ : Fin 3 → ℝ} (hγ : ∀ i, 0 < γ i) :
    lblMassValue m 1 γ + lblMassValue m 1 ![γ 2, γ 1, γ 0] =
      lblWith (fun s₀ s₁ s₂ => poles γ s₀ s₁ s₂ + poles γ s₂ s₁ s₀) m := by
  let δ : Fin 3 → ℝ := ![γ 2, γ 1, γ 0]
  let c : ℝ := min (γ 0) (min (γ 1) (γ 2))
  have hδ (i : Fin 3) : 0 < δ i := by fin_cases i <;> [exact hγ 2; exact hγ 1; exact hγ 0]
  have hc : 0 < c := lt_min (hγ 0) (lt_min (hγ 1) (hγ 2))
  have c0 : c ≤ γ 0 := min_le_left _ _
  have c1 : c ≤ γ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have c2 : c ≤ γ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have cγ (i : Fin 3) : c ≤ γ i := by fin_cases i <;> [exact c0; exact c1; exact c2]
  have cδ (i : Fin 3) : c ≤ δ i := by fin_cases i <;> [exact c2; exact c1; exact c0]
  have e (s₀ s₁ s₂ : ℝ) : poles γ s₂ s₁ s₀ = poles δ s₀ s₁ s₂ := by
    simp only [poles, δ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have h1 := massEuclid hm hγ
  have h2 := massEuclid hm hδ
  rw [← euclid_eq_lblWith (γ := fun _ => c) (C := 2) hm (fun _ => hc)
    (by unfold poles; fun_prop) (fun _ _ _ => add_comm _ _)
    (fun s₀ s₁ s₂ a0 a1 a2 => ?_), h1.2, h2.2, ← mul_add, ← integral_add h1.1 h2.1]
  · refine congrArg _ (integral_congr_ae (Eventually.of_forall fun k => ?_))
    simp only [euclidWith, e, add_mul]
  · rw [e s₀ s₁ s₂, abs_of_pos (add_pos (poles_pos hγ a0 a1 a2) (poles_pos hδ a0 a1 a2)), two_mul]
    exact add_le_add (poles_anti (fun _ => hc) cγ a0 a1 a2) (poles_anti (fun _ => hc) cδ a0 a1 a2)

/-! ### Superpositions in the photon masses -/

/-- **A superposition of values in the photon masses** is the Euclidean integral with the
superposition of the propagators. The masses are bounded below, `f` is an integrable weight of any
sign. -/
theorem integral_lblMassValue {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν] {m c : ℝ}
    (hm : 0 < m) (hc : 0 < c) {γ : X → Fin 3 → ℝ} (hγm : ∀ i, Measurable fun τ => γ τ i)
    (hγ : ∀ τ i, c ≤ γ τ i) {f : X → ℝ} (hf : Integrable f ν) :
    Integrable (fun τ => f τ * lblMassValue m 1 (γ τ)) ν ∧
      ∫ τ, f τ * lblMassValue m 1 (γ τ) ∂ν = -(1 / (3072 * Real.pi ^ 4 * m)) *
        ∫ k, euclidWith (fun s₀ s₁ s₂ => ∫ τ, f τ * poles (γ τ) s₀ s₁ s₂ ∂ν) m k := by
  have hγ0 (τ : X) (i : Fin 3) : 0 < γ τ i := hc.trans_le (hγ τ i)
  have hI := (massEuclid hm (γ := fun _ => c) fun _ => hc).1
  have hs : Measurable fun k : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      (sqE k.1, sqE (k.2 - k.1), sqE k.2) := by unfold sqE; fun_prop
  have hp0 (k : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
    poles_pos (γ := fun _ => c) (fun _ => hc) (sqE_nonneg k.1) (sqE_nonneg (k.2 - k.1))
      (sqE_nonneg k.2)
  -- joint integrability from the propagators with the smallest mass
  have hJ : Integrable (fun p : X × (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      f p.1 * euclidWith (poles (γ p.1)) m p.2) (ν.prod volume) := by
    have hb : Integrable (fun p : X × (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
        f p.1 * euclidWith (poles fun _ => c) m p.2) (ν.prod volume) := hf.mul_prod hI
    have hr : Measurable fun p : X × (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
        poles (γ p.1) (sqE p.2.1) (sqE (p.2.2 - p.2.1)) (sqE p.2.2) /
          poles (fun _ => c) (sqE p.2.1) (sqE (p.2.2 - p.2.1)) (sqE p.2.2) := by
      have g (i : Fin 3) : Measurable fun p : X × (Fin 4 → ℝ) × (Fin 4 → ℝ) => γ p.1 i :=
        (hγm i).comp measurable_fst
      have g0 := g 0
      have g1 := g 1
      have g2 := g 2
      unfold poles sqE
      fun_prop
    refine (hb.bdd_mul (c := 1) hr.aestronglyMeasurable (Eventually.of_forall fun p => ?_)).congr
      (Eventually.of_forall fun p => ?_)
    · have h1 := poles_pos (hγ0 p.1) (sqE_nonneg p.2.1) (sqE_nonneg (p.2.2 - p.2.1))
        (sqE_nonneg p.2.2)
      rw [Real.norm_eq_abs, abs_of_pos (div_pos h1 (hp0 p.2)), div_le_one (hp0 p.2)]
      exact poles_anti (fun _ => hc) (hγ p.1) (sqE_nonneg _) (sqE_nonneg _) (sqE_nonneg _)
    · have := (hp0 p.2).ne'
      simp only [euclidWith]
      field_simp
  have hv (τ : X) : f τ * lblMassValue m 1 (γ τ) = -(1 / (3072 * Real.pi ^ 4 * m)) *
      ∫ k, f τ * euclidWith (poles (γ τ)) m k := by
    rw [(massEuclid hm (hγ0 τ)).2, integral_const_mul]
    ring
  simp only [hv]
  refine ⟨hJ.integral_prod_left.const_mul _, ?_⟩
  rw [integral_const_mul, integral_integral_swap hJ]
  refine congrArg _ (integral_congr_ae (Eventually.of_forall fun k => ?_))
  simp only [euclidWith, ← mul_assoc]
  exact integral_mul_const _ _

end QED.TotalProof.Lbl

end
