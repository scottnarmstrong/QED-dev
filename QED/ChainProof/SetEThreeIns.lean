/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeGauss
import QED.ChainProof.SetDModelGaussianBound
import QED.ChainProof.SetDModelGaussianParameter
import QED.Integration.LoopWickSpatial

/-!
# Insertions of the denominators under the momentum integral

On `gaussDom`, the insertions `gInsPow k` of `gaussMom f` (each one is `-∂/∂βᵢ`) are the momentum
integral of `∏ᵢ Dᵢ ^ kᵢ · exp (-∑ βᵢ Dᵢ)` (`gInsPow_gaussMom_eq_integral`), and this integrand is
integrable (`integrable_insertions`). The real part of the exponent increases in each `βᵢ`, so the
quadratic form at a slightly smaller `βᵢ` in `gaussDom` dominates the integrand near a given point.
-/

public section

open Complex Matrix MeasureTheory Filter Topology
open QED.ThreeLoopE.SetEGauss

namespace QED.ChainProof.SetEThree

/-- Measurable functions of the loop momenta with polynomial growth. -/
private def InsGrow (P : (Fin 3 → Fin 4 → ℝ) → ℂ) : Prop :=
  Measurable P ∧ ∃ d : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ ℓ, ‖P ℓ‖ ≤ M * max 1 ‖ℓ‖ ^ d

private theorem InsGrow.const (z : ℂ) : InsGrow fun _ => z :=
  ⟨measurable_const, 0, ‖z‖, norm_nonneg z, fun ℓ => by simp⟩

private theorem InsGrow.mul {P R : (Fin 3 → Fin 4 → ℝ) → ℂ} (hP : InsGrow P) (hR : InsGrow R) :
    InsGrow fun ℓ => P ℓ * R ℓ := by
  obtain ⟨hP, d, M, hM, h⟩ := hP
  obtain ⟨hR, d', M', hM', h'⟩ := hR
  refine ⟨hP.mul hR, d + d', M * M', mul_nonneg hM hM', fun ℓ => ?_⟩
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h ℓ) (h' ℓ) (norm_nonneg _) (by positivity)

private theorem InsGrow.add {P R : (Fin 3 → Fin 4 → ℝ) → ℂ} (hP : InsGrow P) (hR : InsGrow R) :
    InsGrow fun ℓ => P ℓ + R ℓ := by
  obtain ⟨hP, d, M, hM, h⟩ := hP
  obtain ⟨hR, d', M', hM', h'⟩ := hR
  refine ⟨hP.add hR, d + d', M + M', add_nonneg hM hM', fun ℓ => ?_⟩
  have h1 : (1 : ℝ) ≤ max 1 ‖ℓ‖ := le_max_left _ _
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((h ℓ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) hM))
    ((h' ℓ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) hM')))

private theorem InsGrow.sum {ι : Type*} (s : Finset ι) {P : ι → (Fin 3 → Fin 4 → ℝ) → ℂ}
    (hP : ∀ i, InsGrow (P i)) : InsGrow fun ℓ => ∑ i ∈ s, P i ℓ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InsGrow.const 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hP i).add ih

private theorem InsGrow.coord (a : Fin 3) (μ : Fin 4) : InsGrow fun ℓ => (ℓ a μ : ℂ) :=
  ⟨by fun_prop, 1, 1, zero_le_one, fun ℓ => by
    rw [norm_real, one_mul, pow_one]
    exact ((norm_le_pi_norm (ℓ a) μ).trans (norm_le_pi_norm ℓ a)).trans (le_max_right _ _)⟩

private theorem insGrow_wickDen (f : Fin 10) (i : Fin 9) : InsGrow fun ℓ => wickDen f ℓ i := by
  have hl : ∀ μ, InsGrow fun ℓ => ∑ a, (lineCo f i a : ℂ) * ℓ a μ := fun μ =>
    .sum _ fun a => (InsGrow.const _).mul (.coord a μ)
  simp only [wickDen_eq, sub_eq_add_neg, ← neg_mul, sq]
  exact (InsGrow.sum _ fun μ => (hl μ).mul (hl μ)).add
    ((InsGrow.const _).mul ((InsGrow.const _).mul (hl 0)))

/-- The real part of a denominator on the rotated contour. -/
private theorem re_wickDen (f : Fin 10) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 9) :
    (wickDen f ℓ i).re = ∑ μ, (∑ a, (lineCo f i a : ℝ) * ℓ a μ) ^ 2 := by
  have h : wickDen f ℓ i = ((∑ μ, (∑ a, (lineCo f i a : ℝ) * ℓ a μ) ^ 2 : ℝ) : ℂ) -
      ((2 * (extCo f i * ∑ a, (lineCo f i a : ℝ) * ℓ a 0) : ℝ) : ℂ) * I := by
    rw [wickDen_eq]
    push_cast
    ring
  rw [h, sub_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, sub_zero]

private abbrev insMat (f : Fin 10) (β : Fin 9 → ℝ) :
    Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℝ :=
  blockDiagonal fun _ : Fin 4 => gMat (lineCo f) β

/-- The quadratic form of `insMat` is the real part of the exponent. -/
private theorem insMat_form (f : Fin 10) (β : Fin 9 → ℝ) (x : Fin 3 × Fin 4 → ℝ) :
    x ⬝ᵥ insMat f β *ᵥ x = ∑ i, β i * (wickDen f (Function.curry x) i).re := by
  simp only [re_wickDen, dotProduct, mulVec, Fintype.sum_prod_type, blockDiagonal_apply, gMat,
    Matrix.of_apply, Function.curry]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fin.sum_univ_three,
    Fin.sum_univ_four, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem re_sum_wickDen (f : Fin 10) (β : Fin 9 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    (∑ i, (β i : ℂ) * wickDen f ℓ i).re = ∑ i, β i * (wickDen f ℓ i).re := by
  simp [re_sum]

private theorem InsGrow.curry {P : (Fin 3 → Fin 4 → ℝ) → ℂ} (hP : InsGrow P) :
    Measurable (fun x : Fin 3 × Fin 4 → ℝ => P (Function.curry x)) ∧
      ∃ d : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Fin 3 × Fin 4 → ℝ,
        ‖P (Function.curry x)‖ ≤ M * max 1 ‖x‖ ^ d := by
  obtain ⟨hm, d, M, hM, h⟩ := hP
  refine ⟨hm.comp (MeasurableEquiv.curry (Fin 3) (Fin 4) ℝ).measurable, d, M, hM, fun x =>
    (h _).trans ?_⟩
  have hx : ‖Function.curry x‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun a =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun μ => norm_le_pi_norm x (a, μ)
  gcongr

private theorem insGrow_exponent (f : Fin 10) (β : Fin 9 → ℝ) :
    InsGrow fun ℓ => ∑ i, (β i : ℂ) * wickDen f ℓ i :=
  .sum _ fun i => (InsGrow.const _).mul (insGrow_wickDen f i)

private theorem posDef_insMat (f : Fin 10) {β : Fin 9 → ℝ} (hβ : β ∈ gaussDom) :
    (insMat f β).PosDef :=
  QED.Integration.LoopWick.posDef_blockDiagonal_loopWick (posDef_gMat f hβ)

private theorem integrable_insGrow (f : Fin 10) {β : Fin 9 → ℝ} (hβ : β ∈ gaussDom)
    {P : (Fin 3 → Fin 4 → ℝ) → ℂ} (hP : InsGrow P) :
    Integrable fun ℓ => P ℓ * exp (-∑ i, (β i : ℂ) * wickDen f ℓ i) := by
  obtain ⟨hm, d, M, hM, h⟩ := hP.curry
  have hc := QED.Integration.LoopWick.measurePreserving_loopWick_curry 3 4
  refine (hc.integrable_comp_emb (MeasurableEquiv.curry _ _ _).measurableEmbedding).1 ?_
  exact SetDModel.sdModel_integrable_mul_gaussian_of_growth (posDef_insMat f hβ) d hM 0 hm
    (insGrow_exponent f β).curry.1 h fun x => by
      rw [insMat_form, re_sum_wickDen, sub_zero]
      exact le_rfl

/-- The exponent is affine in each parameter. -/
private theorem sum_update_wickDen (f : Fin 10) (β : Fin 9 → ℝ) (i : Fin 9) (t : ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) : ∑ j, (Function.update β i t j : ℂ) * wickDen f ℓ j =
      ∑ j, (Function.update β i 0 j : ℂ) * wickDen f ℓ j + t * wickDen f ℓ i := by
  have h : ∀ j, (Function.update β i t j : ℂ) * wickDen f ℓ j =
      Function.update β i 0 j * wickDen f ℓ j + if j = i then t * wickDen f ℓ i else 0 := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- One insertion under the integral. -/
private theorem gIns_integral (f : Fin 10) (i : Fin 9) {P : (Fin 3 → Fin 4 → ℝ) → ℂ}
    (hP : InsGrow P) {h : (Fin 9 → ℝ) → ℂ}
    (hh : ∀ β ∈ gaussDom, h β = ∫ ℓ, P ℓ * exp (-∑ j, (β j : ℂ) * wickDen f ℓ j))
    {β : Fin 9 → ℝ} (hβ : β ∈ gaussDom) :
    gIns i h β = ∫ ℓ, (wickDen f ℓ i * P ℓ) * exp (-∑ j, (β j : ℂ) * wickDen f ℓ j) := by
  have hcont : Continuous fun t => Function.update β i t := continuous_const.update i continuous_id
  have hev : ∀ᶠ t in 𝓝 (β i), Function.update β i t ∈ gaussDom :=
    hcont.continuousAt.eventually (isOpen_gaussDom.mem_nhds (by simpa using hβ))
  obtain ⟨r, hr, hr'⟩ : ∃ r < β i, Function.update β i r ∈ gaussDom :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio (β i)))).exists.imp
      fun _ h => ⟨h.2, h.1⟩
  have hc := QED.Integration.LoopWick.measurePreserving_loopWick_curry 3 4
  have hce := (MeasurableEquiv.curry (Fin 3) (Fin 4) ℝ).measurableEmbedding
  obtain ⟨hm, d, M, hM, hb⟩ := hP.curry
  obtain ⟨-, d', M', hM', hb'⟩ := (hP.mul (insGrow_wickDen f i)).curry
  have hd := SetDModel.sdModel_hasDerivAt_gaussianParameter (posDef_insMat f hr') (d + d')
    (add_nonneg hM hM') 0 (fun x => P (Function.curry x))
    (fun x => ∑ j, (Function.update β i 0 j : ℂ) * wickDen f (Function.curry x) j)
    (fun x => wickDen f (Function.curry x) i) hm (insGrow_exponent f _).curry.1
    (insGrow_wickDen f i).curry.1
    (fun x => (hb x).trans (mul_le_mul (le_add_of_nonneg_right hM')
      (pow_le_pow_right₀ (le_max_left _ _) (by omega)) (by positivity) (by positivity)))
    (fun x => (hb' x).trans (mul_le_mul (le_add_of_nonneg_left hM)
      (pow_le_pow_right₀ (le_max_left _ _) (by omega)) (by positivity) (by positivity)))
    (Ioi_mem_nhds hr) (fun t ht x => by
      rw [← sum_update_wickDen, insMat_form, re_sum_wickDen, sub_zero]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (by
        rw [re_wickDen]; positivity)
      rcases eq_or_ne j i with rfl | hj
      · simpa using (Set.mem_Ioi.1 ht).le
      · simp [hj])
  simp only [← sum_update_wickDen, Function.update_eq_self] at hd
  have heq : (fun t => h (Function.update β i t)) =ᶠ[𝓝 (β i)] fun t =>
      ∫ x : Fin 3 × Fin 4 → ℝ, P (Function.curry x) *
        exp (-∑ j, (Function.update β i t j : ℂ) * wickDen f (Function.curry x) j) :=
    hev.mono fun t ht => (hh _ ht).trans (hc.integral_comp hce _).symm
  rw [gIns, heq.deriv_eq, hd.deriv, ← integral_neg, ← hc.integral_comp hce]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [show MeasurableEquiv.curry (Fin 3) (Fin 4) ℝ x = Function.curry x from rfl]
  ring

/-- The insertions along a list of lines. -/
private theorem foldr_gIns_integral (f : Fin 10) (k : Fin 9 → ℕ) (l : List (Fin 9)) :
    InsGrow (fun ℓ => (l.map fun i => wickDen f ℓ i ^ k i).prod) ∧ ∀ β ∈ gaussDom,
      l.foldr (fun i g => (gIns i)^[k i] g) (gaussMom f) β =
        ∫ ℓ, (l.map fun i => wickDen f ℓ i ^ k i).prod *
          exp (-∑ j, (β j : ℂ) * wickDen f ℓ j) := by
  induction l with
  | nil => exact ⟨by simpa using InsGrow.const 1, fun β _ => by simp [gaussMom]⟩
  | cons i l ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    induction k i with
    | zero => simpa using ih
    | succ n ihn =>
      simp only [Function.iterate_succ_apply', pow_succ', mul_assoc]
      simp only [mul_assoc] at ihn
      refine ⟨(insGrow_wickDen f i).mul ihn.1, fun β hβ => ?_⟩
      simpa only [mul_assoc] using
        gIns_integral f i ihn.1 (fun β hβ => by simpa only [mul_assoc] using ihn.2 β hβ) hβ

/-- Insertions of the denominators in the Gaussian integrand are integrable on `gaussDom`. -/
theorem integrable_insertions (f : Fin 10) (k : Fin 9 → ℕ) {β : Fin 9 → ℝ} (hβ : β ∈ gaussDom) :
    Integrable fun ℓ : Fin 3 → Fin 4 → ℝ =>
      (∏ i, wickDen f ℓ i ^ k i) * exp (-∑ i, (β i : ℂ) * wickDen f ℓ i) := by
  simpa only [← List.ofFn_eq_map, List.prod_ofFn] using
    integrable_insGrow f hβ (foldr_gIns_integral f k (List.finRange 9)).1

/-- **The parametric insertions go under the momentum integral.** -/
theorem gInsPow_gaussMom_eq_integral (f : Fin 10) (k : Fin 9 → ℕ) {β : Fin 9 → ℝ}
    (hβ : β ∈ gaussDom) : gInsPow k (gaussMom f) β = ∫ ℓ : Fin 3 → Fin 4 → ℝ,
      (∏ i, wickDen f ℓ i ^ k i) * exp (-∑ i, (β i : ℂ) * wickDen f ℓ i) := by
  rw [gInsPow]
  simpa only [← List.ofFn_eq_map, List.prod_ofFn] using
    (foldr_gIns_integral f k (List.finRange 9)).2 β hβ

/-- **The order of the insertions is irrelevant.** -/
theorem foldr_gIns_eq_gInsPow (f : Fin 10) (k : Fin 9 → ℕ) {l : List (Fin 9)}
    (hl : l.Perm (List.finRange 9)) {β : Fin 9 → ℝ} (hβ : β ∈ gaussDom) :
    l.foldr (fun i g => (gIns i)^[k i] g) (gGauss (lineCo f) (extCo f) 4) β =
      gInsPow k (gGauss (lineCo f) (extCo f) 4) β := by
  have h : ∀ l' : List (Fin 9), _ := fun l' =>
    foldr_gIns_congr isOpen_gaussDom (fun _ h => integral_gauss_three f h) k l' β hβ
  have hπ : (Real.pi : ℂ) ^ 6 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 Real.pi_ne_zero)
  refine mul_left_cancel₀ hπ ?_
  rw [gInsPow, ← h l, ← h, (foldr_gIns_integral f k l).2 β hβ, (foldr_gIns_integral f k _).2 β hβ]
  simp only [(hl.map _).prod_eq]

end QED.ChainProof.SetEThree

end
