/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.LinkLimit
public import QED.FourLoop.LoopD.Regulated
public import QED.FourLoop.SetFour.InnerLimit

/-!
# Group IV(d): the photon regulators of the products

All products have the four photon lines `s_j` with the power one. A photon mass `μ` and a cutoff
`Λ` replace `1 / s_j` by `photonReg μ Λ s_j`, that is, they multiply the integrand by the product
of the numbers `s_j * photonReg μ Λ s_j`. On the path this product is bounded, uniformly in `μ` and
`Λ`, and tends to one. So an integrable function is a majorant of its regulated versions.

* `photonSq`: the squares of the photon momenta; `regWeight`: the product of the four numbers;
* `norm_regWeight_le`: **the product is at most `256`** for all `μ` and `Λ`;
* `integrable_regulated`, `tendsto_regulated`: a regulated function is integrable, and **its
  integral tends to the integral without regulators** for `μ → 0` and `Λ → ∞`;
* `integrable_fracR`, `integrable_sumR`: the regulated products are integrable on the path;
* `tendsto_sumR`: **the physical limit** of the regulated combination;
* `four_of_regulated`: if the regulated combination has the integral `valueReg`, then the integrand
  has the integral `a1EightSetIVd`;
* `integral_loop`: the integral over the loop momentum first.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace
open QED.FourLoop.LoopC (Mom Term sqAt)
open QED.FourLoop.InnerLight (photonReg photon sqC)

namespace QED.FourLoop.LoopD

/-! ### One photon -/

/-- A photon with regulators is bounded by the photon without them. -/
theorem norm_mul_photonReg_le {s : ℂ} (h0 : 0 < s.re) (h : ‖s‖ ≤ 2 * s.re) (μ Λ : ℝ) :
    ‖s * photonReg μ Λ s‖ ≤ 4 := by
  have key (a : ℝ) : ‖s * (s + (a : ℂ) ^ 2)⁻¹‖ ≤ 2 := by
    have h1 : s.re ≤ ‖s + (a : ℂ) ^ 2‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re]
      exact le_add_of_nonneg_right (sq_nonneg a)
    rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀ (h0.trans_le h1)]
    linarith
  rw [photonReg, mul_sub]
  exact (norm_sub_le _ _).trans (by linarith [key μ, key Λ])

/-- The regulators are removed. -/
theorem tendsto_mul_photonReg {s : ℂ} (h0 : 0 < s.re) :
    Tendsto (fun r : ℝ × ℝ => s * photonReg r.1 r.2 s) (𝓝 0 ×ˢ atTop) (𝓝 1) := by
  have hs : s ≠ 0 := fun h => by simp [h] at h0
  have h1 : Tendsto (fun a : ℝ => (s + (a : ℂ) ^ 2)⁻¹) (𝓝 0) (𝓝 s⁻¹) := by
    have h : Tendsto (fun a : ℝ => s + (a : ℂ) ^ 2) (𝓝 0) (𝓝 (s + ((0 : ℝ) : ℂ) ^ 2)) :=
      Continuous.tendsto (by fun_prop) 0
    rw [Complex.ofReal_zero, zero_pow two_ne_zero, add_zero] at h
    exact h.inv₀ hs
  have h2 : Tendsto (fun a : ℝ => (s + (a : ℂ) ^ 2)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 : Tendsto (fun a : ℝ => (a ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
    refine squeeze_zero' (.of_forall fun a => norm_nonneg _) ?_ h3
    filter_upwards [eventually_gt_atTop 0] with a ha
    rw [norm_inv]
    refine inv_anti₀ (by positivity) (le_trans ?_ (Complex.re_le_norm _))
    rw [Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  have h4 := ((h1.comp tendsto_fst).sub (h2.comp tendsto_snd)).const_mul s
    (x := (𝓝 (0 : ℝ)) ×ˢ (atTop : Filter ℝ))
  rw [sub_zero, mul_inv_cancel₀ hs] at h4
  exact h4

theorem measurable_mul_photonReg (μ Λ : ℝ) : Measurable fun s : ℂ => s * photonReg μ Λ s := by
  unfold photonReg
  fun_prop

/-! ### The four photons -/

/-- The momenta of the photons. -/
def photonRow : Fin 4 → Mom := ![k 0, k 1 - k 0, k 2 - k 1, k 2]

/-- The squares of the photon momenta. -/
def photonSq (m : Fin 5 → Fin 4 → ℂ) (j : Fin 4) : ℂ := sqAt m (photonRow j)

/-- The photon lines of a product. -/
theorem photonSq_eq (F : Fin 3) (m : Fin 5 → Fin 4 → ℂ) (j : Fin 4) :
    photonSq m j = lineD F m j := by
  have h : photonRow j = rowU F j := by revert F j; decide
  rw [photonSq, lineD, h, ite_eq_left j.2, add_zero]

/-- The photon lines as squares of the photon momenta of the light-by-light tensor. -/
theorem photonSq_photon {m : Fin 5 → Fin 4 → ℂ} {z : Fin 3 → Fin 4 → ℂ}
    (h : ∀ i : Fin 3, m (i.castLE (by norm_num)) = -z i) (j : Fin 4) :
    photonSq m j = sqC (photon z j) := by
  have h0 : m 0 = -z 0 := h 0
  have h1 : m 1 = -z 1 := h 1
  have h2 : m 2 = -z 2 := h 2
  fin_cases j <;>
    simp [photonSq, photonRow, sqAt, LoopC.dotC, LoopC.vecAt, k, photon, sqC, Fin.sum_univ_five,
      h0, h1, h2] <;>
    exact Finset.sum_congr rfl fun μ _ => by ring

/-- The product of the four photons with regulators, divided by that without. -/
def regWeight (μ Λ : ℝ) (q : Fin 4 → Fin 4 → ℝ) : ℂ :=
  ∏ j, photonSq (momD q) j * photonReg μ Λ (photonSq (momD q) j)

theorem photonSq_comp (q : Fin 4 → Fin 4 → ℝ) (j : Fin 4) :
    photonSq (momD q) j = ∑ μ, compD (q, 0) (photonRow j) μ ^ 2 := by
  have h := dotOf_gramD (q, 0) (photonRow j) (photonRow j)
  rw [gramD_zero, LoopC.dotOf_gram] at h
  exact h.trans (Finset.sum_congr rfl fun μ _ => (sq _).symm)

/-- **The photons on the path** have squares near the positive axis. -/
theorem photonSq_cone {q : Fin 4 → Fin 4 → ℝ} (hq : Good 0 q) (j : Fin 4) :
    0 < (photonSq (momD q) j).re ∧ ‖photonSq (momD q) j‖ ≤ 2 * (photonSq (momD q) j).re := by
  have hr : photonRow j = rowU 0 j := by revert j; decide
  have hj : (j.castLE (by norm_num) : Fin 14).val < 4 := j.2
  have e : (formU 0).lineAt (gramD (q, 0)) (linesU (j.castLE (by norm_num))) =
      photonSq (momD q) j := by
    rw [lineAt_pathD, photonSq_comp, hr, massU, ite_eq_left (by rw [Fin.lt_def]; exact hj)]
    simp
  have h1 := re_pos hq (t := 0) (j.castLE (by norm_num) : Fin 14)
  have h2 := re_lineD 0 (j.castLE (by norm_num)) (q, 0)
  have h3 := shift_photon_le 0 (j.castLE (by norm_num)) hj q
  have h4 := lenD_sq (q, 0) (photonRow j)
  have h5 : ‖photonSq (momD q) j‖ ≤ lenD (q, 0) (photonRow j) ^ 2 := by
    rw [photonSq_comp, lenD, Real.sq_sqrt (by positivity)]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun μ _ => norm_pow _ _)
  rw [e] at h1 h2
  rw [massU, ite_eq_left (by rw [Fin.lt_def]; exact hj), sizeSq_eq] at h2
  rw [hr] at h4 h5
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h2 h4
  refine ⟨h1, h5.trans ?_⟩
  change _ = ∑ μ, LoopC.momOf (rowU 0 j) q μ ^ 2 -
    LoopC.shiftOf (rowU 0 j) (pathD (QED.DimReg.spatial q)) ^ 2 at h2
  change LoopC.shiftOf (rowU 0 j) (pathD (QED.DimReg.spatial q)) ^ 2 ≤
    (∑ μ, LoopC.momOf (rowU 0 j) q μ ^ 2) / 16 at h3
  linarith [sq_nonneg (LoopC.shiftOf (rowU 0 j) (pathD (QED.DimReg.spatial q)))]

/-- **The product of the photons with regulators**, divided by that without, is bounded uniformly
in the regulators. -/
theorem norm_regWeight_le {q : Fin 4 → Fin 4 → ℝ} (hq : Good 0 q) (μ Λ : ℝ) :
    ‖regWeight μ Λ q‖ ≤ 256 := by
  rw [regWeight, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ =>
    norm_mul_photonReg_le (photonSq_cone hq j).1 (photonSq_cone hq j).2 μ Λ).trans ?_
  norm_num

theorem tendsto_regWeight {q : Fin 4 → Fin 4 → ℝ} (hq : Good 0 q) :
    Tendsto (fun r : ℝ × ℝ => regWeight r.1 r.2 q) (𝓝 0 ×ˢ atTop) (𝓝 1) := by
  have h := tendsto_finsetProd (Finset.univ : Finset (Fin 4)) fun j _ =>
    tendsto_mul_photonReg (photonSq_cone hq j).1
  rwa [Finset.prod_const_one] at h

theorem measurable_momD (i : Fin 5) (μ : Fin 4) : Measurable fun q => momD q i μ := by
  have h (j : Fin 4) : Measurable fun q : Fin 4 → Fin 4 → ℝ =>
      pathD (QED.DimReg.spatial q) j := by
    refine (measurable_pi_apply j).comp (measurable_pathD.comp ?_)
    unfold QED.DimReg.spatial
    fun_prop
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [momD, Fin.snoc_last]
    exact measurable_const
  · simp only [momD, Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun b => ?_) μ
    · simp only [Fin.cons_zero]
      have := h i
      fun_prop
    · simp only [Fin.cons_succ]
      fun_prop

theorem measurable_regWeight (μ Λ : ℝ) : Measurable (regWeight μ Λ) := by
  refine Finset.measurable_fun_prod _ fun j _ => (measurable_mul_photonReg μ Λ).comp ?_
  unfold photonSq LoopC.sqAt LoopC.dotC LoopC.vecAt
  have := measurable_momD
  fun_prop

/-! ### Regulated integrals -/

variable {f : (Fin 4 → Fin 4 → ℝ) → ℂ}

/-- **A regulated function is integrable**, for all regulators. -/
theorem integrable_regulated (hf : Integrable f) (μ Λ : ℝ) :
    Integrable fun q => regWeight μ Λ q * f q :=
  hf.bdd_mul (measurable_regWeight μ Λ).aestronglyMeasurable
    ((ae_good 0).mono fun _ hq => norm_regWeight_le hq μ Λ)

/-- **The limit of the regulators under the integral.** -/
theorem tendsto_regulated (hf : Integrable f) :
    Tendsto (fun r : ℝ × ℝ => ∫ q, regWeight r.1 r.2 q * f q) (𝓝 0 ×ˢ atTop)
      (𝓝 (∫ q, f q)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun q => 256 * ‖f q‖)
    (.of_forall fun r => (integrable_regulated hf r.1 r.2).aestronglyMeasurable)
    (.of_forall fun r => (ae_good 0).mono fun q hq => ?_) (hf.norm.const_mul 256)
    ((ae_good 0).mono fun q hq => ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_regWeight_le hq r.1 r.2) (norm_nonneg _)
  · simpa using (tendsto_regWeight hq).mul_const (f q)

/-- A product with regulators is the product times the weight. -/
theorem fracR_eq (μ Λ : ℝ) (F : Fin 3) (τ : List (Factor Mom) × Term) (q : Fin 4 → Fin 4 → ℝ) :
    fracR μ Λ F (momD q) τ = regWeight μ Λ q * fracV F 4 (momD q) τ := by
  simp only [fracR, regWeight, photonSq_eq F]
  exact mul_comm _ _

/-- **Each product with regulators is integrable** on the path. -/
theorem integrable_fracR {F : Fin 3} {τ : List (Factor Mom) × Term} (h : IsProduct F τ)
    (μ Λ : ℝ) : Integrable fun q => fracR μ Λ F (momD q) τ := by
  simp only [fracR_eq]
  exact integrable_regulated (integrable_fracV h) μ Λ

/-- The combination with regulators is the combination times the weight. -/
theorem sumR_eq (μ Λ : ℝ) (q : Fin 4 → Fin 4 → ℝ) :
    sumR μ Λ (momD q) = regWeight μ Λ q * integrand q := by
  have e (F : Fin 3) : fracR μ Λ F (momD q) = fun τ => regWeight μ Λ q * fracV F 4 (momD q) τ :=
    funext fun _ => fracR_eq μ Λ F _ q
  simp only [sumR, integrand, sumV, combine, e, List.sum_map_mul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun F _ => by ring

theorem integrable_sumR (μ Λ : ℝ) : Integrable fun q => sumR μ Λ (momD q) := by
  simp only [sumR_eq]
  exact integrable_regulated integrable_integrand μ Λ

/-- **The physical limit** of the regulated combination. -/
theorem tendsto_sumR : Tendsto (fun r : ℝ × ℝ => ∫ q, sumR r.1 r.2 (momD q)) (𝓝 0 ×ˢ atTop)
    (𝓝 (∫ q, integrand q)) := by
  simp only [sumR_eq]
  exact tendsto_regulated integrable_integrand

/-- **From fixed regulators to the coefficient.** If the regulated combination has the integral
`valueReg` for all regulators, then the integrand has the integral `a1EightSetIVd`. -/
theorem four_of_regulated (h : ∀ μ Λ : ℝ, 0 < μ → μ ≤ Λ →
    ((Real.pi : ℂ) ^ 8)⁻¹ * ∫ q, sumR μ Λ (momD q) = (InnerLight.valueReg μ Λ 1 : ℂ)) :
    ((Real.pi : ℂ) ^ 8)⁻¹ * ∫ q, integrand q = (InnerLight.a1EightSetIVd : ℂ) := by
  have h1 := (tendsto_sumR.const_mul ((Real.pi : ℂ) ^ 8)⁻¹).mono_left
    (Filter.prod_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))) le_rfl)
  have h2 := (Complex.continuous_ofReal.tendsto _).comp (InnerLight.tendsto_valueReg le_rfl)
  rw [inv_one, InnerLight.massValue_one] at h2
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  have h3 : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [h3.prod_mk (eventually_ge_atTop (1 : ℝ))] with r hr
  exact (h r.1 r.2 hr.1.1 (hr.1.2.le.trans hr.2)).symm

/-! ### The loop momentum first -/

/-- **The integral over the loop momentum first**, then over `k₀, k₁, k₂`. -/
theorem integral_loop (hf : Integrable f) :
    (∀ᵐ a : Fin 3 → Fin 4 → ℝ, Integrable fun l : Fin 4 → ℝ =>
      f (Fin.snoc (α := fun _ => Fin 4 → ℝ) a l)) ∧
    (Integrable fun a : Fin 3 → Fin 4 → ℝ => ∫ l : Fin 4 → ℝ,
      f (Fin.snoc (α := fun _ => Fin 4 → ℝ) a l)) ∧
    ∫ q, f q = ∫ a : Fin 3 → Fin 4 → ℝ, ∫ l : Fin 4 → ℝ,
      f (Fin.snoc (α := fun _ => Fin 4 → ℝ) a l) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => Fin 4 → ℝ) (Fin.last 3)
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => Fin 4 → ℝ) (Fin.last 3)).symm e
  have h1 (p : (Fin 4 → ℝ) × (Fin 3 → Fin 4 → ℝ)) :
      e.symm p = Fin.snoc (α := fun _ => Fin 4 → ℝ) p.2 p.1 :=
    Fin.insertNth_last (α := fun _ => Fin 4 → ℝ) p.1 p.2
  have h2 := (he.integrable_comp_emb e.symm.measurableEmbedding (g := f)).2 hf
  have h3 : Integrable (fun p : (Fin 4 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      f (Fin.snoc (α := fun _ => Fin 4 → ℝ) p.2 p.1)) := h2.congr (.of_forall fun p => by
        simp only [Function.comp_apply, h1])
  have h4 := h3.swap
  refine ⟨h4.prod_right_ae, h4.integral_prod_left, ?_⟩
  rw [← he.integral_comp e.symm.measurableEmbedding]
  simp only [h1]
  exact (integral_prod_symm _ h3)

end QED.FourLoop.LoopD

end

end
