/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OuterBound
public import QED.FourLoop.SetFour.OuterRegB
import QED.FourLoop.SetFour.LoopMassWords

/-!
# Group IV(b): the outer integral, the limit of the photon regulators and the large loop mass

The outer integral needs one fact on the two-loop tensor, `TensorFacts`: the bound of the
renormalized tensor. The same bound of the tensor with one mass insertion is
`exists_massTensor_bound`. From them follow

* `TensorFacts.integrable_integrandIVb`, `TensorFacts.integrable_integrandAt`, and
  `TensorFacts.integrable_regContraction` before the real part is taken;
* `TensorFacts.tendsto_setIVbFlavour`: the limit of the photon regulators at a fixed loop mass;
* `TensorFacts.tendsto_setIVbLimit`, `TensorFacts.exists_logLipschitz_setIVbLimit`: the contribution
  of a loop of large mass vanishes, with a bound of its change by the logarithm of the mass ratio.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-! ### The facts on the inner tensor -/

/-- What the outer integral needs of the two-loop tensor. -/
structure TensorFacts : Prop where
  /-- The renormalized tensor vanishes at soft photons, is integrable in `s` and decays when all
  three photons are hard. -/
  rad : ∃ C δ : ℝ, 0 < δ ∧ ∀ (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4),
    IntegrableOn (fun s => radTensor s k₁ k₃ a u ρ) (Ioi 0) ∧
    ∫ s in Ioi (0 : ℝ), ‖radTensor s k₁ k₃ a u ρ‖ ≤
      C * (min 1 (‖k₁‖ + ‖k₃‖) ^ δ * (1 + min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖)) ^ (-δ))

/-- Each component of a tensor is measurable. -/
def TensorMeasurable (W : E4 → E4 → SoftTensor) : Prop :=
  ∀ a u ρ, Measurable fun k : E4 × E4 => W k.1 k.2 a u ρ

theorem TensorBound.mono {C C' δ δ' : ℝ} (hC : C ≤ C') (hC' : 0 ≤ C') (hδ : δ' ≤ δ) (h0 : 0 < δ')
    {W : E4 → E4 → SoftTensor} (h : TensorBound C δ W) : TensorBound C' δ' W :=
  fun k₁ k₃ a u ρ => (h k₁ k₃ a u ρ).trans
    (mul_le_mul hC (softSize_le hδ h0 _) (softSize_nonneg _ _) hC')

theorem TensorBound.add_smul {C C' δ : ℝ} {V W : E4 → E4 → SoftTensor} (hV : TensorBound C δ V)
    (hW : TensorBound C' δ W) (c : ℝ) :
    TensorBound (C + |c| * C') δ fun k₁ k₃ => V k₁ k₃ + (c : ℂ) • W k₁ k₃ := by
  intro k₁ k₃ a u ρ
  calc _ ≤ ‖V k₁ k₃ a u ρ‖ + |c| * ‖W k₁ k₃ a u ρ‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        simp
    _ ≤ C * softSize δ (k₁, k₃) + |c| * (C' * softSize δ (k₁, k₃)) :=
        add_le_add (hV _ _ _ _ _) (mul_le_mul_of_nonneg_left (hW _ _ _ _ _) (abs_nonneg c))
    _ = _ := by ring

/-! ### The outer integral for a given tensor -/

theorem photonE_abs_le {μ Λ s : ℝ} (hμ : 0 ≤ μ) (h : μ ≤ Λ) (hs : 0 < s) :
    |photonE μ Λ s| ≤ s⁻¹ := by
  have h1 : 1 / (s + Λ ^ 2) ≤ 1 / (s + μ ^ 2) := by gcongr
  have h2 : 1 / (s + μ ^ 2) ≤ s⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hs (by nlinarith [sq_nonneg μ])
  have h3 : 0 < 1 / (s + Λ ^ 2) := by positivity
  rw [photonE, abs_of_nonneg (by linarith)]
  linarith

/-- The three regulated photons. -/
noncomputable def photons (μ Λ : ℝ) (k : E4 × E4) : ℝ :=
  photonE μ Λ (sqE k.1) * photonE μ Λ (sqE (k.2 - k.1)) * photonE μ Λ (sqE k.2)

/-- The three massless photons. -/
noncomputable def masslessPhotons (k : E4 × E4) : ℝ := (sqE k.1 * sqE (k.2 - k.1) * sqE k.2)⁻¹

theorem measurable_photons (μ Λ : ℝ) : Measurable (photons μ Λ) := by
  have h : Measurable (photonE μ Λ) := by unfold photonE; fun_prop
  exact ((h.comp (measurable_sqE.comp measurable_fst)).mul
    (h.comp (measurable_sqE.comp (measurable_snd.sub measurable_fst)))).mul
      (h.comp (measurable_sqE.comp measurable_snd))

theorem measurable_masslessPhotons : Measurable masslessPhotons :=
  (((measurable_sqE.comp measurable_fst).mul
    (measurable_sqE.comp (measurable_snd.sub measurable_fst))).mul
      (measurable_sqE.comp measurable_snd)).inv

theorem sqE_pos {k : E4} (h : ∀ μ, k μ ≠ 0) : 0 < sqE k :=
  (pow_pos (norm_pos_of_axes h) 2).trans_le (norm_sq_le_sqE k)

/-- The photon factor `Φ` is below that of massless photons, almost everywhere. -/
def PhotonBound (Φ : E4 × E4 → ℝ) : Prop :=
  ∀ k : E4 × E4, (∀ μ, k.1 μ ≠ 0) ∧ (∀ μ, k.2 μ ≠ 0) ∧ (∀ μ, (k.2 - k.1) μ ≠ 0) →
    |Φ k| ≤ (sqE k.1 * sqE (k.2 - k.1) * sqE k.2)⁻¹

theorem photonBound_photons {μ Λ : ℝ} (hμ : 0 ≤ μ) (h : μ ≤ Λ) : PhotonBound (photons μ Λ) := by
  intro k ⟨h1, h3, h2⟩
  rw [photons, abs_mul, abs_mul, mul_inv, mul_inv]
  have p1 := sqE_pos h1
  have p2 := sqE_pos h2
  have p3 := sqE_pos h3
  exact mul_le_mul (mul_le_mul (photonE_abs_le hμ h p1) (photonE_abs_le hμ h p2) (abs_nonneg _)
    (by positivity)) (photonE_abs_le hμ h p3) (abs_nonneg _) (by positivity)

theorem photonBound_massless : PhotonBound masslessPhotons := by
  intro k ⟨h1, h3, h2⟩
  have p1 := sqE_pos h1
  have p2 := sqE_pos h2
  have p3 := sqE_pos h3
  rw [masslessPhotons, abs_of_nonneg (by positivity)]

theorem measurable_lineSum (y : ℝ) {W : E4 → E4 → SoftTensor} (hW : TensorMeasurable W) :
    Measurable fun k : E4 × E4 => lineSum y (W k.1 k.2) k := by
  unfold lineSum
  exact Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun u _ =>
    Finset.measurable_fun_sum _ fun ρ _ => (measurable_lineForm y a u ρ).mul (hW a u ρ)

section Outer

variable {C δ : ℝ} {Φ : E4 × E4 → ℝ} {W : E4 → E4 → SoftTensor}

/-- The integrand is below the majorant, uniformly in the photon regulators. -/
theorem ae_lineSum_le (hC : 0 ≤ C) (hδ : 0 < δ) (hΦ : PhotonBound Φ) (hW : TensorBound C δ W)
    {y : ℝ} (hy : 0 < y) : ∀ᵐ k : E4 × E4,
      ‖Φ k * (lineSum y (W k.1 k.2) k).re‖ ≤ max 1 y ^ 2 * C * outerMajorant δ k := by
  filter_upwards [ae_axes] with k hk
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (norm_nonneg _)).trans
    ((lineSum_le_majorant hδ hC hk (hW k.1 k.2) (hΦ k hk)).1 y hy)

/-- **The outer integral converges.** -/
theorem integrable_lineSum (hC : 0 ≤ C) (hδ : 0 < δ) (hm : Measurable Φ) (hΦ : PhotonBound Φ)
    (hWm : TensorMeasurable W) (hW : TensorBound C δ W) {y : ℝ} (hy : 0 < y) :
    Integrable fun k : E4 × E4 => Φ k * (lineSum y (W k.1 k.2) k).re :=
  ((integrable_outerMajorant hδ).const_mul _).mono'
    (hm.mul (Complex.measurable_re.comp (measurable_lineSum y hWm))).aestronglyMeasurable
    (ae_lineSum_le hC hδ hΦ hW hy)

theorem contraction_re (y : ℝ) (W : E4 → E4 → SoftTensor) (k : E4 × E4) :
    (contraction y W k).re = y ^ 2 * (lineSum y (W k.1 k.2) k).re := by
  rw [contraction_eq, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem integrable_contraction (hC : 0 ≤ C) (hδ : 0 < δ) (hm : Measurable Φ) (hΦ : PhotonBound Φ)
    (hWm : TensorMeasurable W) (hW : TensorBound C δ W) {y : ℝ} (hy : 0 < y) :
    Integrable fun k : E4 × E4 => Φ k * (contraction y W k).re := by
  refine ((integrable_lineSum hC hδ hm hΦ hWm hW hy).const_mul (y ^ 2)).congr
    (.of_forall fun k => ?_)
  simp only [contraction_re]
  ring

/-- The same before the real part is taken. -/
theorem integrable_contractionC {C δ : ℝ} {Φ : E4 × E4 → ℝ} {W : E4 → E4 → SoftTensor}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hm : Measurable Φ) (hΦ : PhotonBound Φ) (hWm : TensorMeasurable W)
    (hW : TensorBound C δ W) {y : ℝ} (hy : 0 < y) :
    Integrable fun k : E4 × E4 => (Φ k : ℂ) * contraction y W k := by
  have h : Integrable fun k : E4 × E4 => (Φ k : ℂ) * lineSum y (W k.1 k.2) k := by
    refine ((integrable_outerMajorant hδ).const_mul (max 1 y ^ 2 * C)).mono'
      ((Complex.measurable_ofReal.comp hm).mul (measurable_lineSum y hWm)).aestronglyMeasurable ?_
    filter_upwards [ae_axes] with k hk
    rw [norm_mul, Complex.norm_real]
    exact (lineSum_le_majorant hδ hC hk (hW k.1 k.2) (hΦ k hk)).1 y hy
  refine (h.const_mul ((y : ℂ) ^ 2)).congr (.of_forall fun k => ?_)
  simp only [contraction_eq]
  ring

/-- The integral with massless photons and one power of the mass taken out twice. -/
noncomputable def outerValue (y : ℝ) (W : E4 → E4 → SoftTensor) : ℝ :=
  ∫ k : E4 × E4, masslessPhotons k * (lineSum y (W k.1 k.2) k).re

theorem abs_outerValue_le (hC : 0 ≤ C) (hδ : 0 < δ) (hW : TensorBound C δ W) {y : ℝ} (hy : 0 < y)
    (hy1 : y ≤ 1) : |outerValue y W| ≤ C * ∫ k, outerMajorant δ k := by
  have h := norm_integral_le_of_norm_le ((integrable_outerMajorant hδ).const_mul _)
    (ae_lineSum_le hC hδ photonBound_massless hW hy)
  rwa [integral_const_mul, max_eq_left hy1, one_pow, one_mul] at h

theorem abs_outerValue_sub_le (hC : 0 ≤ C) (hδ : 0 < δ) (hWm : TensorMeasurable W)
    (hW : TensorBound C δ W) {y z : ℝ} (hz : 0 < z) (hzy : z ≤ y) (hy1 : y ≤ 1) :
    |outerValue y W - outerValue z W| ≤ Real.log (y / z) * (C * ∫ k, outerMajorant δ k) := by
  have hi {x : ℝ} (hx : 0 < x) := integrable_lineSum hC hδ measurable_masslessPhotons
    photonBound_massless hWm hW hx
  rw [outerValue, outerValue, ← integral_sub (hi (hz.trans_le hzy)) (hi hz)]
  have e : ∫ k, Real.log (y / z) * C * outerMajorant δ k =
      Real.log (y / z) * (C * ∫ k, outerMajorant δ k) := by
    rw [integral_const_mul, mul_assoc]
  rw [← e, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_outerMajorant hδ).const_mul _) ?_
  filter_upwards [ae_axes] with k hk
  rw [← mul_sub, ← Complex.sub_re, norm_mul]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (norm_nonneg _)).trans
    ((lineSum_le_majorant hδ hC hk (hW k.1 k.2) (photonBound_massless k hk)).2 y z hz hzy hy1)

end Outer

/-! ### The consequences -/

namespace TensorFacts

/-- One constant and one exponent for both tensors. -/
theorem common (F : TensorFacts) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
    (∀ k₁ k₃ a u ρ, IntegrableOn (fun s => radTensor s k₁ k₃ a u ρ) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), ‖radTensor s k₁ k₃ a u ρ‖ ≤ C * softSize δ (k₁, k₃)) ∧
    TensorBound C δ massTensor := by
  obtain ⟨C₁, δ₁, h1, H1⟩ := F.rad
  obtain ⟨C₂, δ₂, h2, H2⟩ := exists_massTensor_bound
  have H1' (k₁ k₃ a u ρ) : ∫ s in Ioi (0 : ℝ), ‖radTensor s k₁ k₃ a u ρ‖ ≤
      C₁ * softSize δ₁ (k₁, k₃) := (H1 k₁ k₃ a u ρ).2
  have H2' : TensorBound C₂ δ₂ massTensor := H2
  have hC : 0 ≤ max (max C₁ C₂) 0 := le_max_right _ _
  have hC1 : C₁ ≤ max (max C₁ C₂) 0 := (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : C₂ ≤ max (max C₁ C₂) 0 := (le_max_right _ _).trans (le_max_left _ _)
  have hδ : 0 < min δ₁ δ₂ := lt_min h1 h2
  refine ⟨max (max C₁ C₂) 0, min δ₁ δ₂, hC, hδ, fun k₁ k₃ a u ρ => ⟨(H1 k₁ k₃ a u ρ).1, ?_⟩,
    H2'.mono hC2 hC (min_le_right _ _) hδ⟩
  exact (H1' k₁ k₃ a u ρ).trans (mul_le_mul hC1
    (softSize_le (min_le_left _ _) hδ (k₁, k₃)) (softSize_nonneg _ _) hC)

theorem reg_eq {μ Λ : ℝ} (hμ : 0 < μ) (h : μ ≤ Λ) (d : ℝ) (k₁ k₃ : E4)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) : regTensor μ Λ d k₁ k₃ a u ρ =
      (∫ s in Ioi (0 : ℝ), regWeight μ Λ s • radTensor s k₁ k₃ a u ρ) +
        ((d - massShiftE μ Λ : ℝ) : ℂ) * massTensor k₁ k₃ a u ρ := by
  simp only [regTensor_eq_integral hμ h, regWeight, Complex.real_smul]

/-- The regulated tensor has the bound of the renormalized one. -/
theorem reg_bound {C δ : ℝ}
    (hR : ∀ k₁ k₃ a u ρ, IntegrableOn (fun s => radTensor s k₁ k₃ a u ρ) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), ‖radTensor s k₁ k₃ a u ρ‖ ≤ C * softSize δ (k₁, k₃))
    (hM : TensorBound C δ massTensor) {μ Λ : ℝ} (hμ : 0 < μ) (h : μ ≤ Λ) (d : ℝ) :
    TensorBound (C + |d - massShiftE μ Λ| * C) δ (regTensor μ Λ d) := by
  intro k₁ k₃ a u ρ
  have h1 : ‖∫ s in Ioi (0 : ℝ), regWeight μ Λ s • radTensor s k₁ k₃ a u ρ‖ ≤
      C * softSize δ (k₁, k₃) := by
    refine (norm_integral_le_of_norm_le (hR k₁ k₃ a u ρ).1.norm ?_).trans (hR k₁ k₃ a u ρ).2
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact norm_regWeight_smul_le hμ.le h hs _
  rw [reg_eq hμ h]
  refine (norm_add_le_of_le h1 (le_of_eq (norm_mul _ _))).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, add_mul, mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hM k₁ k₃ a u ρ) (abs_nonneg _)) _

theorem reg_measurable (μ Λ d : ℝ) : TensorMeasurable (regTensor μ Λ d) := by
  intro a u ρ
  have hp : Measurable (photonE μ Λ) := by unfold photonE; fun_prop
  exact (measurable_innerTensor hp a u ρ).add ((measurable_massTensor a u ρ).const_mul (d : ℂ))

/-- The regulated tensor without regulators. -/
theorem tendsto_reg (F : TensorFacts) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μ Λ d : ι → ℝ} (hμ : Tendsto μ l (𝓝[>] 0)) (hΛ : Tendsto Λ l atTop) {L : ℝ}
    (hd : Tendsto (fun r => d r - massShiftE (μ r) (Λ r)) l (𝓝 L)) (k₁ k₃ : E4)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Tendsto (fun r => regTensor (μ r) (Λ r) (d r) k₁ k₃ a u ρ) l
      (𝓝 (renTensor k₁ k₃ a u ρ + (L : ℂ) * massTensor k₁ k₃ a u ρ)) := by
  obtain ⟨C, δ, -, -, hR, -⟩ := F.common
  have hμ' := tendsto_nhdsWithin_iff.1 hμ
  have h1 := (tendsto_regWeight_integral hμ hΛ (hR k₁ k₃ a u ρ).1).add
    (((Complex.continuous_ofReal.tendsto L).comp hd).mul_const (massTensor k₁ k₃ a u ρ))
  refine h1.congr' ?_
  filter_upwards [hμ'.2, hμ'.1.eventually_le_const one_pos, hΛ.eventually_ge_atTop 1]
    with r h1 h2 h3
  exact (reg_eq h1 (h2.trans h3) (d r) k₁ k₃ a u ρ).symm

theorem ren_measurable (F : TensorFacts) : TensorMeasurable renTensor := by
  intro a u ρ
  have hμ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => by simp only [mem_Ioi]; positivity⟩
  refine measurable_of_tendsto_metrizable (fun n : ℕ => reg_measurable (1 / ((n : ℝ) + 1)) n
    (massShiftE (1 / ((n : ℝ) + 1)) n) a u ρ) (tendsto_pi_nhds.2 fun k => ?_)
  have h := F.tendsto_reg (d := fun n : ℕ => massShiftE (1 / ((n : ℝ) + 1)) n) hμ
    tendsto_natCast_atTop_atTop (L := 0) (by simp) k.1 k.2 a u ρ
  simpa using h

theorem ren_bound {C δ : ℝ} (hR : ∀ k₁ k₃ a u ρ,
    IntegrableOn (fun s => radTensor s k₁ k₃ a u ρ) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), ‖radTensor s k₁ k₃ a u ρ‖ ≤ C * softSize δ (k₁, k₃)) :
    TensorBound C δ renTensor :=
  fun k₁ k₃ a u ρ => (norm_integral_le_integral_norm _).trans (hR k₁ k₃ a u ρ).2

/-- **The integral of the coefficient converges.** -/
theorem integrable_integrandIVb (F : TensorFacts) : Integrable integrandIVb := by
  obtain ⟨C, δ, hC, hδ, hR, -⟩ := F.common
  exact integrable_contraction hC hδ measurable_masslessPhotons photonBound_massless
    F.ren_measurable (ren_bound hR) one_pos

theorem integrable_integrandAt (F : TensorFacts) {m μ Λ M : ℝ} (hm : 0 < m) (hμ : 0 < μ)
    (h : μ ≤ Λ) (hM : 0 < M) : Integrable (integrandAt m μ Λ M) := by
  obtain ⟨C, δ, hC, hδ, hR, hN⟩ := F.common
  have hμ' : 0 < μ / M := div_pos hμ hM
  have h' : μ / M ≤ Λ / M := by gcongr
  exact integrable_contraction (by positivity) hδ (measurable_photons _ _)
    (photonBound_photons hμ'.le h') (reg_measurable _ _ _) (reg_bound hR hN hμ' h' _)
    (div_pos hm hM)

/-- **The complex integrand at fixed regulators is integrable**, for any relative mass shift `d`. -/
theorem integrable_regContraction (F : TensorFacts) {y μ Λ : ℝ} (hy : 0 < y)
    (hμ : 0 < μ) (h : μ ≤ Λ) (d : ℝ) : Integrable fun k : E4 × E4 =>
      ((photonE μ Λ (sqE k.1) * photonE μ Λ (sqE (k.2 - k.1)) * photonE μ Λ (sqE k.2) : ℝ) : ℂ) *
        contraction y (regTensor μ Λ d) k := by
  obtain ⟨C, δ, hC, hδ, hR, hN⟩ := F.common
  exact integrable_contractionC (by positivity) hδ (measurable_photons _ _)
    (photonBound_photons hμ.le h) (reg_measurable _ _ _) (reg_bound hR hN hμ h d) hy

/-- **The photon regulators can be removed** at a fixed mass of the loop. -/
theorem tendsto_setIVbFlavour (F : TensorFacts) {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    Tendsto (fun r : ℝ × ℝ => setIVbFlavour m r.1 r.2 M) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (setIVbLimit m M)) := by
  obtain ⟨C, δ, hC, hδ, hR, hN⟩ := F.common
  obtain ⟨t1, t2⟩ := tendsto_scale hM
  have hd := tendsto_massShiftE hm hM
  have hy : 0 < m / M := div_pos hm hM
  set L := 3 / 2 * Real.log (M / m)
  refine Tendsto.const_mul _ ?_
  have hev : ∀ᶠ r : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 < r.1 / M ∧ r.1 / M ≤ r.2 / M ∧
      |massShiftE (r.1 / m) (r.2 / m) - massShiftE (r.1 / M) (r.2 / M)| ≤ |L| + 1 := by
    filter_upwards [eventually_regulators, hd.abs.eventually_le_const (lt_add_one |L|)]
      with r hr hr'
    exact ⟨div_pos hr.1 hM, by gcongr; exact hr.2.1, hr'⟩
  refine tendsto_integral_filter_of_dominated_convergence
    (fun k => (m / M) ^ 2 * (max 1 (m / M) ^ 2 * (C + (|L| + 1) * C) * outerMajorant δ k))
    ?_ ?_ (((integrable_outerMajorant hδ).const_mul _).const_mul _) ?_
  · filter_upwards [eventually_regulators] with r hr
    exact (F.integrable_integrandAt hm hr.1 hr.2.1 hM).1
  · filter_upwards [hev] with r ⟨h1, h2, h3⟩
    have hb : TensorBound (C + (|L| + 1) * C) δ (regTensor (r.1 / M) (r.2 / M)
        (massShiftE (r.1 / m) (r.2 / m))) :=
      TensorBound.mono (by gcongr) (by positivity) le_rfl hδ (reg_bound hR hN h1 h2 _)
    filter_upwards [ae_lineSum_le (by positivity) hδ (photonBound_photons h1.le h2) hb hy]
      with k hk
    have e : integrandAt m r.1 r.2 M k = (m / M) ^ 2 * (photons (r.1 / M) (r.2 / M) k *
        (lineSum (m / M) (regTensor (r.1 / M) (r.2 / M) (massShiftE (r.1 / m) (r.2 / m))
          k.1 k.2) k).re) := by
      rw [integrandAt, contraction_re, photons]; ring
    rw [e, norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hk (by positivity)
  · filter_upwards [ae_axes] with k ⟨h1, h3, h2⟩
    have hp {s : ℝ} (hs : 0 < s) : Tendsto (fun r : ℝ × ℝ => photonE (r.1 / M) (r.2 / M) s)
        (𝓝[>] 0 ×ˢ atTop) (𝓝 s⁻¹) := by
      have a1 : Tendsto (fun r : ℝ × ℝ => 1 / (s + (r.1 / M) ^ 2)) (𝓝[>] 0 ×ˢ atTop)
          (𝓝 (1 / (s + 0 ^ 2))) :=
        tendsto_const_nhds.div (((t1.mono_right nhdsWithin_le_nhds).pow 2).const_add s)
          (by positivity)
      have a2 : Tendsto (fun r : ℝ × ℝ => 1 / (s + (r.2 / M) ^ 2)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_left _ s ((tendsto_pow_atTop two_ne_zero).comp t2))
      simpa [photonE] using a1.sub a2
    have hP := ((hp (sqE_pos h1)).mul (hp (sqE_pos h2))).mul (hp (sqE_pos h3))
    have hW : Tendsto (fun r : ℝ × ℝ => contraction (m / M) (regTensor (r.1 / M) (r.2 / M)
        (massShiftE (r.1 / m) (r.2 / m))) k) (𝓝[>] 0 ×ˢ atTop)
        (𝓝 (contraction (m / M) (fun k₁ k₃ => renTensor k₁ k₃ + (L : ℂ) • massTensor k₁ k₃) k)) :=
      tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun ρ _ =>
        (F.tendsto_reg t1 t2 hd k.1 k.2 a u ρ).const_mul _
    have h := hP.mul ((Complex.continuous_re.tendsto _).comp hW)
    rw [← mul_inv, ← mul_inv] at h
    exact h

/-- The limit in terms of the two outer integrals. -/
theorem setIVbLimit_eq (F : TensorFacts) {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    setIVbLimit m M = -(1 / (3072 * Real.pi ^ 4)) * (m / M * (outerValue (m / M) renTensor +
      3 / 2 * Real.log (M / m) * outerValue (m / M) massTensor)) := by
  obtain ⟨C, δ, hC, hδ, hR, hN⟩ := F.common
  have hy : 0 < m / M := div_pos hm hM
  have i1 := integrable_lineSum hC hδ measurable_masslessPhotons photonBound_massless
    F.ren_measurable (ren_bound hR) hy
  have i2 := integrable_lineSum hC hδ measurable_masslessPhotons photonBound_massless
    measurable_massTensor hN hy
  rw [outerValue, outerValue, ← integral_const_mul, ← integral_add i1 (i2.const_mul _),
    setIVbLimit]
  have e : ∫ k : E4 × E4, (sqE k.1 * sqE (k.2 - k.1) * sqE k.2)⁻¹ * (contraction (m / M)
      (fun k₁ k₃ => renTensor k₁ k₃ + ((3 / 2 * Real.log (M / m) : ℝ) : ℂ) • massTensor k₁ k₃)
        k).re = (m / M) ^ 2 * ∫ k : E4 × E4,
          (masslessPhotons k * (lineSum (m / M) (renTensor k.1 k.2) k).re +
            3 / 2 * Real.log (M / m) *
              (masslessPhotons k * (lineSum (m / M) (massTensor k.1 k.2) k).re)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only [contraction_re, lineSum_add_smul, Complex.add_re, Complex.re_ofReal_mul,
      masslessPhotons]
    ring
  have g {c y : ℝ} (J : ℝ) (hc : c ≠ 0) (hy : y ≠ 0) :
      -(1 / (c * y)) * (y ^ 2 * J) = -(1 / c) * (y * J) := by field_simp
  rw [e]
  exact g _ (by positivity) hy.ne'

end TensorFacts

theorem setIVbLimit_self {m : ℝ} (hm : 0 < m) : setIVbLimit m m = a1EightSetIVb := by
  simp only [setIVbLimit, div_self hm.ne', Real.log_one, mul_zero, Complex.ofReal_zero, zero_smul,
    add_zero, mul_one, a1EightSetIVb, integrandIVb]

/-! ### The large mass of the loop -/

/-- The bound of the contribution of a loop with the mass `x`, in units of the external mass. -/
noncomputable def heavyBound (K x : ℝ) : ℝ := K * ((4 + 3 * Real.log x) / x)

theorem tendsto_heavyBound (K : ℝ) : Tendsto (heavyBound K) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => 4 * x⁻¹ + 3 * (Real.log x / x)) atTop (𝓝 (4 * 0 + 3 * 0)) :=
    (tendsto_inv_atTop_zero.const_mul 4).add
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 3)
  have h2 := h1.const_mul K
  simp only [mul_zero, add_zero] at h2
  refine h2.congr fun x => ?_
  rw [heavyBound]; ring

/-- The change of `y (A y + (3/2) log (1/y) B y)` if `A` and `B` are bounded by `N` and change by at
most `N` times the logarithm of the ratio. -/
theorem heavy_change {N y z A A' B B' : ℝ} (hz : 0 < z) (hzy : z ≤ y) (hy1 : y ≤ 1)
    (hA : |A| ≤ N) (hB : |B| ≤ N) (hB' : |B'| ≤ N) (dA : |A - A'| ≤ Real.log (y / z) * N)
    (dB : |B - B'| ≤ Real.log (y / z) * N) :
    |z * (A' + 3 / 2 * Real.log z⁻¹ * B') - y * (A + 3 / 2 * Real.log y⁻¹ * B)| ≤
      y * (4 + 3 * Real.log y⁻¹) * N * Real.log (y / z) := by
  have hy := hz.trans_le hzy
  have hN : 0 ≤ N := (abs_nonneg _).trans hA
  set l := Real.log (y / z) with hl
  have hl0 : 0 ≤ l := Real.log_nonneg ((one_le_div hz).2 hzy)
  have hz' : Real.log z⁻¹ = Real.log y⁻¹ + l := by
    rw [hl, Real.log_div hy.ne' hz.ne', Real.log_inv, Real.log_inv]; ring
  have hq0 : 0 ≤ Real.log y⁻¹ := Real.log_nonneg ((one_le_inv₀ hy).2 hy1)
  set q := Real.log y⁻¹
  have hyz : y - z ≤ l * y := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hy hz)
    rw [inv_div] at this
    calc y - z = (1 - z / y) * y := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right this hy.le
  have key {G G' : ℝ} (hG : |G| ≤ N) (dG : |G - G'| ≤ l * N) :
      |z * G' - y * G| ≤ 2 * (y * l * N) := by
    have e : z * G' - y * G = -(z * (G - G')) - (y - z) * G := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos hz, abs_of_nonneg (sub_nonneg.2 hzy)]
    calc _ ≤ y * (l * N) + l * y * N :=
          add_le_add (mul_le_mul hzy dG (abs_nonneg _) hy.le)
            (mul_le_mul hyz hG (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have k1 := key hA dA
  have k2 := key hB dB
  have k3 : |z * l * B'| ≤ y * l * N := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hzy hl0) hB' (abs_nonneg _) (by positivity)
  have e : z * (A' + 3 / 2 * (q + l) * B') - y * (A + 3 / 2 * q * B) =
      (z * A' - y * A) + (3 / 2 * q * (z * B' - y * B) + 3 / 2 * (z * l * B')) := by ring
  rw [hz', e]
  calc _ ≤ |z * A' - y * A| + (3 / 2 * q * |z * B' - y * B| + 3 / 2 * |z * l * B'|) := by
        refine (abs_add_le _ _).trans (add_le_add_right ((abs_add_le _ _).trans (le_of_eq ?_)) _)
        rw [abs_mul (3 / 2 * q), abs_mul (3 / 2 : ℝ) (z * l * B'), abs_of_nonneg (by positivity),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    _ ≤ 2 * (y * l * N) + (3 / 2 * q * (2 * (y * l * N)) + 3 / 2 * (y * l * N)) := by gcongr
    _ ≤ _ := by
        have : 0 ≤ y * l * N := by positivity
        nlinarith

namespace TensorFacts

/-- **A heavy loop decouples**, with the bound of its change that the sum over the regulator
fermions needs. -/
theorem exists_heavyBound (F : TensorFacts) {m : ℝ} (hm : 0 < m) : ∃ K : ℝ, 0 ≤ K ∧
    (∀ M, m ≤ M → |setIVbLimit m M| ≤ heavyBound K (M / m)) ∧
    ∀ M₁ M₂ : ℝ, m ≤ M₁ → M₁ ≤ M₂ →
      |setIVbLimit m M₂ - setIVbLimit m M₁| ≤ heavyBound K (M₁ / m) * Real.log (M₂ / M₁) := by
  obtain ⟨C, δ, hC, hδ, hR, hN⟩ := F.common
  have hJ : 0 ≤ ∫ k, outerMajorant δ k := integral_nonneg fun k => outerMajorant_nonneg δ k
  set N := C * ∫ k, outerMajorant δ k with hNdef
  have hN0 : 0 ≤ N := mul_nonneg hC hJ
  have hπ := Real.pi_pos
  set c := 1 / (3072 * Real.pi ^ 4) with hc
  have hc0 : 0 < c := by positivity
  have ha {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) : |outerValue y renTensor| ≤ N :=
    abs_outerValue_le hC hδ (ren_bound hR) hy hy1
  have hb {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) : |outerValue y massTensor| ≤ N :=
    abs_outerValue_le hC hδ hN hy hy1
  refine ⟨c * N, by positivity, fun M hM => ?_, fun M₁ M₂ h1 h2 => ?_⟩
  · have hM0 := hm.trans_le hM
    have hy : 0 < m / M := div_pos hm hM0
    have hy1 : m / M ≤ 1 := (div_le_one hM0).2 hM
    have hq : 0 ≤ Real.log (M / m) := Real.log_nonneg ((one_le_div hm).2 hM)
    rw [F.setIVbLimit_eq hm hM0, abs_mul, abs_neg, abs_of_pos hc0, abs_mul, abs_of_pos hy]
    have h3 : |outerValue (m / M) renTensor + 3 / 2 * Real.log (M / m) *
        outerValue (m / M) massTensor| ≤ (4 + 3 * Real.log (M / m)) * N := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 / 2 * Real.log (M / m))]
      have := mul_le_mul_of_nonneg_left (hb hy hy1)
        (by positivity : 0 ≤ 3 / 2 * Real.log (M / m))
      nlinarith [ha hy hy1, mul_nonneg hq hN0]
    calc _ ≤ c * (m / M * ((4 + 3 * Real.log (M / m)) * N)) := by gcongr
      _ = _ := by rw [heavyBound]; field_simp
  · have hM1 := hm.trans_le h1
    have hM2 := hM1.trans_le h2
    have hz : 0 < m / M₂ := div_pos hm hM2
    have hy : 0 < m / M₁ := div_pos hm hM1
    have hzy : m / M₂ ≤ m / M₁ := by gcongr
    have hy1 : m / M₁ ≤ 1 := (div_le_one hM1).2 h1
    have e : m / M₁ / (m / M₂) = M₂ / M₁ := by field_simp
    have dA := abs_outerValue_sub_le hC hδ F.ren_measurable (ren_bound hR) hz hzy hy1
    have dB := abs_outerValue_sub_le hC hδ measurable_massTensor hN hz hzy hy1
    have key := heavy_change hz hzy hy1 (ha hy hy1) (hb hy hy1) (hb hz (hzy.trans hy1)) dA dB
    rw [e, inv_div, inv_div] at key
    rw [F.setIVbLimit_eq hm hM2, F.setIVbLimit_eq hm hM1, ← mul_sub, abs_mul, abs_neg,
      abs_of_pos hc0]
    refine (mul_le_mul_of_nonneg_left key hc0.le).trans (le_of_eq ?_)
    rw [heavyBound]
    field_simp

theorem tendsto_setIVbLimit (F : TensorFacts) {m : ℝ} (hm : 0 < m) :
    Tendsto (setIVbLimit m) atTop (𝓝 0) := by
  obtain ⟨K, -, h, -⟩ := F.exists_heavyBound hm
  refine squeeze_zero_norm' ?_ ((tendsto_heavyBound K).comp (tendsto_id.atTop_div_const hm))
  filter_upwards [eventually_ge_atTop m] with M hM
  exact h M hM

/-- The bound in the form of `regLimitPV_pvValue_of_logLipschitz`. -/
theorem exists_logLipschitz_setIVbLimit (F : TensorFacts) {m : ℝ} (hm : 0 < m) :
    ∃ (ω : ℝ → ℝ) (M₀ : ℝ), Tendsto ω atTop (𝓝 0) ∧ ∀ M₁ M₂ : ℝ, M₀ < M₁ → M₁ ≤ M₂ →
      |setIVbLimit m M₂ - setIVbLimit m M₁| ≤ ω M₁ * Real.log (M₂ / M₁) := by
  obtain ⟨K, -, -, h⟩ := F.exists_heavyBound hm
  exact ⟨fun M => heavyBound K (M / m), m,
    (tendsto_heavyBound K).comp (tendsto_id.atTop_div_const hm),
    fun M₁ M₂ h1 h2 => h M₁ M₂ h1.le h2⟩

end TensorFacts

end QED.FourLoop.LoopB

end
