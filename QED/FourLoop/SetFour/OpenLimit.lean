/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenLoopBound
public import QED.FourLoop.SetFour.OpenPowers
public import QED.FourLoop.SetFour.OuterLimitB

/-!
# Group IV(c): absolute convergence and the limit of the regulators

The facts on the open line and on the loop which are used here are hypotheses, proved as `lineFacts`
in `OpenLineFacts.lean` and as `loopFacts` below:

* `LineFacts θ`: the renormalized open line is integrable in the parameter `s` of the inner photon,
  and the integral of its norm is bounded by the line without radiative correction and the loss
  `lineLoss θ`;
* `LoopFacts α β γ`: the loop is soft and falls as in `tensorSize α β`, and its change with the mass
  is bounded by the logarithm of the ratio and the power `γ` of the inverse mass.

From them follow, for `4 θ < α`, `2 θ < β < 1` and `0 < γ`:

* `integrableOn_density_of`: the integral of the coefficient converges absolutely;
* `integrable_densityReg`, `tendsto_valueReg`: the photon regulators can be removed at a fixed mass
  of the loop;
* `tendsto_massValue`, `massValue_sub`: a heavy loop decouples, with a bound of the change;
* `regLimitPV_of_facts`: the limit of all regulators is `a1EightSetIVc`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open QED.TotalProof.Lbl (sqE electronDen loopTensor photonE sqE_nonneg)
open QED.FourLoop.LoopB (masslessPhotons photons PhotonBound photonBound_photons
  photonBound_massless)

namespace QED.FourLoop.OpenPhoton

/-! ### The hypotheses -/

/-- What is used of the open line. -/
structure LineFacts (θ : ℝ) : Prop where
  /-- The bound of the integral over the parameter of the inner photon. -/
  bound : ∃ C : ℝ, ∀ k₁ k₃ : E4, k₁ ≠ 0 → k₃ ≠ 0 → ∀ (a : Fin 3 → Fin 4) (u ρ : Fin 4),
    IntegrableOn (fun s => radLine s k₁ k₃ a u ρ) (Ioi 0) ∧
      ∫ s in Ioi 0, ‖radLine s k₁ k₃ a u ρ‖ ≤ C * lineSize k₁ k₃ * lineLoss θ k₁ k₃

/-- What is used of the closed loop. -/
structure LoopFacts (α β γ : ℝ) : Prop where
  /-- The loop is soft in each photon and falls with the largest momentum. -/
  bound : ∃ C : ℝ, ∀ (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4),
    ‖loopTensor k₁ k₃ a u ρ‖ ≤ C * tensorSize α β (k₁, k₃)
  /-- The change with the mass of the loop. -/
  mass : ∃ C : ℝ, ∀ (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) (r t : ℝ), 0 < r → r ≤ t →
    t ≤ 1 → ‖r • loopTensor (r • k₁) (r • k₃) a u ρ - t • loopTensor (t • k₁) (t • k₃) a u ρ‖ ≤
      C * t ^ γ * Real.log (t / r) * tensorSize α β (k₁, k₃)

/-- The facts on the loop from bounds with the exponents `1`, `3 / 4` and `1 / 4`. -/
theorem LoopFacts.of_bounds
    (hb : ∃ C : ℝ, ∀ k₁ k₃ : E4, ∀ a u ρ, ‖loopTensor k₁ k₃ a u ρ‖ ≤
      C * min 1 (min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖)) * (1 + ‖k₁‖ + ‖k₃‖) ^ (-(3 / 4) : ℝ))
    (hd : ∃ C : ℝ, ∀ k₁ k₃ : E4, ∀ a u ρ, ∀ r t : ℝ, 0 < r → r ≤ t → t ≤ 1 →
      ‖r • loopTensor (r • k₁) (r • k₃) a u ρ - t • loopTensor (t • k₁) (t • k₃) a u ρ‖ ≤
        C * t ^ (1 / 4 : ℝ) * Real.log (t / r) *
          min 1 (min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖)) * (1 + ‖k₁‖ + ‖k₃‖) ^ (-(3 / 4) : ℝ)) :
    LoopFacts 1 (3 / 4) (1 / 4) where
  bound := hb.imp fun C h k₁ k₃ a u ρ => by
    simpa only [tensorSize, Real.rpow_one, mul_assoc] using h k₁ k₃ a u ρ
  mass := hd.imp fun C h k₁ k₃ a u ρ r t h1 h2 h3 => by
    simpa only [tensorSize, Real.rpow_one, mul_assoc] using h k₁ k₃ a u ρ r t h1 h2 h3

/-- The bounds of the closed loop. -/
theorem loopFacts : LoopFacts 1 (3 / 4) (1 / 4) := .of_bounds loopTensor_bound loopTensor_mass

/-! ### The integral over the region -/

/-- A tensor with the indices of the three photons, the external photon and the derivative. -/
abbrev Tensor := (Fin 3 → Fin 4) → Fin 4 → Fin 4 → ℂ

/-- The open line contracted with a tensor. -/
noncomputable def lineSum (W : E4 × E4 → Tensor) (x : ℝ × E4 × E4) : ℂ :=
  ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4, radLine x.1 x.2.1 x.2.2 a u ρ * W x.2 a u ρ

/-- The sum of the norms of the components of the line. -/
noncomputable def lineNorm (x : ℝ × E4 × E4) : ℝ :=
  ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4, ‖radLine x.1 x.2.1 x.2.2 a u ρ‖

theorem lineNorm_nonneg (x : ℝ × E4 × E4) : 0 ≤ lineNorm x := by unfold lineNorm; positivity

/-- The function which dominates all integrands. -/
noncomputable def dominant (α β : ℝ) (x : ℝ × E4 × E4) : ℝ :=
  masslessPhotons x.2 * tensorSize α β x.2 * lineNorm x

theorem masslessPhotons_nonneg (k : E4 × E4) : 0 ≤ masslessPhotons k :=
  inv_nonneg.2 (mul_nonneg (mul_nonneg (sqE_nonneg _) (sqE_nonneg _)) (sqE_nonneg _))

theorem dominant_nonneg (α β : ℝ) (x : ℝ × E4 × E4) : 0 ≤ dominant α β x :=
  mul_nonneg (mul_nonneg (masslessPhotons_nonneg _) (tensorSize_nonneg _ _ _)) (lineNorm_nonneg _)

theorem volume_region : (volume : Measure (ℝ × E4 × E4)).restrict region =
    (volume.restrict (Ioi 0)).prod volume := by
  rw [Measure.volume_eq_prod, region, ← Measure.prod_restrict, Measure.restrict_univ]

/-- A property of almost all pairs of momenta holds almost everywhere in the region. -/
theorem ae_region {P : E4 × E4 → Prop} (h : ∀ᵐ k, P k) :
    ∀ᵐ x ∂(volume : Measure (ℝ × E4 × E4)).restrict region, 0 < x.1 ∧ P x.2 := by
  refine Eventually.and ?_ ?_
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with x hx
    exact hx.1
  · rw [volume_region]
    exact Measure.quasiMeasurePreserving_snd.ae h

variable {θ α β γ : ℝ}

theorem aesm_lineNorm :
    AEStronglyMeasurable lineNorm (volume.restrict region) := by
  unfold lineNorm
  exact Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun u _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun ρ _ => (radLine_measurable a u ρ).norm

theorem aesm_lineSum {W : E4 × E4 → Tensor}
    (hW : ∀ a u ρ, Measurable fun k => W k a u ρ) :
    AEStronglyMeasurable (lineSum W) (volume.restrict region) := by
  unfold lineSum
  exact Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun u _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun ρ _ =>
        (radLine_measurable a u ρ).mul ((hW a u ρ).comp measurable_snd).aestronglyMeasurable

/-- **Absolute convergence** in the parameter of the inner photon and the two momenta. -/
theorem LineFacts.integrableOn_dominant (L : LineFacts θ) (hθ : 0 ≤ θ) (hα : 4 * θ < α)
    (hβ : 2 * θ < β) : IntegrableOn (dominant α β) region := by
  obtain ⟨C, hC⟩ := L.bound
  have hm : AEStronglyMeasurable (dominant α β) (volume.restrict region) :=
    (((LoopB.measurable_masslessPhotons.mul (measurable_tensorSize α β)).comp
      measurable_snd).aestronglyMeasurable).mul aesm_lineNorm
  have hn {k : E4 × E4} (h1 : k.1 ≠ 0) (h3 : k.2 ≠ 0) :
      IntegrableOn (fun s => lineNorm (s, k)) (Ioi 0) ∧
        ∫ s in Ioi 0, lineNorm (s, k) ≤ 1024 * (C * lineSize k.1 k.2 * lineLoss θ k.1 k.2) := by
    have i0 (a : Fin 3 → Fin 4) (u ρ : Fin 4) := (hC k.1 k.2 h1 h3 a u ρ).1.norm
    have i1 (a : Fin 3 → Fin 4) (u : Fin 4) := integrable_finsetSum Finset.univ fun ρ _ => i0 a u ρ
    have i2 (a : Fin 3 → Fin 4) := integrable_finsetSum Finset.univ fun u _ => i1 a u
    refine ⟨integrable_finsetSum Finset.univ fun a _ => i2 a, ?_⟩
    simp only [lineNorm]
    rw [integral_finsetSum _ fun a _ => i2 a]
    calc _ ≤ ∑ _a : Fin 3 → Fin 4, ∑ _u : Fin 4, ∑ _ρ : Fin 4,
          C * lineSize k.1 k.2 * lineLoss θ k.1 k.2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [integral_finsetSum _ fun u _ => i1 a u]
          refine Finset.sum_le_sum fun u _ => ?_
          rw [integral_finsetSum _ fun ρ _ => i0 a u ρ]
          exact Finset.sum_le_sum fun ρ _ => (hC k.1 k.2 h1 h3 a u ρ).2
      _ = _ := by simp; ring
  have hne : ∀ᵐ k : E4 × E4, k.1 ≠ 0 ∧ k.2 ≠ 0 := by
    filter_upwards [LoopB.ae_axes] with k ⟨h1, h3, _⟩
    exact ⟨norm_pos_iff.1 (LoopB.norm_pos_of_axes h1), norm_pos_iff.1 (LoopB.norm_pos_of_axes h3)⟩
  rw [volume_region] at hm
  rw [IntegrableOn, volume_region, integrable_prod_iff' hm]
  refine ⟨?_, ((integrable_majorantAt hθ hα hβ).const_mul (1024 * C)).mono'
    hm.norm.prod_swap.integral_prod_right' ?_⟩
  · filter_upwards [hne] with k ⟨h1, h3⟩
    exact (hn h1 h3).1.const_mul (masslessPhotons k * tensorSize α β k)
  · filter_upwards [hne] with k ⟨h1, h3⟩
    have hp : 0 ≤ masslessPhotons k * tensorSize α β k :=
      mul_nonneg (masslessPhotons_nonneg _) (tensorSize_nonneg _ _ _)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc ∫ s in Ioi 0, ‖dominant α β (s, k)‖ =
          masslessPhotons k * tensorSize α β k * ∫ s in Ioi 0, lineNorm (s, k) := by
          rw [← integral_const_mul]
          exact integral_congr_ae (.of_forall fun s => Real.norm_of_nonneg (dominant_nonneg _ _ _))
      _ ≤ masslessPhotons k * tensorSize α β k *
          (1024 * (C * lineSize k.1 k.2 * lineLoss θ k.1 k.2)) :=
          mul_le_mul_of_nonneg_left (hn h1 h3).2 hp
      _ = _ := by rw [majorantAt, masslessPhotons]; ring

/-! ### The integrand for a tensor and a photon factor -/

/-- The integrand with the weight `w` of the inner photon, the factor `Φ` of the three photons and
the tensor `W`. -/
noncomputable def integrandOf (w : ℝ → ℝ) (Φ : E4 × E4 → ℝ) (W : E4 × E4 → Tensor)
    (x : ℝ × E4 × E4) : ℝ := w x.1 * Φ x.2 * (lineSum W x).re

theorem norm_lineSum_le {B : ℝ} {W : E4 × E4 → Tensor} {x : ℝ × E4 × E4}
    (hW : ∀ a u ρ, ‖W x.2 a u ρ‖ ≤ B * tensorSize α β x.2) :
    ‖lineSum W x‖ ≤ B * (tensorSize α β x.2 * lineNorm x) := by
  calc ‖lineSum W x‖ ≤ ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4,
        ‖radLine x.1 x.2.1 x.2.2 a u ρ‖ * (B * tensorSize α β x.2) :=
        norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun u _ => norm_sum_le_of_le _
          fun ρ _ => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hW a u ρ) (norm_nonneg _))
    _ = _ := by simp only [← Finset.sum_mul, lineNorm]; ring

/-- Every integrand is below a multiple of `dominant`. -/
theorem ae_integrandOf_le {w : ℝ → ℝ} {Φ : E4 × E4 → ℝ} {W : E4 × E4 → Tensor} {B : ℝ}
    (hw : ∀ s, 0 < s → |w s| ≤ 1) (hΦ : PhotonBound Φ)
    (hW : ∀ k a u ρ, ‖W k a u ρ‖ ≤ B * tensorSize α β k) :
    ∀ᵐ x ∂(volume : Measure (ℝ × E4 × E4)).restrict region,
      ‖integrandOf w Φ W x‖ ≤ B * dominant α β x := by
  filter_upwards [ae_region LoopB.ae_axes] with x ⟨hs, hk⟩
  have h1 := norm_lineSum_le (x := x) (hW x.2)
  have h2 : 0 ≤ B * (tensorSize α β x.2 * lineNorm x) := (norm_nonneg _).trans h1
  have h3 : |Φ x.2| ≤ masslessPhotons x.2 := hΦ x.2 hk
  rw [integrandOf, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, dominant]
  calc _ ≤ 1 * masslessPhotons x.2 * (B * (tensorSize α β x.2 * lineNorm x)) :=
        mul_le_mul (mul_le_mul (hw _ hs) h3 (abs_nonneg _) zero_le_one)
          ((Complex.abs_re_le_norm _).trans h1) (abs_nonneg _)
          (mul_nonneg zero_le_one (masslessPhotons_nonneg _))
    _ = _ := by ring

theorem LineFacts.integrableOn_integrandOf (L : LineFacts θ) (hθ : 0 ≤ θ) (hα : 4 * θ < α)
    (hβ : 2 * θ < β) {w : ℝ → ℝ} {Φ : E4 × E4 → ℝ} {W : E4 × E4 → Tensor} {B : ℝ}
    (hwm : Measurable w) (hΦm : Measurable Φ) (hWm : ∀ a u ρ, Measurable fun k => W k a u ρ)
    (hw : ∀ s, 0 < s → |w s| ≤ 1) (hΦ : PhotonBound Φ)
    (hW : ∀ k a u ρ, ‖W k a u ρ‖ ≤ B * tensorSize α β k) :
    IntegrableOn (integrandOf w Φ W) region := by
  refine ((L.integrableOn_dominant hθ hα hβ).const_mul B).mono' ?_ (ae_integrandOf_le hw hΦ hW)
  exact ((hwm.comp measurable_fst).mul (hΦm.comp measurable_snd)).aestronglyMeasurable.mul
    (Complex.measurable_re.comp_aemeasurable (aesm_lineSum hWm).aemeasurable).aestronglyMeasurable

/-! ### The loop with the mass `M` -/

/-- The loop with the mass `M` in units of the electron mass, with the factor `1 / M`. -/
noncomputable def loopAt (M : ℝ) (k : E4 × E4) : Tensor := fun a u ρ =>
  M⁻¹ • loopTensor (M⁻¹ • k.1) (M⁻¹ • k.2) a u ρ

theorem measurable_loopAt (M : ℝ) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Measurable fun k => loopAt M k a u ρ := by
  have h : Measurable fun k : E4 × E4 => ((M⁻¹ • k.1, M⁻¹ • k.2) : E4 × E4) := by fun_prop
  exact ((loopTensor_measurable a u ρ).comp h).const_smul M⁻¹

/-- The size of the loop at the scaled momenta. -/
theorem tensorSize_scale (hα : 0 ≤ α) (hβ : 0 ≤ β) {M : ℝ} (hM : 1 ≤ M) (k : E4 × E4) :
    tensorSize α β (M⁻¹ • k.1, M⁻¹ • k.2) ≤ M ^ β * tensorSize α β k := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have hi0 : 0 < M⁻¹ := inv_pos.2 hM0
  have hi : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  have hle (v : E4) : ‖M⁻¹ • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg hi0.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hi
  have h1 : min 1 (min ‖M⁻¹ • k.1‖ (min ‖M⁻¹ • k.2 - M⁻¹ • k.1‖ ‖M⁻¹ • k.2‖)) ≤
      min 1 (min ‖k.1‖ (min ‖k.2 - k.1‖ ‖k.2‖)) := by
    rw [← smul_sub]
    exact min_le_min_left _ (min_le_min (hle _) (min_le_min (hle _) (hle _)))
  have h2 : (1 + ‖M⁻¹ • k.1‖ + ‖M⁻¹ • k.2‖) ^ (-β) ≤ M ^ β * (1 + ‖k.1‖ + ‖k.2‖) ^ (-β) := by
    have h3 : M⁻¹ * (1 + ‖k.1‖ + ‖k.2‖) ≤ 1 + ‖M⁻¹ • k.1‖ + ‖M⁻¹ • k.2‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hi0.le]
      linarith
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)).trans (le_of_eq ?_)
    rw [Real.mul_rpow hi0.le (by positivity), Real.inv_rpow hM0.le, Real.rpow_neg hM0.le, inv_inv]
  calc _ ≤ min 1 (min ‖k.1‖ (min ‖k.2 - k.1‖ ‖k.2‖)) ^ α *
        (M ^ β * (1 + ‖k.1‖ + ‖k.2‖) ^ (-β)) :=
        mul_le_mul (Real.rpow_le_rpow (by positivity) h1 hα) h2 (by positivity) (by positivity)
    _ = _ := by rw [tensorSize]; ring

/-- One constant for the bound of the loop at all masses. -/
theorem LoopFacts.exists_loopAt_le (T : LoopFacts α β γ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 1 ≤ M → ∀ k a u ρ,
      ‖loopAt M k a u ρ‖ ≤ C * M ^ (β - 1) * tensorSize α β k := by
  obtain ⟨C, hC⟩ := T.bound
  refine ⟨max C 0, le_max_right _ _, fun M hM k a u ρ => ?_⟩
  have hM0 : 0 < M := one_pos.trans_le hM
  have h0 := tensorSize_nonneg α β k
  have h1 := tensorSize_nonneg α β (M⁻¹ • k.1, M⁻¹ • k.2)
  rw [loopAt, norm_smul, Real.norm_of_nonneg (by positivity), Real.rpow_sub_one hM0.ne']
  calc _ ≤ M⁻¹ * (max C 0 * (M ^ β * tensorSize α β k)) := by
        refine mul_le_mul_of_nonneg_left ((hC _ _ a u ρ).trans ?_) (by positivity)
        exact mul_le_mul (le_max_left _ _) (tensorSize_scale hα hβ hM k) h1 (le_max_right _ _)
    _ = _ := by ring

theorem contraction_eq {M : ℝ} (hM : M ≠ 0) (x : ℝ × E4 × E4) :
    (contraction M x.1 x.2.1 x.2.2).re = M * (lineSum (loopAt M) x).re := by
  rw [← Complex.re_ofReal_mul]
  congr 1
  simp only [contraction, lineSum, loopAt, Finset.mul_sum, Complex.real_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun ρ _ => ?_
  have : (M : ℂ) ≠ 0 := by exact_mod_cast hM
  push_cast
  field_simp

theorem densityReg_eq (μ Λ : ℝ) {M : ℝ} (hM : M ≠ 0) (x : ℝ × E4 × E4) :
    densityReg μ Λ M x = M * integrandOf (photonW μ Λ) (photons μ Λ) (loopAt M) x := by
  rw [densityReg, contraction_eq hM, integrandOf, photons]; ring

theorem density_eq (x : ℝ × E4 × E4) :
    density x = integrandOf (fun _ => 1) masslessPhotons (loopAt 1) x := by
  rw [density, contraction_eq one_ne_zero, integrandOf, masslessPhotons]; ring

private theorem pull_mass {M : ℝ} (hM : M ≠ 0) (J : ℝ) :
    -(1 / (3072 * Real.pi ^ 4 * M)) * (M * J) = -(1 / (3072 * Real.pi ^ 4)) * J := by
  have := Real.pi_ne_zero
  field_simp

theorem valueReg_eq (μ Λ : ℝ) {M : ℝ} (hM : M ≠ 0) :
    valueReg μ Λ M = -(1 / (3072 * Real.pi ^ 4)) *
      ∫ x in region, integrandOf (photonW μ Λ) (photons μ Λ) (loopAt M) x := by
  simp only [valueReg, densityReg_eq μ Λ hM]
  rw [integral_const_mul, pull_mass hM]

theorem massValue_eq {M : ℝ} (hM : M ≠ 0) : massValue M = -(1 / (3072 * Real.pi ^ 4)) *
    ∫ x in region, integrandOf (fun _ => 1) masslessPhotons (loopAt M) x := by
  have h (x : ℝ × E4 × E4) : (sqE x.2.1 * sqE (x.2.2 - x.2.1) * sqE x.2.2)⁻¹ *
      (contraction M x.1 x.2.1 x.2.2).re =
        M * integrandOf (fun _ => 1) masslessPhotons (loopAt M) x := by
    rw [contraction_eq hM, integrandOf, masslessPhotons]; ring
  simp only [massValue, h]
  rw [integral_const_mul, pull_mass hM]

/-! ### Convergence and the limit of the photon regulators -/

theorem photonW_mem {μ Λ s : ℝ} (hμ : 0 ≤ μ) (h : μ ≤ Λ) (hs : 0 < s) : |photonW μ Λ s| ≤ 1 := by
  obtain ⟨h0, h1⟩ := LoopB.regWeight_mem hμ h hs
  exact (abs_of_nonneg h0).trans_le h1

theorem measurable_photonW (μ Λ : ℝ) : Measurable (photonW μ Λ) := by unfold photonW; fun_prop

section Main

variable (L : LineFacts θ) (T : LoopFacts α β γ) (hθ : 0 ≤ θ) (hα : 4 * θ < α) (hβ : 2 * θ < β)
include L T hθ hα hβ

private theorem integrableOn_massless {M : ℝ} (hM : 1 ≤ M) :
    IntegrableOn (integrandOf (fun _ => 1) masslessPhotons (loopAt M)) region := by
  obtain ⟨C, -, hC⟩ := T.exists_loopAt_le (by linarith) (by linarith)
  exact L.integrableOn_integrandOf hθ hα hβ measurable_const LoopB.measurable_masslessPhotons
    (measurable_loopAt M) (fun _ _ => by simp) photonBound_massless (hC M hM)

/-- **The integral of the coefficient converges absolutely.** -/
theorem integrableOn_density_of : IntegrableOn density region := by
  rw [show density = _ from funext density_eq]
  exact integrableOn_massless L T hθ hα hβ le_rfl

theorem integrable_densityReg {μ Λ M : ℝ} (hμ : 0 ≤ μ) (hΛ : μ ≤ Λ) (hM : 1 ≤ M) :
    IntegrableOn (densityReg μ Λ M) region := by
  obtain ⟨C, -, hC⟩ := T.exists_loopAt_le (by linarith) (by linarith)
  rw [show densityReg μ Λ M = _ from funext (densityReg_eq μ Λ (by positivity : M ≠ 0))]
  exact (L.integrableOn_integrandOf hθ hα hβ (measurable_photonW μ Λ)
    (LoopB.measurable_photons μ Λ) (measurable_loopAt M) (fun _ hs => photonW_mem hμ hΛ hs)
      (photonBound_photons hμ hΛ) (hC M hM)).const_mul M

/-- **The photon limit** at a fixed mass of the loop. -/
theorem tendsto_valueReg {M : ℝ} (hM : 1 ≤ M) :
    Tendsto (fun r : ℝ × ℝ => valueReg r.1 r.2 M) (𝓝[>] 0 ×ˢ atTop) (𝓝 (massValue M)) := by
  obtain ⟨C, -, hC⟩ := T.exists_loopAt_le (by linarith) (by linarith)
  have hM0 : M ≠ 0 := by positivity
  have hmu : Tendsto (fun r : ℝ × ℝ => r.1) (𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) :=
    (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := atTop)).mono_right nhdsWithin_le_nhds
  have hla : Tendsto (fun r : ℝ × ℝ => r.2) (𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)) atTop :=
    tendsto_snd
  have hev : ∀ᶠ r : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 ≤ r.1 ∧ r.1 ≤ r.2 := by
    have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x < 1 := Ioo_mem_nhdsGT one_pos
    filter_upwards [h1.prod_mk (eventually_ge_atTop (1 : ℝ))] with r hr
    exact ⟨hr.1.1.le, hr.1.2.le.trans hr.2⟩
  simp only [valueReg_eq _ _ hM0]
  rw [massValue_eq hM0]
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
    (fun x => C * M ^ (β - 1) * dominant α β x) ?_ ?_
      ((L.integrableOn_dominant hθ hα hβ).const_mul _) ?_)
  · filter_upwards [hev] with r hr
    exact (L.integrableOn_integrandOf hθ hα hβ (measurable_photonW r.1 r.2)
      (LoopB.measurable_photons r.1 r.2) (measurable_loopAt M)
        (fun _ hs => photonW_mem hr.1 hr.2 hs) (photonBound_photons hr.1 hr.2) (hC M hM)).1
  · filter_upwards [hev] with r hr
    exact ae_integrandOf_le (fun _ hs => photonW_mem hr.1 hr.2 hs)
      (photonBound_photons hr.1 hr.2) (hC M hM)
  · filter_upwards [ae_region LoopB.ae_axes] with x ⟨hs, h1, h3, h2⟩
    have hw : Tendsto (fun r : ℝ × ℝ => photonW r.1 r.2 x.1) (𝓝[>] 0 ×ˢ atTop) (𝓝 1) := by
      have a1 := (((hmu.pow 2).mul_const x.1).neg).rexp
      have a2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (((tendsto_pow_atTop two_ne_zero).comp hla).atTop_mul_const hs)
      simpa [photonW] using a1.sub a2
    have hp {s : ℝ} (hs : 0 < s) : Tendsto (fun r : ℝ × ℝ => photonE r.1 r.2 s)
        (𝓝[>] 0 ×ˢ atTop) (𝓝 s⁻¹) := by
      have a1 : Tendsto (fun r : ℝ × ℝ => 1 / (s + r.1 ^ 2)) (𝓝[>] 0 ×ˢ atTop)
          (𝓝 (1 / (s + 0 ^ 2))) :=
        tendsto_const_nhds.div ((hmu.pow 2).const_add s) (by positivity)
      have a2 : Tendsto (fun r : ℝ × ℝ => 1 / (s + r.2 ^ 2)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_left _ s ((tendsto_pow_atTop two_ne_zero).comp hla))
      simpa [photonE] using a1.sub a2
    have hP := ((hp (LoopB.sqE_pos h1)).mul (hp (LoopB.sqE_pos h2))).mul (hp (LoopB.sqE_pos h3))
    rw [← mul_inv, ← mul_inv] at hP
    exact (hw.mul hP).mul_const _

/-! ### Heavy loops -/

/-- The bound of the value for a heavy loop. -/
theorem exists_massValue_le : ∃ K : ℝ, ∀ M : ℝ, 1 ≤ M → |massValue M| ≤ K * M ^ (β - 1) := by
  obtain ⟨C, -, hC⟩ := T.exists_loopAt_le (by linarith) (by linarith)
  refine ⟨1 / (3072 * Real.pi ^ 4) * (C * ∫ x in region, dominant α β x), fun M hM => ?_⟩
  have h := norm_integral_le_of_norm_le ((L.integrableOn_dominant hθ hα hβ).const_mul _)
    (ae_integrandOf_le (w := fun _ => 1) (fun _ _ => by simp) photonBound_massless (hC M hM))
  rw [integral_const_mul, Real.norm_eq_abs] at h
  rw [massValue_eq (by positivity), abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq (by ring))

/-- **Heavy loops decouple.** -/
theorem tendsto_massValue (hβ1 : β < 1) : Tendsto massValue atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_massValue_le L T hθ hα hβ
  have h : Tendsto (fun M : ℝ => K * M ^ (β - 1)) atTop (𝓝 (K * 0)) := by
    have := (tendsto_rpow_neg_atTop (sub_pos.2 hβ1)).const_mul K
    simpa only [neg_sub] using this
  rw [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop 1] with M hM using hK M hM

/-- The change of the value with the mass of the loop. -/
theorem exists_massValue_sub_le : ∃ K : ℝ, ∀ M₁ M₂ : ℝ, 1 ≤ M₁ → M₁ ≤ M₂ →
    |massValue M₂ - massValue M₁| ≤ K * M₁ ^ (-γ) * Real.log (M₂ / M₁) := by
  obtain ⟨C, hC⟩ := T.mass
  refine ⟨1 / (3072 * Real.pi ^ 4) * (C * ∫ x in region, dominant α β x), fun M₁ M₂ h1 h12 => ?_⟩
  have h2 := h1.trans h12
  have p1 : 0 < M₁ := one_pos.trans_le h1
  have p2 : 0 < M₂ := one_pos.trans_le h2
  have hW (k : E4 × E4) (a u ρ) : ‖(loopAt M₂ k - loopAt M₁ k) a u ρ‖ ≤
      C * M₁ ^ (-γ) * Real.log (M₂ / M₁) * tensorSize α β k := by
    have h := hC k.1 k.2 a u ρ M₂⁻¹ M₁⁻¹ (inv_pos.2 p2) (inv_anti₀ p1 h12)
      (inv_le_one_of_one_le₀ h1)
    rwa [inv_div_inv, Real.inv_rpow p1.le, ← Real.rpow_neg p1.le] at h
  have h := norm_integral_le_of_norm_le ((L.integrableOn_dominant hθ hα hβ).const_mul _)
    (ae_integrandOf_le (w := fun _ => 1) (W := fun k => loopAt M₂ k - loopAt M₁ k)
      (fun _ _ => by simp) photonBound_massless hW)
  have e : ∫ x in region, integrandOf (fun _ => 1) masslessPhotons
      (fun k => loopAt M₂ k - loopAt M₁ k) x =
        (∫ x in region, integrandOf (fun _ => 1) masslessPhotons (loopAt M₂) x) -
          ∫ x in region, integrandOf (fun _ => 1) masslessPhotons (loopAt M₁) x := by
    rw [← integral_sub (integrableOn_massless L T hθ hα hβ h2)
      (integrableOn_massless L T hθ hα hβ h1)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [integrandOf, lineSum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Complex.sub_re]
  rw [e, integral_const_mul, Real.norm_eq_abs] at h
  rw [massValue_eq p2.ne', massValue_eq p1.ne', ← mul_sub, abs_mul, abs_neg,
    abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq (by ring))

theorem massValue_sub (hγ : 0 < γ) : ∃ ω : ℝ → ℝ, Tendsto ω atTop (𝓝 0) ∧ ∀ M₁ M₂ : ℝ, 1 < M₁ →
    M₁ ≤ M₂ → |massValue M₂ - massValue M₁| ≤ ω M₁ * Real.log (M₂ / M₁) := by
  obtain ⟨K, hK⟩ := exists_massValue_sub_le L T hθ hα hβ
  refine ⟨fun M => K * M ^ (-γ), ?_, fun M₁ M₂ h1 h2 => hK M₁ M₂ h1.le h2⟩
  simpa using (tendsto_rpow_neg_atTop hγ).const_mul K

/-! ### All regulators -/

/-- **The limit of all regulators**, in the order of the existing groups. -/
theorem regLimitPV_of_facts (hβ1 : β < 1) (hγ : 0 < γ) {m : ℝ} (hm : 0 < m) :
    ChainProof.RegLink.RegLimitPV a1EightSetIVc (setIVcValue m) := by
  obtain ⟨ω, hω, hsub⟩ := massValue_sub L T hθ hα hβ hγ
  have hs : Tendsto (fun M : ℝ => M / m) atTop atTop := tendsto_id.atTop_div_const hm
  refine ChainProof.RegDecouple.regLimitPV_pvValue_of_logLipschitz (M₀ := m)
    (Ainf := fun M => massValue (M / m)) (ω := fun M => ω (M / m)) (fun M hM => ?_)
    (by simp only [div_self hm.ne', massValue_one])
    ((tendsto_massValue L T hθ hα hβ hβ1).comp hs) (hω.comp hs) fun M₁ M₂ h1 h12 => ?_
  · have hr : Tendsto (fun r : ℝ × ℝ => (r.1 / m, r.2 / m)) (𝓝[>] 0 ×ˢ atTop)
        (𝓝[>] 0 ×ˢ atTop) := by
      refine Tendsto.prodMap (f := fun x : ℝ => x / m) (g := fun x : ℝ => x / m) ?_ hs
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Tendsto (fun x : ℝ => x / m) (𝓝 0) (𝓝 (0 / m)) :=
          (continuous_id.div_const m).tendsto 0
        rw [zero_div] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx using div_pos hx hm
    have h := (tendsto_valueReg L T hθ hα hβ ((one_le_div hm).2 hM)).comp hr
    exact h
  · have h := hsub (M₁ / m) (M₂ / m) ((one_lt_div hm).2 h1) (by gcongr)
    rwa [div_div_div_cancel_right₀ hm.ne'] at h

end Main

end QED.FourLoop.OpenPhoton

end
