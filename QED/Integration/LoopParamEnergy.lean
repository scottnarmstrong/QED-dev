/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopParamAlgebra
import QED.Integration.LoopWickRot
import QED.Integration.TwoLoopParametric

/-!
# The scalar Feynman parameter integral at fixed spatial momenta

At fixed spatial momenta, the absolute energy integral of the combined denominator is
bounded by a constant times the inverse square root of the Symanzik determinant.
-/

public section

open Complex MeasureTheory Set Matrix Filter
open scoped Real

namespace QED.Integration.LoopParam

open Feynman (simplexSet simplexPoint simplexComb)
open Spatial (quadForm)

variable {L m : ℕ}

/-- The barycentric combination of the line denominators. -/
@[expose] noncomputable def paramDenomLoopParam
    (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) (ε : ℝ) (x : Fin m → ℝ) (t : Fin L → ℝ)
    (v : Fin L → Fin 3 → ℝ) : ℂ :=
  simplexComb (fun i => lineDenom α p M ε i (loopMomenta t v)) x

/-- The constant term after completing the square in the energy variables. -/
@[expose] noncomputable def shiftedConstLoopParam
    (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) (ε : ℝ) (x : Fin m → ℝ) (v : Fin L → Fin 3 → ℝ) : ℂ :=
  (quadForm (symanzikMatrix α (simplexPoint x)) (v + spatialShift α p (simplexPoint x)) : ℂ) +
    ((symanzikV α p M (simplexPoint x) : ℂ) - (ε : ℂ) * I)

/-- The energy integral at fixed parameter and spatial momentum. -/
@[expose] noncomputable def energyValueLoopParam
    (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) (ε : ℝ) (x : Fin m → ℝ) (v : Fin L → Fin 3 → ℝ) : ℂ :=
  ∫ t : Fin L → ℝ, (paramDenomLoopParam α p M ε x t v ^ (m + 1))⁻¹

variable (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ) (M : Fin (m + 1) → ℝ)
  {ε : ℝ}

theorem paramDenom_im_loopParam (x : Fin m → ℝ) (t : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :
    (paramDenomLoopParam α p M ε x t v).im = -ε := by
  rw [paramDenomLoopParam, Feynman.simplexComb_eq_sum_simplexPoint]
  simp only [im_sum, lineDenom, mul_im, sub_im, ofReal_im, ofReal_re, I_im, I_re, mul_zero,
    zero_sub, mul_one, add_zero, mul_neg, zero_mul]
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul, TwoLoop.sum_simplexPoint, one_mul]

theorem paramDenom_eq_loopParam {x : Fin m → ℝ} (hdet : symanzikU α (simplexPoint x) ≠ 0)
    (t : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :
    paramDenomLoopParam α p M ε x t v =
      -(((t + energyShift α p (simplexPoint x)) ⬝ᵥ symanzikMatrix α (simplexPoint x) *ᵥ
        (t + energyShift α p (simplexPoint x)) : ℝ) : ℂ) + shiftedConstLoopParam α p M ε x v := by
  rw [paramDenomLoopParam, Feynman.simplexComb_eq_sum_simplexPoint,
    sum_mul_lineDenom_eq α p M ε (TwoLoop.sum_simplexPoint x) hdet t v]
  rfl

theorem shiftedConst_im_loopParam (x : Fin m → ℝ) (v : Fin L → Fin 3 → ℝ) :
    (shiftedConstLoopParam α p M ε x v).im = -ε := by
  simp [shiftedConstLoopParam]

private theorem continuous_simplexPoint_loopParam :
    Continuous (simplexPoint : (Fin m → ℝ) → Fin (m + 1) → ℝ) :=
  continuous_pi TwoLoop.continuous_simplexPoint

theorem continuous_inv_paramDenom_loopParam (hε : ε ≠ 0) :
    Continuous fun q : (Fin m → ℝ) × (Fin L → Fin 3 → ℝ) × (Fin L → ℝ) =>
      (paramDenomLoopParam α p M ε q.1 q.2.2 q.2.1 ^ (m + 1))⁻¹ := by
  refine Continuous.inv₀ (Continuous.pow ?_ _) fun q => pow_ne_zero _ fun h => ?_
  · simp only [paramDenomLoopParam, Feynman.simplexComb_eq_sum_simplexPoint,
      lineDenom_loopMomenta_loopParam]
    have := continuous_simplexPoint_loopParam (m := m)
    fun_prop
  · have him := paramDenom_im_loopParam α p M (ε := ε) q.1 q.2.2 q.2.1
    rw [h, zero_im] at him
    exact hε (by linarith)

theorem ae_posDef_loopParam
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, α i s * y s = 0) → y = 0) :
    ∀ᵐ x ∂(volume.restrict (simplexSet m)),
      x ∈ simplexSet m ∧ (symanzikMatrix α (simplexPoint x)).PosDef := by
  rw [ae_restrict_iff' (Feynman.measurableSet_simplexSet m)]
  have hne : ∀ᵐ x : Fin m → ℝ, ∀ i, simplexPoint x i ≠ 0 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Eventually.of_forall fun x i => by
        have h : simplexPoint x i = 1 := by
          simpa [Fin.eq_zero i] using TwoLoop.sum_simplexPoint x
        rw [h]
        exact one_ne_zero
    · exact TwoLoop.ae_simplexPoint_ne_zero hm
  filter_upwards [hne] with x hx hxS
  refine ⟨hxS, posDef_symanzikMatrix α (fun i => ?_) hspan⟩
  exact lt_of_le_of_ne ((Feynman.simplexPoint_mem_stdSimplex hxS).1 i) (hx i).symm

theorem integrableOn_inv_sqrt_symanzikU_loopParam
    (hU : IntegrableOn (fun x => (symanzikU α (simplexPoint x) ^ 2)⁻¹) (simplexSet m)) :
    IntegrableOn (fun x => (Real.sqrt (symanzikU α (simplexPoint x)))⁻¹) (simplexSet m) := by
  have : IsFiniteMeasure (volume.restrict (simplexSet m)) :=
    isFiniteMeasure_restrict.mpr (Feynman.isCompact_simplexSet m).measure_lt_top.ne
  have hA : Continuous fun x => symanzikMatrix α (simplexPoint x) := by
    have := continuous_simplexPoint_loopParam (m := m)
    refine continuous_matrix fun s t => ?_
    simp only [symanzikMatrix, of_apply]
    fun_prop
  refine ((integrable_const (1 : ℝ)).add hU).mono'
    (hA.matrix_det.sqrt.measurable.inv.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact TwoLoop.inv_sqrt_le_one_add_inv_sq _

theorem quadratic_nonneg_loopParam {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef)
    (t : Fin L → ℝ) : 0 ≤ t ⬝ᵥ A *ᵥ t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · simpa only [star_trivial] using (hA.dotProduct_mulVec_pos ht).le

/-- The real positive quadratic kernel bounds a shifted complex kernel with bounded real part. -/
theorem norm_cpow_uniform_loopParam {u K ε δ r : ℝ} {w : ℂ} (hu : 0 ≤ u) (hw : |w.re| ≤ K)
    (hwi : w.im ^ 2 = ε ^ 2) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8)
    (hδε : δ * (4 * (K + 1) ^ 2) ≤ ε ^ 2) (hr : 0 ≤ r) :
    ‖((u : ℂ) + w) ^ (-(r : ℂ))‖ ≤ (Real.sqrt δ) ^ (-r) * (u + 1) ^ (-r) := by
  have hsq : (Real.sqrt δ * (u + 1)) ^ 2 ≤ ‖(u : ℂ) + w‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hδ0.le, Complex.sq_norm, normSq_apply]
    simp only [add_re, add_im, ofReal_re, ofReal_im, zero_add, ← pow_two, hwi]
    simpa only [sub_neg_eq_add] using
      (TwoLoop.sq_mul_add_one_sq_le (R := -w.re) (by rwa [abs_neg]) hu hδ0.le hδ hδε)
  have hlo : 0 < Real.sqrt δ * (u + 1) := by positivity
  have hle : Real.sqrt δ * (u + 1) ≤ ‖(u : ℂ) + w‖ :=
    (pow_le_pow_iff_left₀ hlo.le (norm_nonneg _) two_ne_zero).mp hsq
  rw [← ofReal_neg, norm_cpow_real, ← Real.mul_rpow (Real.sqrt_nonneg _) (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos hlo hle (neg_nonpos.mpr hr)

private theorem energy_norm_le_loopParam {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef)
    {w : ℂ} {K ε δ : ℝ} (hw : |w.re| ≤ K) (hwi : w.im = -ε) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 8) (hδε : δ * (4 * (K + 1) ^ 2) ≤ ε ^ 2) {n : ℕ} (hn : L < 2 * n)
    (τ : Fin L → ℝ) :
    ∫ t : Fin L → ℝ, ‖((-(((t + τ) ⬝ᵥ A *ᵥ (t + τ) : ℝ) : ℂ) + w) ^ n)⁻¹‖ ≤
      ((Real.sqrt δ) ^ (-(n : ℝ)) *
        (((π : ℂ) ^ ((L : ℂ) / 2) * (Gamma ((n : ℂ) - L / 2) / Gamma n)).re)) *
          (Real.sqrt A.det)⁻¹ := by
  have hn' : (L : ℝ) / 2 < (n : ℂ).re := by
    have hh : (L : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hn
    simp only [natCast_re]
    linarith
  let g (t : Fin L → ℝ) := (((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + 1) ^ (-(n : ℂ))
  have hg (t : Fin L → ℝ) : (g t).re = (t ⬝ᵥ A *ᵥ t + 1) ^ (-(n : ℝ)) := by
    dsimp [g]
    have hp : 0 ≤ t ⬝ᵥ A *ᵥ t + 1 := by
      have := quadratic_nonneg_loopParam hA t
      linarith
    rw [← ofReal_one, ← ofReal_add, ← ofReal_natCast, ← ofReal_neg, ← ofReal_cpow hp, ofReal_re]
  have hint := LoopWick.integrable_dotProduct_mulVec_add_cpow_loopWick hA one_mem_slitPlane hn'
  rw [integral_add_right_eq_self (fun t : Fin L → ℝ =>
    ‖((-((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + w) ^ n)⁻¹‖) τ]
  calc
    _ ≤ ∫ t, (Real.sqrt δ) ^ (-(n : ℝ)) * (g t).re := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        ((Complex.reCLM.integrable_comp hint).const_mul _) (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [hg, ← cpow_natCast, ← cpow_neg, show (-(n : ℂ)) = -((n : ℝ) : ℂ) by simp]
      let u := t ⬝ᵥ A *ᵥ t
      have hnorm : ‖(-(u : ℂ) + w) ^ (-((n : ℝ) : ℂ))‖ =
          ‖((u : ℂ) + -w) ^ (-((n : ℝ) : ℂ))‖ := by
        rw [show -((n : ℝ) : ℂ) = ((-(n : ℝ) : ℝ) : ℂ) by exact ofReal_neg _ |>.symm,
          norm_cpow_real, norm_cpow_real, ← norm_neg (-(u : ℂ) + w)]
        simp [add_comm]
      change ‖(-(u : ℂ) + w) ^ (-((n : ℝ) : ℂ))‖ ≤ _
      rw [hnorm]
      exact norm_cpow_uniform_loopParam (quadratic_nonneg_loopParam hA t)
        (by simpa) (by simp [hwi]) hδ0 hδ hδε (Nat.cast_nonneg n)
    _ = _ := by
      rw [integral_const_mul]
      change _ * (∫ t, Complex.reCLM (g t)) = _
      rw [Complex.reCLM.integral_comp_comm (φ := g) hint]
      change _ * (∫ t, g t).re = _
      dsimp only [g]
      rw [LoopWick.integral_dotProduct_mulVec_add_cpow_loopWick hA one_mem_slitPlane hn',
        one_cpow, mul_one, ← ofReal_inv, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      ring

theorem integrable_paramDenom_loopParam (hN : 2 * L < m + 1) (hε : 0 < ε)
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, α i s * y s = 0) → y = 0)
    (hU : IntegrableOn (fun x => (symanzikU α (simplexPoint x) ^ 2)⁻¹) (simplexSet m))
    (v : Fin L → Fin 3 → ℝ) :
    Integrable (fun q : (Fin m → ℝ) × (Fin L → ℝ) =>
      (paramDenomLoopParam α p M ε q.1 q.2 v ^ (m + 1))⁻¹)
      ((volume.restrict (simplexSet m)).prod volume) := by
  have hmeas : AEStronglyMeasurable
      (fun q : (Fin m → ℝ) × (Fin L → ℝ) =>
        (paramDenomLoopParam α p M ε q.1 q.2 v ^ (m + 1))⁻¹)
      ((volume.restrict (simplexSet m)).prod volume) :=
    ((continuous_inv_paramDenom_loopParam α p M hε.ne').comp
      (continuous_fst.prodMk
        ((continuous_const (y := v)).prodMk continuous_snd))).aestronglyMeasurable
    (μ := (volume.restrict (simplexSet m)).prod (volume : Measure (Fin L → ℝ)))
  set K := ∑ i, (p i 0 ^ 2 + M i ^ 2 + ∑ c : Fin 3, (∑ s, α i s * v s c + p i c.succ) ^ 2)
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => by positivity
  obtain ⟨δ, hδ0, hδ, hδε⟩ := TwoLoop.exists_delta hK hε
  have hn : L < 2 * (m + 1) := by omega
  refine (integrable_prod_iff hmeas).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_posDef_loopParam α hspan] with x ⟨_, hPD⟩
    simp only [paramDenom_eq_loopParam α p M hPD.det_pos.ne']
    exact (LoopWick.integrable_inv_neg_quadratic_add_pow_loopWick hPD
      (by rw [shiftedConst_im_loopParam]; linarith) hn).comp_add_right _
  · refine ((integrableOn_inv_sqrt_symanzikU_loopParam α hU).const_mul
      ((Real.sqrt δ) ^ (-(m + 1 : ℝ)) *
        (((π : ℂ) ^ ((L : ℂ) / 2) *
          (Gamma ((m + 1 : ℕ) - (L : ℂ) / 2) / Gamma (m + 1 : ℕ))).re))).mono'
      hmeas.norm.integral_prod_right' ?_
    filter_upwards [ae_posDef_loopParam α hspan] with x ⟨hxS, hPD⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [paramDenom_eq_loopParam α p M hPD.det_pos.ne']
    have hz := Feynman.simplexPoint_mem_stdSimplex hxS
    have hre : |(shiftedConstLoopParam α p M ε x v).re| ≤ K := by
      simpa [shiftedConstLoopParam] using abs_re_shifted_le_loopParam α p M hz.1 hz.2
        hPD.det_pos.ne' v
    simpa [symanzikU, Nat.cast_add, Nat.cast_one] using
      energy_norm_le_loopParam hPD hre (shiftedConst_im_loopParam α p M x v) hδ0 hδ hδε hn
        (energyShift α p (simplexPoint x))

theorem integral_prod_lineDenom_eq_loopParam (hN : 2 * L < m + 1) (hε : 0 < ε)
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, α i s * y s = 0) → y = 0)
    (hU : IntegrableOn (fun x => (symanzikU α (simplexPoint x) ^ 2)⁻¹) (simplexSet m))
    (v : Fin L → Fin 3 → ℝ) :
    Integrable (fun t : Fin L → ℝ => ∏ i, (lineDenom α p M ε i (loopMomenta t v))⁻¹) ∧
      ∫ t : Fin L → ℝ, ∏ i, (lineDenom α p M ε i (loopMomenta t v))⁻¹ =
        (m.factorial : ℂ) * ∫ x in simplexSet m, energyValueLoopParam α p M ε x v := by
  have hint := integrable_paramDenom_loopParam α p M hN hε hspan hU v
  have hfey (t : Fin L → ℝ) : ∏ i, (lineDenom α p M ε i (loopMomenta t v))⁻¹ =
      (m.factorial : ℂ) * ∫ x in simplexSet m, (paramDenomLoopParam α p M ε x t v ^ (m + 1))⁻¹ := by
    refine Feynman.prod_inv_eq_factorial_mul_integral_simplex fun i => ?_
    simp only [lineDenom, sub_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero,
      add_zero, zero_sub]
    exact neg_lt_zero.mpr hε
  simp only [hfey]
  refine ⟨hint.integral_prod_right.const_mul _, ?_⟩
  rw [integral_const_mul]
  congr 1
  exact (integral_integral_swap hint).symm

end QED.Integration.LoopParam
