/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopParamEnergy
public import QED.Integration.LoopWickRot

/-!
# Scalar Feynman parametrization at any loop order

The energy and spatial integrals are exchanged with the simplex integral separately.
The power of the Symanzik determinant in the resulting integral is independent of loop order.
-/

public section

open Complex MeasureTheory Set Matrix Filter
open scoped Real

namespace QED.Integration.LoopParam

open Feynman (simplexSet simplexPoint)
open Spatial (quadForm)

variable {L m : ℕ}

private noncomputable def spatialExponentLoopParam (L m : ℕ) : ℝ := (m + 1 : ℝ) - L / 2

private theorem spatialExponent_gt_loopParam (hN : 2 * L < m + 1) :
    3 * (L : ℝ) / 2 < spatialExponentLoopParam L m := by
  have hh : (2 : ℝ) * L < m + 1 := by exact_mod_cast hN
  dsimp only [spatialExponentLoopParam]
  linarith

private noncomputable def energyConstantLoopParam (L m : ℕ) : ℂ :=
  I ^ L * (π : ℂ) ^ ((L : ℂ) / 2) * (Gamma ((m + 1 : ℕ) - L / 2) / Gamma (m + 1 : ℕ))

variable (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
  (M : Fin (m + 1) → ℝ) {ε : ℝ}

private theorem energyValue_eq_loopParam (hN : 2 * L < m + 1) (hε : 0 < ε)
    {x : Fin m → ℝ} (hPD : (symanzikMatrix α (simplexPoint x)).PosDef)
    (v : Fin L → Fin 3 → ℝ) :
    energyValueLoopParam α p M ε x v =
      (energyConstantLoopParam L m * ((Real.sqrt (symanzikU α (simplexPoint x)) : ℝ) : ℂ)⁻¹) *
        shiftedConstLoopParam α p M ε x v ^ (-(spatialExponentLoopParam L m : ℂ)) := by
  rw [energyValueLoopParam]
  simp_rw [paramDenom_eq_loopParam α p M hPD.det_pos.ne']
  rw [integral_add_right_eq_self (fun t : Fin L → ℝ =>
    ((-((t ⬝ᵥ symanzikMatrix α (simplexPoint x) *ᵥ t : ℝ) : ℂ) +
      shiftedConstLoopParam α p M ε x v) ^ (m + 1))⁻¹)]
  rw [LoopWick.integral_energy_kernel_loopWick hPD
    (by rw [shiftedConst_im_loopParam]; linarith) (by omega : L < 2 * (m + 1))]
  simp only [energyConstantLoopParam, spatialExponentLoopParam, symanzikU, ofReal_sub, ofReal_div,
    ofReal_ofNat, ofReal_add, ofReal_natCast, ofReal_one, Nat.cast_add, Nat.cast_one, neg_sub]

private theorem quadForm_nonneg_loopParam {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef)
    (v : Fin L → Fin 3 → ℝ) : 0 ≤ quadForm A v := by
  rw [LoopWick.quadForm_eq_columns_loopWick]
  exact Finset.sum_nonneg fun c _ => quadratic_nonneg_loopParam hA _

private theorem spatial_norm_le_loopParam {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef)
    {w : ℂ} {K ε δ r : ℝ} (hw : |w.re| ≤ K) (hwi : w.im = -ε) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 8) (hδε : δ * (4 * (K + 1) ^ 2) ≤ ε ^ 2) (hr : 3 * (L : ℝ) / 2 < r)
    (σ : Fin L → Fin 3 → ℝ) :
    ∫ v : Fin L → Fin 3 → ℝ, ‖((quadForm A (v + σ) : ℂ) + w) ^ (-(r : ℂ))‖ ≤
      ((Real.sqrt δ) ^ (-r) *
        (((π : ℂ) ^ (3 * (L : ℂ) / 2) * (Gamma ((r : ℂ) - 3 * L / 2) / Gamma r)).re)) *
          (Real.sqrt A.det ^ 3)⁻¹ := by
  let g (v : Fin L → Fin 3 → ℝ) := ((quadForm A v : ℂ) + 1) ^ (-(r : ℂ))
  have hg (v : Fin L → Fin 3 → ℝ) : (g v).re = (quadForm A v + 1) ^ (-r) := by
    have hp : 0 ≤ quadForm A v + 1 := by
      have := quadForm_nonneg_loopParam hA v
      linarith
    dsimp [g]
    rw [← ofReal_one, ← ofReal_add, ← ofReal_neg, ← ofReal_cpow hp, ofReal_re]
  have hr' : 3 * (L : ℝ) / 2 < (r : ℂ).re := by simpa
  have hint := LoopWick.integrable_quadForm_add_cpow_loopWick hA one_mem_slitPlane hr'
  rw [integral_add_right_eq_self (fun v : Fin L → Fin 3 → ℝ =>
    ‖((quadForm A v : ℂ) + w) ^ (-(r : ℂ))‖) σ]
  calc
    _ ≤ ∫ v, (Real.sqrt δ) ^ (-r) * (g v).re := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        ((Complex.reCLM.integrable_comp hint).const_mul _) (Eventually.of_forall fun v => ?_)
      dsimp only
      rw [hg]
      exact norm_cpow_uniform_loopParam (quadForm_nonneg_loopParam hA v)
        hw (by simp [hwi]) hδ0 hδ hδε ((by positivity : 0 ≤ 3 * (L : ℝ) / 2).trans hr.le)
    _ = _ := by
      rw [integral_const_mul]
      change _ * (∫ v, Complex.reCLM (g v)) = _
      rw [Complex.reCLM.integral_comp_comm (φ := g) hint]
      change _ * (∫ v, g v).re = _
      dsimp only [g]
      rw [LoopWick.integral_quadForm_add_cpow hA one_mem_slitPlane hr',
        one_cpow, mul_one, ← ofReal_inv, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      ring

/-- The scalar energy value is jointly integrable over simplex and spatial momenta. -/
theorem integrable_energyValue_loopParam (hN : 2 * L < m + 1) (hε : 0 < ε)
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, α i s * y s = 0) → y = 0)
    (hU : IntegrableOn (fun x => (symanzikU α (simplexPoint x) ^ 2)⁻¹) (simplexSet m)) :
    Integrable (fun q : (Fin m → ℝ) × (Fin L → Fin 3 → ℝ) => energyValueLoopParam α p M ε q.1 q.2)
      ((volume.restrict (simplexSet m)).prod volume) := by
  have hmeas : AEStronglyMeasurable
      (fun q : (Fin m → ℝ) × (Fin L → Fin 3 → ℝ) => energyValueLoopParam α p M ε q.1 q.2)
      ((volume.restrict (simplexSet m)).prod volume) := by
    have h := (continuous_inv_paramDenom_loopParam α p M hε.ne').comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
    exact h.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  let r := spatialExponentLoopParam L m
  have hr := spatialExponent_gt_loopParam hN
  have hr' : 3 * (L : ℝ) / 2 < (r : ℂ).re := by simpa using hr
  let K := ∑ i, (M i ^ 2 + ∑ μ, p i μ ^ 2)
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => by positivity
  obtain ⟨δ, hδ0, hδ, hδε⟩ := TwoLoop.exists_delta hK hε
  let C := (Real.sqrt δ) ^ (-r) *
    (((π : ℂ) ^ (3 * (L : ℂ) / 2) * (Gamma ((r : ℂ) - 3 * L / 2) / Gamma r)).re)
  refine (integrable_prod_iff hmeas).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_posDef_loopParam α hspan] with x ⟨_, hPD⟩
    simp only [energyValue_eq_loopParam α p M hN hε hPD, shiftedConstLoopParam]
    let w : ℂ := (symanzikV α p M (simplexPoint x) : ℂ) - (ε : ℂ) * I
    have hw : w.im < 0 := by simp [w, hε]
    exact ((LoopWick.integrable_quadForm_add_cpow_loopWick hPD
      (mem_slitPlane_iff.mpr (Or.inr hw.ne)) hr').comp_add_right _).const_mul _
  · refine (hU.const_mul (‖energyConstantLoopParam L m‖ * C)).mono'
      hmeas.norm.integral_prod_right' ?_
    filter_upwards [ae_posDef_loopParam α hspan] with x ⟨hxS, hPD⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [energyValue_eq_loopParam α p M hN hε hPD, norm_mul, norm_inv, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), integral_const_mul]
    let U := symanzikU α (simplexPoint x)
    have hUpos : 0 < U := hPD.det_pos
    let w : ℂ := (symanzikV α p M (simplexPoint x) : ℂ) - (ε : ℂ) * I
    have hw : w.im = -ε := by simp [w]
    have hz := Feynman.simplexPoint_mem_stdSimplex hxS
    have hwre : |w.re| ≤ K := by
      simpa [w, K] using abs_symanzikV_le α p M hz.1 hz.2 hUpos.ne'
    have hbound := spatial_norm_le_loopParam hPD hwre hw hδ0 hδ hδε hr
      (spatialShift α p (simplexPoint x))
    calc
      _ ≤ ‖energyConstantLoopParam L m‖ * (Real.sqrt U)⁻¹ * (C * (Real.sqrt U ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by
        have hsq : Real.sqrt U ^ 4 = U ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hUpos.le]
        change _ = _ * (U ^ 2)⁻¹
        rw [← hsq]
        field_simp [Real.sqrt_ne_zero'.mpr hUpos]

theorem minkQuad_loopMomenta_loopParam (A : Matrix (Fin L) (Fin L) ℝ)
    (t : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :
    LoopWick.minkQuad A (loopMomenta t v) = -(t ⬝ᵥ A *ᵥ t) + quadForm A v := by
  simp only [LoopWick.minkQuad, loopMomenta, Spatial.quadForm_eq_sum, Fin.cons_zero, Fin.cons_succ,
    mul_add, Finset.sum_add_distrib, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

/-- The combined denominator after translating the loop variables by the Symanzik shifts. -/
theorem paramDenom_eq_minkQuad_loopParam {x : Fin m → ℝ} (hdet : symanzikU α (simplexPoint x) ≠ 0)
    (t : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :
    paramDenomLoopParam α p M ε x t v =
      (LoopWick.minkQuad (symanzikMatrix α (simplexPoint x))
        (loopMomenta (t + energyShift α p (simplexPoint x))
          (v + spatialShift α p (simplexPoint x))) : ℂ) +
        ((symanzikV α p M (simplexPoint x) : ℂ) - (ε : ℂ) * I) := by
  rw [paramDenom_eq_loopParam α p M hdet, minkQuad_loopMomenta_loopParam]
  simp only [shiftedConstLoopParam, ofReal_add, ofReal_neg, add_assoc]

/-- P2.4 the scalar parametric representation. -/
theorem jointEnergyFirstIntegral_prod_inv_lineDenom (α : Fin (m + 1) → Fin L → ℝ)
    (p : Fin (m + 1) → Fin 4 → ℝ) (M : Fin (m + 1) → ℝ) {ε : ℝ}
    (hN : 2 * L < m + 1) (hε : 0 < ε)
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, α i s * y s = 0) → y = 0)
    (hU : IntegrableOn (fun x => (symanzikU α (simplexPoint x) ^ 2)⁻¹) (simplexSet m)) :
    (∀ v : Fin L → Fin 3 → ℝ, Integrable fun t : Fin L → ℝ =>
        ∏ i, (lineDenom α p M ε i (loopMomenta t v))⁻¹) ∧
      Integrable (fun v : Fin L → Fin 3 → ℝ => ∫ t : Fin L → ℝ,
        ∏ i, (lineDenom α p M ε i (loopMomenta t v))⁻¹) ∧
      QED.TwoLoop.jointEnergyFirstIntegral L (fun ℓ => ∏ i, (lineDenom α p M ε i ℓ)⁻¹) =
        (I * (π : ℂ) ^ 2) ^ L * ((m - 2 * L).factorial : ℂ) *
          ∫ x in simplexSet m, ((symanzikU α (simplexPoint x) ^ 2 : ℝ) : ℂ)⁻¹ *
            (((symanzikV α p M (simplexPoint x) : ℝ) : ℂ) - (ε : ℂ) * I) ^
              ((2 * L : ℂ) - (m + 1 : ℕ)) := by
  have hA := integral_prod_lineDenom_eq_loopParam α p M hN hε hspan hU
  have hB := integrable_energyValue_loopParam α p M hN hε hspan hU
  have he (v : Fin L → Fin 3 → ℝ) := (hA v).2
  refine ⟨fun v => (hA v).1, ?_, ?_⟩
  · simp only [he]
    exact hB.integral_prod_right.const_mul _
  · rw [QED.TwoLoop.jointEnergyFirstIntegral]
    change (∫ v, ∫ t, ∏ i, (lineDenom α p M ε i (loopMomenta t v))⁻¹) = _
    simp_rw [he]
    rw [integral_const_mul, ← integral_integral_swap
      (f := fun x v => energyValueLoopParam α p M ε x v) hB]
    have hspat : ∀ᵐ x ∂(volume.restrict (simplexSet m)),
        (∫ v, energyValueLoopParam α p M ε x v) =
          (I * (π : ℂ) ^ 2) ^ L *
            (Gamma ((m + 1 : ℕ) - 2 * (L : ℂ)) / Gamma (m + 1 : ℕ)) *
              (((symanzikU α (simplexPoint x) ^ 2 : ℝ) : ℂ)⁻¹ *
                ((symanzikV α p M (simplexPoint x) : ℂ) - (ε : ℂ) * I) ^
                  (2 * (L : ℂ) - (m + 1 : ℕ))) := by
      filter_upwards [ae_posDef_loopParam α hspan] with x ⟨_, hPD⟩
      let A := symanzikMatrix α (simplexPoint x)
      let w : ℂ := (symanzikV α p M (simplexPoint x) : ℂ) - (ε : ℂ) * I
      have hw : w.im < 0 := by simp [w, hε]
      let f (t : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :=
        (((LoopWick.minkQuad A (loopMomenta t v) : ℂ) + w) ^ (m + 1))⁻¹
      simp only [energyValueLoopParam, paramDenom_eq_minkQuad_loopParam α p M hPD.det_pos.ne']
      change (∫ v, ∫ t, f (t + _) (v + _)) = _
      have hshift (v : Fin L → Fin 3 → ℝ) :
          (∫ t, f (t + energyShift α p (simplexPoint x)) v) = ∫ t, f t v :=
        integral_add_right_eq_self (fun t => f t v) _
      simp only [hshift]
      rw [integral_add_right_eq_self (fun v => ∫ t, f t v)]
      change QED.TwoLoop.jointEnergyFirstIntegral L
        (fun ℓ => (((LoopWick.minkQuad A ℓ : ℂ) + w) ^ (m + 1))⁻¹) = _
      rw [LoopWick.jointEnergyFirstIntegral_inv_minkQuad_pow hPD hw
        (by omega : 4 * L < 2 * (m + 1))]
      dsimp only [w, symanzikU]
      ring
    rw [integral_congr_ae hspat, integral_const_mul]
    have hsub : ((m + 1 : ℕ) : ℂ) - 2 * (L : ℂ) = ((m - 2 * L : ℕ) : ℂ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hsub, Nat.cast_add, Nat.cast_one, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial]
    have hfac : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    field_simp

end QED.Integration.LoopParam
