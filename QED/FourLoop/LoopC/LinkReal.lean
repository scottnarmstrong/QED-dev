/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenInner

/-!
# Group IV(c): the value as a complex integral at real momenta

The definition of `massValue` contains the real part of the contraction of the open line with the
closed loop. The contraction at reflected energies is the complex conjugate, so the integral over
the momenta is real.

* `integrableOn_complexAt`: absolute convergence for each mass `M > 0` of the loop;
* `massValue_eq_complex`: the value without the real part, with the parameter `s` outside.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set ComplexConjugate
open QED.TotalProof.Lbl
open QED.FourLoop.LoopB (turnE sqE_turnE integral_turnE integral_turnE_prod tensorSign
  tensorSign_mul_self conj_electronLine masslessPhotons turnE_sub)
open QED.FourLoop.OpenPhoton

namespace QED.FourLoop.LoopC

/-- The complex integrand at the parameter `s` and the photon momenta `k`. -/
noncomputable def complexAt (M s : ℝ) (k : E4 × E4) : ℂ :=
  (masslessPhotons k : ℂ) * contraction M s k.1 k.2

/-! ### Convergence -/

/-- The size of the loop at momenta scaled up. -/
theorem tensorSize_up {M : ℝ} (h0 : 0 < M) (h1 : M ≤ 1) (k : E4 × E4) :
    tensorSize 1 (3 / 4) (M⁻¹ • k.1, M⁻¹ • k.2) ≤ M⁻¹ * tensorSize 1 (3 / 4) k := by
  have hi : 1 ≤ M⁻¹ := (one_le_inv₀ h0).2 h1
  have hs (v : E4) : ‖M⁻¹ • v‖ = M⁻¹ * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hle (v : E4) : ‖v‖ ≤ ‖M⁻¹ • v‖ := by
    rw [hs]; exact le_mul_of_one_le_left (norm_nonneg _) hi
  have a1 : min 1 (min ‖M⁻¹ • k.1‖ (min ‖M⁻¹ • k.2 - M⁻¹ • k.1‖ ‖M⁻¹ • k.2‖)) ≤
      M⁻¹ * min 1 (min ‖k.1‖ (min ‖k.2 - k.1‖ ‖k.2‖)) := by
    rw [← smul_sub, hs, hs, hs]
    have hp : 0 ≤ M⁻¹ := by positivity
    rw [mul_min_of_nonneg _ _ hp, mul_min_of_nonneg _ _ hp, mul_min_of_nonneg _ _ hp]
    exact min_le_min_right _ (by linarith)
  have a2 : (1 + ‖M⁻¹ • k.1‖ + ‖M⁻¹ • k.2‖) ^ (-(3 / 4) : ℝ) ≤
      (1 + ‖k.1‖ + ‖k.2‖) ^ (-(3 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hle k.1, hle k.2]) (by norm_num)
  simp only [tensorSize, Real.rpow_one]
  calc _ ≤ M⁻¹ * min 1 (min ‖k.1‖ (min ‖k.2 - k.1‖ ‖k.2‖)) *
        (1 + ‖k.1‖ + ‖k.2‖) ^ (-(3 / 4) : ℝ) := mul_le_mul a1 a2 (by positivity) (by positivity)
    _ = _ := by ring

/-- The bound of the loop for each mass. -/
theorem exists_loopAt_le {M : ℝ} (hM : 0 < M) : ∃ C : ℝ, ∀ k a u ρ,
    ‖loopAt M k a u ρ‖ ≤ C * tensorSize 1 (3 / 4) k := by
  rcases le_total 1 M with h | h
  · obtain ⟨C, -, hC⟩ := loopFacts.exists_loopAt_le (by norm_num) (by norm_num)
    exact ⟨_, hC M h⟩
  · obtain ⟨C, hC⟩ := loopFacts.bound
    refine ⟨M⁻¹ * (max C 0 * M⁻¹), fun k a u ρ => ?_⟩
    rw [loopAt, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hC _ _ a u ρ).trans ?_) (by positivity)
    exact mul_le_mul (le_max_left _ _) (tensorSize_up hM h k) (tensorSize_nonneg _ _ _)
      (le_max_right _ _)

/-- **Absolute convergence** of the complex integral. -/
theorem integrableOn_complexAt {M : ℝ} (hM : 0 < M) :
    IntegrableOn (fun x : ℝ × E4 × E4 => complexAt M x.1 x.2) region := by
  obtain ⟨C, hC⟩ := exists_loopAt_le hM
  have hM0 : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM.ne'
  have e (x : ℝ × E4 × E4) : complexAt M x.1 x.2 =
      M * ((masslessPhotons x.2 : ℂ) * lineSum (loopAt M) x) := by
    have : contraction M x.1 x.2.1 x.2.2 = M * lineSum (loopAt M) x := by
      simp only [contraction, lineSum, loopAt, Finset.mul_sum, Complex.real_smul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun ρ _ => ?_
      push_cast
      field_simp
    rw [complexAt, this]; ring
  rw [funext e]
  refine Integrable.const_mul ?_ _
  refine ((lineFacts.integrableOn_dominant (α := 1) (β := 3 / 4) (by norm_num) (by norm_num)
    (by norm_num)).const_mul C).mono' ?_ (.of_forall fun x => ?_)
  · exact ((measurable_ofReal.comp (LoopB.measurable_masslessPhotons.comp
      measurable_snd)).aestronglyMeasurable).mul (aesm_lineSum (measurable_loopAt M))
  · have h1 := norm_lineSum_le (x := x) (hC x.2)
    rw [norm_mul, norm_real, Real.norm_of_nonneg (masslessPhotons_nonneg _), dominant]
    exact (mul_le_mul_of_nonneg_left h1 (masslessPhotons_nonneg _)).trans (le_of_eq (by ring))

/-! ### Reflection of the energies -/

theorem conj_chordLine (s : ℝ) {c : Fin 4 × Fin 4} (hc : c.1 ≤ c.2) (k₁ k₃ : E4)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) : conj (chordLine s c k₁ k₃ a u ρ) =
      tensorSign a u ρ * chordLine s c (turnE k₁) (turnE k₃) a u ρ := by
  have h1 : conj (∫ l : E4, (Real.exp (-(s * sqE l)) : ℂ) *
      ∑ ν, lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ) = tensorSign a u ρ *
        ∫ l : E4, (Real.exp (-(s * sqE l)) : ℂ) *
          ∑ ν, lineWord (dressed (segment (turnE k₁) (turnE k₃)) l ν c.1 c.2) a u ρ := by
    rw [← integral_conj, ← integral_const_mul, ← integral_turnE (fun l => tensorSign a u ρ *
      ((Real.exp (-(s * sqE l)) : ℂ) *
        ∑ ν, lineWord (dressed (segment (turnE k₁) (turnE k₃)) l ν c.1 c.2) a u ρ))]
    refine integral_congr_ae (.of_forall fun l => ?_)
    simp only [map_mul, map_sum, conj_ofReal, conj_dressedWord _ _ _ _ hc, sqE_turnE,
      ← Finset.mul_sum]
    ring
  rw [chordLine, chordLine, map_mul, h1]
  simp only [map_inv₀, map_mul, map_pow, conj_ofReal, map_ofNat]
  ring

theorem conj_radLine (s : ℝ) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    conj (radLine s k₁ k₃ a u ρ) =
      tensorSign a u ρ * radLine s (turnE k₁) (turnE k₃) a u ρ := by
  have h1 : ∑ c ∈ chords, conj (chordLine s c k₁ k₃ a u ρ) =
      tensorSign a u ρ * ∑ c ∈ chords, chordLine s c (turnE k₁) (turnE k₃) a u ρ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c hc =>
      conj_chordLine s (Finset.mem_filter.1 hc).2.1 k₁ k₃ a u ρ
  have h2 := conj_electronLine 1 k₁ k₃ a u ρ
  rw [← tensorSign] at h2
  simp only [radLine, map_sub, map_add, map_sum, map_mul, conj_ofReal, h1, h2, conj_massLine]
  ring

theorem conj_contraction (M s : ℝ) (k₁ k₃ : E4) :
    conj (contraction M s k₁ k₃) = contraction M s (turnE k₁) (turnE k₃) := by
  simp only [contraction, map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun ρ _ => ?_
  rw [conj_radLine, conj_loopTensor, turnE_smul, turnE_smul]
  linear_combination (radLine s (turnE k₁) (turnE k₃) a u ρ *
    loopTensor (M⁻¹ • turnE k₁) (M⁻¹ • turnE k₃) a u ρ) * tensorSign_mul_self a u ρ

/-- The integral over the momenta is real. -/
theorem conj_integral_complexAt (M s : ℝ) :
    conj (∫ k, complexAt M s k) = ∫ k, complexAt M s k := by
  rw [← integral_conj, ← integral_turnE_prod (complexAt M s)]
  refine integral_congr_ae (.of_forall fun k => ?_)
  simp only [complexAt, map_mul, conj_ofReal, conj_contraction, masslessPhotons, ← turnE_sub,
    sqE_turnE]

/-! ### The value -/

theorem integrable_complexAt_prod {M : ℝ} (hM : 0 < M) :
    Integrable (fun x : ℝ × E4 × E4 => complexAt M x.1 x.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  rw [← volume_region]
  exact integrableOn_complexAt hM

/-- **The value for a loop of mass `M`** as a complex integral, with the parameter outside. -/
theorem massValue_eq_complex {M : ℝ} (hM : 0 < M) : (massValue M : ℂ) =
    -(1 / (3072 * Real.pi ^ 4 * M)) * ∫ s in Ioi (0 : ℝ), ∫ k, complexAt M s k := by
  have hi := integrable_complexAt_prod hM
  have h1 : ∫ x in region, (sqE x.2.1 * sqE (x.2.2 - x.2.1) * sqE x.2.2)⁻¹ *
      (contraction M x.1 x.2.1 x.2.2).re = (∫ x in region, complexAt M x.1 x.2).re := by
    refine Eq.trans ?_ (integral_re (𝕜 := ℂ) (integrableOn_complexAt hM))
    refine integral_congr_ae (.of_forall fun x => ?_)
    exact (re_ofReal_mul (masslessPhotons x.2) (contraction M x.1 x.2.1 x.2.2)).symm
  have h2 : ∫ x in region, complexAt M x.1 x.2 =
      ∫ s in Ioi (0 : ℝ), ∫ k, complexAt M s k := by
    rw [volume_region, integral_prod _ hi]
  have h3 : conj (∫ s in Ioi (0 : ℝ), ∫ k, complexAt M s k) =
      ∫ s in Ioi (0 : ℝ), ∫ k, complexAt M s k := by
    rw [← integral_conj]
    exact integral_congr_ae (.of_forall fun s => conj_integral_complexAt M s)
  rw [massValue, h1, h2]
  push_cast
  rw [conj_eq_iff_re.1 h3]

end QED.FourLoop.LoopC

end
