/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopFactsB
public import QED.FourLoop.SetFour.LoopLabelReal
public import QED.FourLoop.SetFour.LoopRealB
public import QED.FourLoop.SetFour.LoopTransverse

/-!
# Group IV(b): the renormalized tensor

* `transverse_renTensor`: the Ward identities of the three outer photons;
* `renTensor_turn`: the tensor at the momenta with the opposite energies;
* `outerValue_renTensor`: the outer integral is the integral of the complex integrand.
-/

@[expose] public section

open MeasureTheory Set QED.TotalProof.Lbl ComplexConjugate
open QED.FourLoop.InnerLight (sign sign_mul_self conj_sign)

namespace QED.FourLoop.LoopB.Link

/-! ### The Ward identities -/

private theorem transverse_radTensor {s : ℝ} (hs : 0 < s) (k₁ k₃ : E4) :
    IsTransverse k₁ k₃ (radTensor s k₁ k₃) := by
  have h1 := transverse_innerTensor (damped_exp hs) k₁ k₃
  have h2 := transverse_massTensor k₁ k₃
  rw [← chordTensor_eq] at h1
  constructor <;> intro a u ρ <;> simp only [radTensor, mul_sub, Finset.sum_sub_distrib,
    mul_left_comm _ (QED.FourLoop.QuenchedLoop.massOne s : ℂ), ← Finset.mul_sum]
  · rw [h1.first, h2.first, mul_zero, sub_zero]
  · rw [h1.middle, h2.middle, mul_zero, sub_zero]
  · rw [h1.last, h2.last, mul_zero, sub_zero]

private theorem sum_renTensor {k₁ k₃ : E4} (v : E4) (a : Fin 4 → Fin 3 → Fin 4) (u ρ : Fin 4)
    (h : ∀ s : ℝ, 0 < s → ∑ μ, (v μ : ℂ) * radTensor s k₁ k₃ (a μ) u ρ = 0) :
    ∑ μ, (v μ : ℂ) * renTensor k₁ k₃ (a μ) u ρ = 0 := by
  obtain ⟨C, δ, -, H⟩ := tensorFacts.rad
  simp only [renTensor, ← integral_const_mul]
  rw [← integral_finsetSum _ fun μ _ => ((H k₁ k₃ (a μ) u ρ).1.const_mul _)]
  exact (setIntegral_congr_fun measurableSet_Ioi fun s hs => h s hs).trans (by simp)

/-- **The Ward identities** of the renormalized tensor. -/
theorem transverse_renTensor (k₁ k₃ : E4) : IsTransverse k₁ k₃ (renTensor k₁ k₃) where
  first a u ρ := sum_renTensor k₁ _ u ρ fun _ hs => (transverse_radTensor hs k₁ k₃).first a u ρ
  middle a u ρ :=
    sum_renTensor (k₃ - k₁) _ u ρ fun _ hs => (transverse_radTensor hs k₁ k₃).middle a u ρ
  last a u ρ := sum_renTensor k₃ _ u ρ fun _ hs => (transverse_radTensor hs k₁ k₃).last a u ρ

/-! ### The reflection of the energies -/

private theorem conj_chordTensor (s : ℝ) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    conj (chordTensor s k₁ k₃ a u ρ) =
      tensorSign a u ρ * chordTensor s (turnE k₁) (turnE k₃) a u ρ := by
  have h : conj (∫ x : E4 × E4, (Real.exp (-s * sqE x.2) : ℂ) * chordRing k₁ k₃ x.1 x.2 a u ρ) =
      tensorSign a u ρ * ∫ x : E4 × E4, (Real.exp (-s * sqE x.2) : ℂ) *
        chordRing (turnE k₁) (turnE k₃) x.1 x.2 a u ρ := by
    rw [← integral_conj, ← integral_const_mul, ← integral_turnE_prod (fun x : E4 × E4 =>
      tensorSign a u ρ * ((Real.exp (-s * sqE x.2) : ℂ) *
        chordRing (turnE k₁) (turnE k₃) x.1 x.2 a u ρ))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [map_mul, Complex.conj_ofReal, conj_chordRing, sqE_turnE]
    ring
  simp only [chordTensor, map_mul, map_inv₀, Complex.conj_ofReal, h]
  ring

private theorem conj_massTensor_turn (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    conj (massTensor k₁ k₃ a u ρ) = tensorSign a u ρ * massTensor (turnE k₁) (turnE k₃) a u ρ := by
  have h : conj (∫ L, massRing k₁ k₃ L a u ρ) =
      tensorSign a u ρ * ∫ L, massRing (turnE k₁) (turnE k₃) L a u ρ := by
    rw [← integral_conj, ← integral_const_mul, ← integral_turnE (fun L =>
      tensorSign a u ρ * massRing (turnE k₁) (turnE k₃) L a u ρ)]
    exact integral_congr_ae (.of_forall fun x => conj_massRing ..)
  simp only [massTensor, map_mul, map_inv₀, Complex.conj_ofReal, h]
  ring

/-- **The renormalized tensor at the reflected momenta.** -/
theorem renTensor_turn (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    conj (renTensor k₁ k₃ a u ρ) = tensorSign a u ρ * renTensor (turnE k₁) (turnE k₃) a u ρ := by
  simp only [renTensor]
  rw [← integral_conj, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [radTensor, map_sub, map_mul, Complex.conj_ofReal, conj_chordTensor,
    conj_massTensor_turn]
  ring

private theorem conj_lineSum {y : ℝ} (hy : y ≠ 0) (k : E4 × E4) :
    conj (lineSum y (renTensor k.1 k.2) k) =
      lineSum y (renTensor (turnE k.1) (turnE k.2)) (turnE k.1, turnE k.2) := by
  have hc : (y : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hy)
  have hl (a : Fin 3 → Fin 4) (u ρ : Fin 4) : conj (lineForm y k.1 k.2 a u ρ) =
      tensorSign a u ρ * lineForm y (turnE k.1) (turnE k.2) a u ρ := by
    have h := conj_electronLine y k.1 k.2 a u ρ
    rw [electronLine_eq, electronLine_eq, map_mul, map_pow, Complex.conj_ofReal] at h
    refine mul_left_cancel₀ hc (h.trans ?_)
    rw [tensorSign]
    ring
  simp only [lineSum, map_sum, map_mul, hl, renTensor_turn]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun ρ _ => ?_
  linear_combination (lineForm y (turnE k.1) (turnE k.2) a u ρ *
    renTensor (turnE k.1) (turnE k.2) a u ρ) * tensorSign_mul_self a u ρ

/-- The complex integrand of the outer integral is integrable. -/
theorem integrable_lineSum_renTensor {y : ℝ} (hy : 0 < y) :
    Integrable fun k : E4 × E4 => (masslessPhotons k : ℂ) * lineSum y (renTensor k.1 k.2) k := by
  obtain ⟨C, δ, hC, hδ, hR, -⟩ := tensorFacts.common
  have hc : (y : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hy.ne')
  have h := (integrable_contractionC hC hδ measurable_masslessPhotons photonBound_massless
    tensorFacts.ren_measurable (TensorFacts.ren_bound hR) hy).const_mul (((y : ℂ) ^ 2)⁻¹)
  refine h.congr (.of_forall fun k => ?_)
  simp only [contraction_eq]
  rw [mul_left_comm, inv_mul_cancel_left₀ hc]

/-- **The outer integral** is the integral of the complex integrand. -/
theorem outerValue_renTensor {y : ℝ} (hy : 0 < y) : (outerValue y renTensor : ℂ) =
    ∫ k : E4 × E4, (masslessPhotons k : ℂ) * lineSum y (renTensor k.1 k.2) k := by
  set F : E4 × E4 → ℂ := fun k => (masslessPhotons k : ℂ) * lineSum y (renTensor k.1 k.2) k
  have h1 : conj (∫ k, F k) = ∫ k, F k := by
    rw [← integral_conj, ← integral_turnE_prod F]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only [F, map_mul, Complex.conj_ofReal, conj_lineSum hy.ne', masslessPhotons, ← turnE_sub,
      sqE_turnE]
  have h2 : outerValue y renTensor = (∫ k, F k).re :=
    (integral_congr_ae (.of_forall fun k => (Complex.re_ofReal_mul _ _).symm)).trans
      (integral_re (integrable_lineSum_renTensor hy))
  rw [h2]
  exact Complex.conj_eq_iff_re.1 h1

end QED.FourLoop.LoopB.Link

end
