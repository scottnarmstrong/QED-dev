/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopMassWords

/-!
# The bound of the renormalized two-loop tensor

At each parameter `s` of the inner photon the renormalized tensor is an integral over the loop
momentum with a majorant proportional to `radWeight s`, which is integrable. So the norm can be
taken inside the integral over `s`.
-/

@[expose] public section

open MeasureTheory Set
open QED.TotalProof.Lbl
open QED.FourLoop.QuenchedLoop (massOne)

namespace QED.FourLoop.LoopB

/-- The Ward identity of the first photon at a fixed parameter of the inner photon. -/
theorem radTensor_first {s : ℝ} (hs : 0 < s) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    ∑ μ, (k₁ μ : ℂ) * radTensor s k₁ k₃ (Function.update a 0 μ) u ρ = 0 := by
  have h1 := (transverse_innerTensor (damped_exp hs) k₁ k₃).first a u ρ
  have h2 := (transverse_massTensor k₁ k₃).first a u ρ
  rw [← chordTensor_eq] at h1
  simp only [radTensor, mul_sub, Finset.sum_sub_distrib, h1, mul_left_comm _ (massOne s : ℂ),
    ← Finset.mul_sum, h2, mul_zero, sub_zero]

theorem radRing_eq (s : ℝ) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    (fun L => radRing s k₁ k₃ L a u ρ) = fun L => wordSum (radFive s) k₁ k₃ L a u ρ := rfl

private theorem pi_ne : ((Real.pi ^ 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.2 (by positivity))

private theorem pi_le : ‖((Real.pi ^ 2 : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Real.pi_gt_three]))

section Assembly

variable {A : ℝ} (hA : 0 ≤ A) (hP : ∀ s, 0 < s → PieceBounds A (radWeight s) s)
  (hm : ∀ s m, Measurable (radFive s m))
  (hj : ∀ f : E4 → Fin 5 → E4, Measurable f → ∀ m, AEStronglyMeasurable
    (fun x : ℝ × E4 => radFive x.1 m (f x.2)) ((volume.restrict (Ioi 0)).prod volume))
  (he : ∀ s, 0 < s → ∀ k₁ k₃ a u ρ, radTensor s k₁ k₃ a u ρ =
    ((Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ L, radRing s k₁ k₃ L a u ρ)

include he in
private theorem ward_words {s : ℝ} (hs : 0 < s) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    ∑ μ, (k₁ μ : ℂ) *
      ∫ L, wordSum (radFive s) k₁ k₃ L (Function.update a 0 μ) u ρ = 0 := by
  have := radTensor_first hs k₁ k₃ a u ρ
  simp only [he s hs, radRing_eq, mul_left_comm _ (((Real.pi ^ 2 : ℝ) : ℂ)⁻¹),
    ← Finset.mul_sum] at this
  exact (mul_eq_zero.1 this).resolve_left pi_ne

include hA hP hm he in
/-- The bound at each parameter of the inner photon. -/
private theorem bound_at : ∃ C, 0 ≤ C ∧ ∀ s, 0 < s → ∀ k₁ k₃ a u ρ,
    ‖radTensor s k₁ k₃ a u ρ‖ ≤ C * radWeight s * (min 1 (‖k₁‖ + ‖k₃‖) ^ (1 / 96 : ℝ) *
      (1 + min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖)) ^ (-(1 / 96) : ℝ)) := by
  obtain ⟨C, hC, h⟩ := tensor_bound
  obtain ⟨K, hK, hn⟩ := near_rad hA
  refine ⟨C * K, by positivity, fun s hs k₁ k₃ a u ρ => ?_⟩
  have hb : LoopBounds (K * radWeight s) (radFive s) :=
    { meas := hm s
      near := hn (radWeight s) s (radWeight_nonneg hs) (hP s hs) }
  rw [he s hs, radRing_eq, norm_mul, mul_assoc C]
  exact (mul_le_of_le_one_left (norm_nonneg _) pi_le).trans
    (h (mul_nonneg hK (radWeight_nonneg hs)) hb (ward_words he hs) k₁ k₃ a u ρ)

include hj in
private theorem measurable_radRing (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    AEStronglyMeasurable (fun x : ℝ × E4 => radRing x.1 k₁ k₃ x.2 a u ρ)
      ((volume.restrict (Ioi 0)).prod volume) := by
  unfold radRing
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun t _ => ?_
  exact (hj (fun L j => L + wordMom i t k₁ k₃ j) (by fun_prop) _).const_mul _

include hA hP hm hj he in
/-- The bound of the renormalized tensor, given the bounds of the pieces with the inner photon, the
measurability and the reduction to loops with five sites. -/
theorem radTensor_bound_of : ∃ C δ : ℝ, 0 < δ ∧ ∀ (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4),
    IntegrableOn (fun s => radTensor s k₁ k₃ a u ρ) (Ioi 0) ∧
    ∫ s in Ioi (0 : ℝ), ‖radTensor s k₁ k₃ a u ρ‖ ≤
      C * (min 1 (‖k₁‖ + ‖k₃‖) ^ δ * (1 + min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖)) ^ (-δ)) := by
  obtain ⟨C, hC, h⟩ := bound_at hA hP hm he
  refine ⟨C * ∫ s in Ioi (0 : ℝ), radWeight s, 1 / 96, by norm_num, fun k₁ k₃ a u ρ => ?_⟩
  set D := min 1 (‖k₁‖ + ‖k₃‖) ^ (1 / 96 : ℝ) *
    (1 + min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖)) ^ (-(1 / 96) : ℝ) with hD
  have hmeas : AEStronglyMeasurable (fun s => radTensor s k₁ k₃ a u ρ)
      (volume.restrict (Ioi 0)) := by
    have h1 := (measurable_radRing hj k₁ k₃ a u ρ).integral_prod_right'.const_mul
      (((Real.pi ^ 2 : ℝ) : ℂ)⁻¹)
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (he s hs k₁ k₃ a u ρ).symm
  have hmaj : IntegrableOn (fun s => C * radWeight s * D) (Ioi 0) :=
    (integrableOn_radWeight.const_mul C).mul_const D
  have hle : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      ‖radTensor s k₁ k₃ a u ρ‖ ≤ C * radWeight s * D := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact h s hs k₁ k₃ a u ρ
  have hi : IntegrableOn (fun s => radTensor s k₁ k₃ a u ρ) (Ioi 0) := hmaj.mono' hmeas hle
  refine ⟨hi, (integral_mono_ae hi.norm hmaj hle).trans_eq ?_⟩
  rw [integral_mul_const, integral_const_mul]

end Assembly

end QED.FourLoop.LoopB

end
