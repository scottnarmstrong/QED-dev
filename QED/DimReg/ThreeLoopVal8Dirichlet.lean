/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFaceConv

/-!
# The Dirichlet integral on the positive orthant

Repeated beta-prime integration evaluates the weight associated with the
sum of independent unit-mass tadpole parameters.
-/

@[expose] public section

open Complex MeasureTheory Set

namespace QED.DimReg.ThreeLoop

variable {N : ℕ}

/-- The power weight for the Dirichlet integral on the positive orthant. -/
noncomputable def orthantSumWeight (r : Fin N → ℂ) (a : ℂ)
    (x : Fin N → ℝ) : ℂ :=
  (∏ i, (x i : ℂ) ^ (r i - 1)) * ((1 + ∑ i, x i : ℝ) : ℂ) ^ (-a)

private theorem measurable_orthantSumWeight (r : Fin N → ℂ) (a : ℂ) :
    Measurable (orthantSumWeight r a) := by
  unfold orthantSumWeight
  fun_prop

private theorem sumWeight_snoc_eq (r : Fin (N + 1) → ℂ) (a : ℂ)
    {x : Fin N → ℝ} (hx : x ∈ posOrthant N) {t : ℝ} (ht : 0 < t) :
    orthantSumWeight r a (Fin.snoc x t) =
      orthantSumWeight (Fin.init r) a x *
        betaPrimeIntegrand (r (Fin.last N)) (a - r (Fin.last N)) (1 + ∑ i, x i)⁻¹ t := by
  let C : ℝ := 1 + ∑ i, x i
  have hC : 0 < C := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ => (mem_posOrthant.mp hx i).le)
  have he : 1 + ((∑ i, x i) + t) = C * (1 + C⁻¹ * t) := by
    rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
    ring
  unfold orthantSumWeight betaPrimeIntegrand
  rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [he, cpow_ofReal_mul hC.le (by positivity)]
  change _ = (∏ i : Fin N, (x i : ℂ) ^ (r i.castSucc - 1)) * (C : ℂ) ^ (-a) * _
  rw [show r (Fin.last N) + (a - r (Fin.last N)) = a by ring]
  ring

private theorem sumWeight_scale (r : Fin N → ℂ) (a b : ℂ) {x : Fin N → ℝ}
    (hx : x ∈ posOrthant N) :
    orthantSumWeight r a x * (((1 + ∑ i, x i : ℝ)⁻¹ : ℝ) : ℂ) ^ (-b) =
      orthantSumWeight r (a - b) x := by
  let C : ℝ := 1 + ∑ i, x i
  have hC : 0 < C := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ => (mem_posOrthant.mp hx i).le)
  unfold orthantSumWeight
  change (_ * (C : ℂ) ^ (-a)) * ((C⁻¹ : ℝ) : ℂ) ^ (-b) = _ * (C : ℂ) ^ (-(a - b))
  rw [ofReal_inv_cpow hC, neg_neg, mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.mpr hC.ne')]
  congr 2
  ring

/-- The absolutely convergent Dirichlet integral on the positive orthant. -/
theorem integral_posOrthant_sum_power (r : Fin N → ℂ) (a : ℂ)
    (hr : ∀ i, 0 < (r i).re) (ha : 0 < (a - ∑ i, r i).re) :
    IntegrableOn (orthantSumWeight r a) (posOrthant N) ∧
      (∫ x in posOrthant N, orthantSumWeight r a x) =
        (∏ i, Gamma (r i)) * Gamma (a - ∑ i, r i) / Gamma a := by
  induction N generalizing a with
  | zero =>
    have hpos : 0 < a.re := by simpa using ha
    simp [orthantSumWeight, show posOrthant 0 = univ by ext; simp [mem_posOrthant],
      Gamma_ne_zero_of_re_pos hpos]
    rw [Measure.real, volume_pi, Measure.pi_univ]
    simp
  | succ n ih =>
    let b := r (Fin.last n)
    let r' := Fin.init r
    have hb : 0 < b.re := hr _
    have hs : (∑ i, r i) = (∑ i, r' i) + b := Fin.sum_univ_castSucc r
    have ha' : 0 < (a - b - ∑ i, r' i).re := by
      rwa [sub_right_comm, ← sub_add_eq_sub_sub, ← hs]
    have hab : 0 < (a - b).re := by
      rw [sub_re, Complex.re_sum] at ha'
      exact lt_of_le_of_lt (Finset.sum_nonneg fun i _ => (hr i.castSucc).le) (sub_pos.mp ha')
    have hC (x : Fin n → ℝ) (hx : x ∈ posOrthant n) :
        0 < (1 + ∑ i, x i)⁻¹ :=
      inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos
        (Finset.sum_nonneg fun i _ => (mem_posOrthant.mp hx i).le))
    have hme : Measurable (fun z : ℝ × (Fin n → ℝ) =>
        orthantSumWeight r a (Fin.snoc z.2 z.1)) :=
      (measurable_orthantSumWeight r a).comp (measurable_snoc_swap n)
    obtain ⟨hI, hE⟩ := ih r' (a - b) (fun i => hr i.castSucc) ha'
    have hS : IntegrableOn (fun x : Fin n → ℝ => orthantSumWeight r' a x *
        ((((1 + ∑ i, x i)⁻¹ : ℝ)) : ℂ) ^ (-b)) (posOrthant n) :=
      hI.congr_fun (fun _ hx => (sumWeight_scale r' a b hx).symm)
        (measurableSet_posOrthant n)
    have hF (t : ℝ) (ht : 0 < t) (x : Fin n → ℝ) (hx : x ∈ posOrthant n) :=
      sumWeight_snoc_eq r a hx ht
    refine ⟨integrableOn_posOrthant_snoc.mpr (integrableOn_prod_betaPrime
      (measurableSet_posOrthant _) hb hab hme.aestronglyMeasurable hC hF hS), ?_⟩
    rw [setIntegral_posOrthant_snoc, integral_prod_betaPrime
      (measurableSet_posOrthant _) hb hab hme.aestronglyMeasurable hC hF hS]
    rw [setIntegral_congr_fun (measurableSet_posOrthant _) (fun _ hx => sumWeight_scale r' a b hx),
      hE, Fin.prod_univ_castSucc, hs]
    have hsum : a - b - ∑ i, r' i = a - ((∑ i, r' i) + b) := by ring
    rw [hsum, show b + (a - b) = a by ring]
    field_simp [Gamma_ne_zero_of_re_pos hab]
    dsimp only [r', b, Fin.init]
    ring

end QED.DimReg.ThreeLoop
