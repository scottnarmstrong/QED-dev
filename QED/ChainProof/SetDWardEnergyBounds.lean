/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardPropDeriv
public import QED.ChainProof.RepsIntBBFactors
import QED.ChainProof.SetALinkIntVCx

/-! # Bounds on the energy factors locally in the spatial momenta -/

public section

open Complex
open scoped Matrix.Norms.Operator

namespace QED.ChainProof.SetDNest

open QED.ChainProof.RepsIntBB QED.Integration.ThreeLoop
open QED.OneLoop (electronPropagator)
open QED.TwoLoop.Bridge (propDenom electronNumerator)

private theorem sd_sq3_le (y : Fin 3 → ℝ) (B : ℝ) (hB : ‖y‖ ≤ B) :
    sq3 y ≤ 3 * B ^ 2 := by
  have hh (i : Fin 3) : y i ^ 2 ≤ B ^ 2 := by
    have := (norm_le_pi_norm y i).trans hB
    rw [Real.norm_eq_abs] at this
    nlinarith [abs_nonneg (y i), sq_abs (y i)]
  simp only [sq3, Fin.sum_univ_three]
  linarith [hh 0, hh 1, hh 2]

/-- At fixed energy offset and bounded spatial momentum, the denominator gives two powers of
energy decay, uniformly in the spatial momentum. -/
theorem sd_invDenom_energy_bound (M ε a B : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℝ) (y : Fin 3 → ℝ), ‖y‖ ≤ B →
      ‖(propDenom M ε (Fin.cons (t + a) y))⁻¹‖ ≤ K * ((1 + |t|)⁻¹) ^ 2 := by
  let k := kRect a (3 * B ^ 2 + M ^ 2) ε
  have hk : 0 < k := kRect_pos (by positivity) hε
  refine ⟨2 * k, by positivity, ?_⟩
  intro t y hB
  have hD := norm_inv_denC_rect (h := 0) (z := 1) (a := a)
    (one_mem_rotRect le_rfl) hε (by simp only [zero_mul]; positivity) M y t
    (X := ((t + a : ℝ) : ℂ)) (by simp)
  have he : denC M ε (mk ((t + a : ℝ) : ℂ) y) = propDenom M ε (Fin.cons (t + a) y) := by
    rw [← cv_cons, denC_cv]
    rfl
  rw [he] at hD
  have hc : kRect a (sq3 y + M ^ 2) ε ≤ k := by
    have hs := sd_sq3_le y B hB
    simp only [k, kRect]
    gcongr
  refine hD.trans ((div_le_div_of_nonneg_right hc (by positivity)).trans ?_)
  rw [inv_pow, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left (QED.ChainProof.SetALinkV.one_add_abs_sq_le t) hk.le]

private theorem sd_num_energy_bound (M a B : ℝ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℝ) (y : Fin 3 → ℝ), ‖y‖ ≤ B →
      ‖electronNumerator M (Fin.cons (t + a) y)‖ ≤ K * (1 + |t|) := by
  let g := gammaBound
  have hg : 0 ≤ g := gammaBound_nonneg
  let D := 1 + |a| + B
  refine ⟨|M| * ‖(1 : SetDSpinMatrix)‖ + 16 * g * D, by dsimp [D]; positivity, ?_⟩
  intro t y hy
  have hμ (μ : Fin 4) : ‖cv (Fin.cons (t + a) y) μ‖ ≤ D * (1 + |t|) := by
    rw [cv_cons]
    refine (norm_mk_le _ _ _).trans ?_
    rw [norm_real, Real.norm_eq_abs]
    have ha := abs_add_le t a
    dsimp [D]
    nlinarith [abs_nonneg a, abs_nonneg t, mul_nonneg (abs_nonneg a) (abs_nonneg t),
      mul_nonneg hB (abs_nonneg t)]
  have he : numC M (cv (Fin.cons (t + a) y)) = electronNumerator M (Fin.cons (t + a) y) := by
    rw [numC, slashC_cv]
    rfl
  have hn := norm_numC_le M hμ
  rw [he] at hn
  refine hn.trans ?_
  unfold g
  nlinarith [mul_nonneg (mul_nonneg (abs_nonneg M) (norm_nonneg (1 : SetDSpinMatrix)))
    (abs_nonneg t)]

/-- An undifferentiated propagator gives one inverse power of energy uniformly on bounded
spatial sets. -/
theorem sd_prop_energy_bound (M ε a B : ℝ) (hε : 0 < ε) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℝ) (y : Fin 3 → ℝ), ‖y‖ ≤ B →
      ‖electronPropagator M ε (Fin.cons (t + a) y)‖ ≤ K * (1 + |t|)⁻¹ := by
  obtain ⟨D, hD0, hD⟩ := sd_invDenom_energy_bound M ε a B hε
  obtain ⟨N, hN0, hN⟩ := sd_num_energy_bound M a B hB
  refine ⟨D * N, mul_nonneg hD0 hN0, fun t y hy => ?_⟩
  let p : Fin 4 → ℝ := Fin.cons (t + a) y
  change ‖(propDenom M ε p)⁻¹ • electronNumerator M p‖ ≤ _
  rw [norm_smul]
  refine (mul_le_mul (hD t y hy) (hN t y hy) (norm_nonneg _) (by positivity)).trans ?_
  field_simp
  exact le_rfl

/-- At bounded spatial momentum a spatial derivative of the propagator has the same uniform
energy majorant as the propagator itself. -/
theorem sd_spatialPropDerivative_energy_bound (M ε a B : ℝ) (hε : 0 < ε) (hB : 0 ≤ B)
    (v : Fin 4 → ℝ) (hv : v 0 = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℝ) (y : Fin 3 → ℝ), ‖y‖ ≤ B →
      ‖sdPropDerivative M ε (Fin.cons (t + a) y) v‖ ≤ K * (1 + |t|)⁻¹ := by
  obtain ⟨D, hD0, hD⟩ := sd_invDenom_energy_bound M ε a B hε
  obtain ⟨N, hN0, hN⟩ := sd_num_energy_bound M a B hB
  let V := 2 * B * (|v 1| + |v 2| + |v 3|)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  refine ⟨D * ‖Dirac.slash v‖ + V * D ^ 2 * N, by positivity, fun t y hy => ?_⟩
  let p : Fin 4 → ℝ := Fin.cons (t + a) y
  have hdot : ‖((2 * Minkowski.dot p v : ℝ) : ℂ)‖ ≤ V := by
    rw [norm_real, Real.norm_eq_abs, Minkowski.dot_eq, hv]
    simp only [mul_zero, neg_zero, zero_add]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hb (i : Fin 3) : |y i| ≤ B := by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm y i).trans hy
    rw [show V = 2 * (B * (|v 1| + |v 2| + |v 3|)) by dsimp [V]; ring]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)
    calc
      _ ≤ |p 1 * v 1| + |p 2 * v 2| + |p 3 * v 3| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ B * (|v 1| + |v 2| + |v 3|) := by
        rw [abs_mul, abs_mul, abs_mul, mul_add, mul_add]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (hb 0) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hb 1) (abs_nonneg _)))
          (mul_le_mul_of_nonneg_right (hb 2) (abs_nonneg _))
  have hν : 0 < 1 + |t| := by positivity
  have h₁ : ((1 + |t|)⁻¹) ^ 2 ≤ (1 + |t|)⁻¹ := by
    have hu : (1 + |t|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg t])
    rw [pow_two]
    exact mul_le_of_le_one_right (by positivity) hu
  unfold sdPropDerivative
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_neg, norm_mul, norm_pow]
  calc
    _ ≤ (D * ((1 + |t|)⁻¹) ^ 2) * ‖Dirac.slash v‖ +
      V * (D * ((1 + |t|)⁻¹) ^ 2) ^ 2 * (N * (1 + |t|)) := by
      have hh := pow_le_pow_left₀ (norm_nonneg _) (hD t y hy) 2
      refine add_le_add (mul_le_mul_of_nonneg_right (hD t y hy) (norm_nonneg _)) ?_
      apply mul_le_mul (mul_le_mul hdot hh (by positivity) hV) (hN t y hy)
      all_goals positivity
    _ = (D * ‖Dirac.slash v‖) * ((1 + |t|)⁻¹) ^ 2 +
      (V * D ^ 2 * N) * ((1 + |t|)⁻¹) ^ 3 := by
      field_simp
    _ ≤ _ := by
      have h₂ : ((1 + |t|)⁻¹) ^ 3 ≤ (1 + |t|)⁻¹ := by
        rw [pow_succ]
        refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
        rw [← pow_two]
        exact h₁
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left h₂ (by positivity))

end QED.ChainProof.SetDNest

end
