/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerRing
import QED.TotalProof.LblWordDirac
import Mathlib.Tactic.FinCases

/-!
# Group IV(d): the sum over the six orders

* `sum_ringWord₄`: the words with two contracted pairs cancel in the sum over the six orders of the
  photons, so the logarithm of the mass drops out;
* `valueR_eq`: the value of one order for the mass `M` at real momenta is `ringTerm` at the momenta
  divided by `M`, up to the logarithm of `M`.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.InnerLight

/-- The sum over the six orders, written out. -/
theorem sum_orders {A : Type*} [AddCommMonoid A] (f : (Fin 4 → Fin 4) → A) :
    ∑ σ : Equiv.Perm (Fin 3), f (order σ) = f ![0, 1, 2, 3] + f ![0, 1, 3, 2] + f ![0, 2, 1, 3] +
      f ![0, 2, 3, 1] + f ![0, 3, 1, 2] + f ![0, 3, 2, 1] := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 3))).val.map order =
      ({![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![0, 2, 3, 1], ![0, 3, 1, 2],
        ![0, 3, 2, 1]} : Multiset (Fin 4 → Fin 4)) := by decide +kernel
  have h1 : ∑ σ : Equiv.Perm (Fin 3), f (order σ) =
      (((Finset.univ : Finset (Equiv.Perm (Fin 3))).val.map order).map f).sum := by
    rw [Multiset.map_map]
    rfl
  rw [h1, h]
  simp [add_assoc]

/-! ### Contractions of the Euclidean gamma matrices -/

/-- The Kronecker symbol. -/
def delta (a b : Fin 4) : ℂ := if a = b then 1 else 0

private theorem swap (a b : Fin 4) :
    gammaE a * gammaE b = (-2 * delta a b) • (1 : Spin) - gammaE b * gammaE a := by
  rw [eq_sub_iff_add_eq, Word.gammaE_anticomm]
  congr 1
  unfold delta
  split_ifs <;> simp

private theorem square (a : Fin 4) : gammaE a * gammaE a = -(1 : Spin) := by
  have h := swap a a
  have h2 : (2 : ℂ) • (gammaE a * gammaE a) = (2 : ℂ) • (-(1 : Spin)) := by
    rw [two_smul]
    nth_rewrite 1 [h]
    simp [delta]
  exact smul_right_injective _ two_ne_zero h2

private theorem contract_one (a : Fin 4) : ∑ ν, gammaE ν * gammaE a * gammaE ν =
    (2 : ℂ) • gammaE a := by
  have h (ν : Fin 4) : gammaE ν * gammaE a * gammaE ν =
      (-2 * delta ν a) • gammaE ν + gammaE a := by
    rw [swap ν a, sub_mul, mul_assoc, square, smul_mul_assoc, one_mul, mul_neg, mul_one,
      sub_neg_eq_add]
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ∑ ν, (-2 * delta ν a) • gammaE ν = (-2 : ℂ) • gammaE a := by
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [delta, hb]) (by simp)]
    simp [delta]
  rw [h1]
  module

private theorem contract_two (a b : Fin 4) : ∑ ν, gammaE ν * gammaE a * gammaE b * gammaE ν =
    (4 * delta a b) • (1 : Spin) := by
  have h (ν : Fin 4) : gammaE ν * gammaE a * gammaE b * gammaE ν =
      (-2 * delta ν a) • (gammaE b * gammaE ν) - gammaE a * (gammaE ν * gammaE b * gammaE ν) := by
    rw [swap ν a, sub_mul, sub_mul]
    simp [mul_assoc]
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, contract_one]
  have h1 : ∑ ν, (-2 * delta ν a) • (gammaE b * gammaE ν) =
      (-2 : ℂ) • (gammaE b * gammaE a) := by
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [delta, hc]) (by simp)]
    simp [delta]
  rw [h1, mul_smul_comm, swap a b]
  module

private theorem contract_three (a b c : Fin 4) :
    ∑ ν, gammaE ν * gammaE a * gammaE b * gammaE c * gammaE ν =
      (2 : ℂ) • (gammaE c * gammaE b * gammaE a) := by
  have h (ν : Fin 4) : gammaE ν * gammaE a * gammaE b * gammaE c * gammaE ν =
      (-2 * delta ν a) • (gammaE b * gammaE c * gammaE ν) -
        gammaE a * (gammaE ν * gammaE b * gammaE c * gammaE ν) := by
    rw [swap ν a, sub_mul, sub_mul, sub_mul]
    simp [mul_assoc]
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, contract_two]
  have h1 : ∑ ν, (-2 * delta ν a) • (gammaE b * gammaE c * gammaE ν) =
      (-2 : ℂ) • (gammaE b * gammaE c * gammaE a) := by
    rw [Finset.sum_eq_single a (fun d _ hd => by simp [delta, hd]) (by simp)]
    simp [delta]
  rw [h1, swap b c, sub_mul]
  simp only [mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
  module

private theorem trace_two (a b : Fin 4) : trace (gammaE a * gammaE b) = -4 * delta a b := by
  have h := congrArg trace (swap a b)
  rw [trace_sub, trace_mul_comm (gammaE b), trace_smul, trace_one] at h
  simp only [Fintype.card_fin, smul_eq_mul] at h
  push_cast at h
  linear_combination h / 2

private theorem trace_four (a b c d : Fin 4) :
    trace (gammaE a * gammaE b * gammaE c * gammaE d) =
      4 * (delta a b * delta c d - delta a c * delta b d + delta a d * delta b c) := by
  have h1 : gammaE a * gammaE b * gammaE c * gammaE d =
      (-2 * delta a b) • (gammaE c * gammaE d) - (-2 * delta a c) • (gammaE b * gammaE d) +
        (-2 * delta a d) • (gammaE b * gammaE c) - gammaE b * gammaE c * gammaE d * gammaE a := by
    have e1 : gammaE b * gammaE a * gammaE c * gammaE d =
        gammaE b * (gammaE a * gammaE c) * gammaE d := by simp only [mul_assoc]
    have e2 : gammaE b * (gammaE c * gammaE a) * gammaE d =
        gammaE b * gammaE c * (gammaE a * gammaE d) := by simp only [mul_assoc]
    rw [swap a b, sub_mul, sub_mul, e1, swap a c, mul_sub, sub_mul, e2, swap a d, mul_sub]
    simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, ← mul_assoc]
    abel
  have h2 := congrArg trace h1
  have e3 : trace (gammaE b * gammaE c * gammaE d * gammaE a) =
      trace (gammaE a * gammaE b * gammaE c * gammaE d) := by
    rw [trace_mul_comm]
    simp only [mul_assoc]
  rw [trace_sub, trace_add, trace_sub, e3] at h2
  simp only [trace_smul, trace_two, smul_eq_mul] at h2
  linear_combination h2 / 2

/-- The words with two contracted pairs. -/
theorem ringWord₄_eq (a : Fin 4 → Fin 4) : ringWord₄ (fun j => gammaE (a j)) =
    32 * (delta (a 0) (a 1) * delta (a 2) (a 3) + delta (a 0) (a 3) * delta (a 1) (a 2) -
      2 * (delta (a 0) (a 2) * delta (a 1) (a 3))) := by
  have h1 : ∑ ν, ∑ τ, ringWord (fun j => gammaE (a j))
      ![gammaE ν, gammaE ν, gammaE τ, gammaE τ] =
        4 * trace (gammaE (a 0) * gammaE (a 1) * gammaE (a 2) * gammaE (a 3)) := by
    have e (ν τ : Fin 4) : ringWord (fun j => gammaE (a j))
        ![gammaE ν, gammaE ν, gammaE τ, gammaE τ] =
          trace (gammaE (a 0) * (gammaE ν * gammaE (a 1) * gammaE ν) * gammaE (a 2) *
            (gammaE τ * gammaE (a 3) * gammaE τ)) := by simp [ringWord, mul_assoc]
    simp only [e, ← trace_sum, ← Finset.mul_sum, ← Finset.sum_mul, contract_one]
    simp only [mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
    ring
  have h2 : ∑ ν, ∑ τ, ringWord (fun j => gammaE (a j))
      ![gammaE ν, gammaE τ, gammaE ν, gammaE τ] =
        8 * delta (a 1) (a 3) * trace (gammaE (a 0) * gammaE (a 2)) := by
    have e (ν τ : Fin 4) : ringWord (fun j => gammaE (a j))
        ![gammaE ν, gammaE τ, gammaE ν, gammaE τ] =
          trace (gammaE (a 0) * (gammaE ν * gammaE (a 1) * gammaE τ * gammaE (a 2) * gammaE ν) *
            gammaE (a 3) * gammaE τ) := by simp [ringWord, mul_assoc]
    rw [Finset.sum_comm]
    simp only [e, ← trace_sum, ← Finset.mul_sum, ← Finset.sum_mul, contract_three]
    have e2 (τ : Fin 4) : gammaE (a 0) * (2 : ℂ) • (gammaE (a 2) * gammaE τ * gammaE (a 1)) *
        gammaE (a 3) * gammaE τ = (2 : ℂ) • (gammaE (a 0) * gammaE (a 2) *
          (gammaE τ * gammaE (a 1) * gammaE (a 3) * gammaE τ)) := by simp [mul_assoc]
    simp only [e2, ← Finset.smul_sum, ← Finset.mul_sum, contract_two]
    simp only [mul_smul_comm, mul_one, trace_smul, smul_eq_mul]
    ring
  have h3 : ∑ ν, ∑ τ, ringWord (fun j => gammaE (a j))
      ![gammaE ν, gammaE τ, gammaE τ, gammaE ν] =
        4 * trace (gammaE (a 0) * gammaE (a 1) * gammaE (a 2) * gammaE (a 3)) := by
    have e (ν τ : Fin 4) : ringWord (fun j => gammaE (a j))
        ![gammaE ν, gammaE τ, gammaE τ, gammaE ν] =
          trace ((gammaE ν * gammaE (a 0) * gammaE ν) * gammaE (a 1) *
            (gammaE τ * gammaE (a 2) * gammaE τ) * gammaE (a 3)) := by
      have h : ringWord (fun j => gammaE (a j)) ![gammaE ν, gammaE τ, gammaE τ, gammaE ν] =
        trace ((gammaE (a 0) * gammaE ν * gammaE (a 1) * gammaE τ * gammaE (a 2) * gammaE τ *
          gammaE (a 3)) * gammaE ν) := rfl
      rw [h, trace_mul_comm]
      simp only [mul_assoc]
    simp only [e, ← trace_sum, ← Finset.mul_sum, ← Finset.sum_mul, contract_one]
    simp only [mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
    ring
  unfold ringWord₄
  simp only [Finset.sum_add_distrib, h1, h2, h3, trace_two, trace_four]
  ring

/-- **The words with two contracted pairs cancel in the sum over the six orders.** -/
theorem sum_ringWord₄ (ν : Fin 4 → Fin 4) :
    ∑ σ : Equiv.Perm (Fin 3), ringWord₄ (fun j => gammaE (ν (order σ j))) = 0 := by
  have hc (a b : Fin 4) : delta a b = delta b a := by simp [delta, eq_comm]
  rw [sum_orders fun o => ringWord₄ fun j => gammaE (ν (o j))]
  simp only [ringWord₄_eq fun j => ν _, Matrix.cons_val]
  rw [hc (ν 3) (ν 2), hc (ν 2) (ν 1), hc (ν 3) (ν 1)]
  ring

/-! ### The value for a mass -/

theorem ringWord₂_smul (H S : Fin 4 → Spin) (a : ℂ) :
    ringWord₂ H (fun j => a • S j) = a ^ 2 * ringWord₂ H S := by
  have g0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have g1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have g2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have g3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  unfold ringWord₂
  rw [Fin.sum_univ_four, Fin.sum_univ_four, g0, g1, g2, g3]
  simp only [ringWord]
  simp [Function.update_apply, Finset.sum_insert, ← Finset.mul_sum, trace_smul]
  ring

/-- The real momentum of the line `j`. -/
def momR (o : Fin 4 → Fin 4) (κ : Fin 4 → Fin 4 → ℝ) (j : Fin 4) : Fin 4 → ℝ :=
  -∑ s ∈ Finset.Ioi j, κ (o s)

theorem castE_momR (o : Fin 4 → Fin 4) (κ : Fin 4 → Fin 4 → ℝ) (j : Fin 4) :
    castE (momR o κ j) = ringMom o (fun i => castE (κ i)) j := by
  funext μ
  simp [momR, ringMom, castE]

/-- **The value of one order for the mass `M`.** -/
theorem valueR_eq (o : Fin 4 → Fin 4) (κ : Fin 4 → Fin 4 → ℝ) (ν : Fin 4 → Fin 4) {M : ℝ}
    (hM : 0 < M) {x : Fin 3 → ℝ} (hx : x ∈ simplex) :
    valueR (fun j => gammaE (ν (o j))) (momR o κ) M x =
      ringTerm o (((M⁻¹ : ℝ) : ℂ) • fun i => castE (κ i)) ν (weights x) -
        (Real.log (M ^ 2) : ℂ) / 4 * ringWord₄ fun j => gammaE (ν (o j)) := by
  set H := fun j => gammaE (ν (o j))
  set k : Fin 4 → Fin 4 → ℂ := ((M⁻¹ : ℝ) : ℂ) • fun i => castE (κ i) with hk
  have hM' : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hM.ne'
  have hg := gapR_nonneg (momR o κ) hx
  have hm (j : Fin 4) (μ : Fin 4) : ringMom o k j μ = (M : ℂ)⁻¹ * (momR o κ j μ : ℂ) := by
    simp [ringMom, momR, hk, castE, Finset.mul_sum]
  have hmean (μ : Fin 4) : ringMean o k (weights x) μ =
      (M : ℂ)⁻¹ * (meanR (momR o κ) x μ : ℂ) := by
    simp only [ringMean, meanR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hm]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hS : (fun j => numE M (castE (momR o κ j - meanR (momR o κ) x))) = fun j =>
      (M : ℂ) • numE 1 (ringMom o k j - ringMean o k (weights x)) := by
    funext j
    simp only [numE, slashE, smul_sub, Finset.smul_sum, smul_smul, castE, Pi.sub_apply, hm, hmean]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun μ _ => ?_
      congr 1
      push_cast
      field_simp
  have hD : ringDen o k (weights x) = ((1 + gapR (momR o κ) x / M ^ 2 : ℝ) : ℂ) := by
    simp only [ringDen, sqC, hm, hmean, gapR, sqE]
    push_cast
    rw [sub_div, Finset.sum_div, add_sub_assoc]
    congr 2
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun μ _ => by field_simp
    · rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun μ _ => by field_simp
  have hpos : 0 < 1 + gapR (momR o κ) x / M ^ 2 := by positivity
  have hE : M ^ 2 + gapR (momR o κ) x = M ^ 2 * (1 + gapR (momR o κ) x / M ^ 2) := by
    field_simp
  unfold valueR ringValue ringTerm
  simp only [hD]
  rw [hS, ringWord_smul H _ fun _ => (M : ℂ), ringWord₂_smul, hE,
    Real.log_mul (by positivity) hpos.ne', ← ofReal_log hpos.le]
  have h0 : ((1 + gapR (momR o κ) x / M ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
  generalize ((1 + gapR (momR o κ) x / M ^ 2 : ℝ)) = E at h0 ⊢
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  field_simp
  ring

end QED.FourLoop.InnerLight

end
