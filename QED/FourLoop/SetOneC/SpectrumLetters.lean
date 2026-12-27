/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.SpectrumWord
public import QED.FourLoop.PowerCounting.FlowEnough
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Numerators as sums of words, and the degree of divergence

* `AffPoly.worded`: a polynomial numerator of degree `d` in one momentum is a linear combination
  of products of `d` letters, a letter being `1` or a component of the momentum.
* `prod_place`: `d ≤ 2 n` letters are distributed over `n` denominators, first one to each
  denominator and then a second one to the first `d - n` of them.
* `degree_of_integrable`: if the power counting majorant with exponents `e` is integrable over `L`
  four-momenta, then `4 L < ∑ e`.
-/

@[expose] public section

open Complex MeasureTheory Filter
open QED.WickModel QED.PowerCounting QED.TwoLoop QED.GradedProof.X0
open QED.ChainProof.SetALinkV (nu nu_pos one_le_nu)

namespace QED.FourLoop.DressedLoop.Spectrum

noncomputable section

/-- A linear combination of products of `d` letters. -/
def Worded (d : ℕ) (N : (Fin 4 → ℝ) → ℂ) : Prop :=
  ∃ w : (Fin d → Option (Fin 4)) → ℂ, ∀ k, N k = ∑ t, w t * ∏ j, letter (t j) k

theorem Worded.const (d : ℕ) (z : ℂ) : Worded d fun _ => z := by
  refine ⟨fun t => if t = fun _ => none then z else 0, fun k => ?_⟩
  simp [ite_mul, letter]

theorem Worded.mul {d d' : ℕ} {N N' : (Fin 4 → ℝ) → ℂ} (h : Worded d N) (h' : Worded d' N') :
    Worded (d + d') fun k => N k * N' k := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := h'
  refine ⟨fun t => w (fun j => t (Fin.castAdd d' j)) * w' (fun j => t (Fin.natAdd d j)),
    fun k => ?_⟩
  beta_reduce
  rw [hw, hw', Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    ← Equiv.sum_comp (Fin.appendEquiv d d')]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right,
    Fin.prod_univ_add]
  ring

/-- **A numerator of degree `d` is a sum of words with `d` letters.** -/
theorem affPoly_worded {d : ℕ} {N : (Fin 4 → ℝ) → ℂ} (h : AffPoly d N) : Worded d N := by
  induction h with
  | const z => exact Worded.const 0 z
  | aff u w =>
    refine ⟨fun t => (t 0).elim u w, fun k => ?_⟩
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Option (Fin 4))).symm, Fintype.sum_option]
    simp [letter]
  | mul _ _ ih ih' => exact ih.mul ih'
  | add _ _ ih ih' =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨w', hw'⟩ := ih'
    exact ⟨fun t => w t + w' t, fun k => by
      beta_reduce
      rw [hw, hw', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring⟩
  | @mono d d' N hd _ ih =>
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
    simpa using ih.mul (Worded.const e 1)

/-! ### Distribution over the denominators -/

/-- The letter at place `j` of denominator `b`, among `n` denominators. -/
def place (n : ℕ) {d : ℕ} (t : Fin d → Option (Fin 4)) (b : ℕ) (j : Fin 2) : Option (Fin 4) :=
  if h : b + j * n < d then t ⟨b + j * n, h⟩ else none

@[to_additive]
theorem prod_place {R : Type*} [CommMonoid R] (g : Option (Fin 4) → R) (hg : g none = 1)
    {n d : ℕ} (hd : d ≤ 2 * n) (t : Fin d → Option (Fin 4)) :
    ∏ b : Fin n, ∏ j : Fin 2, g (place n t b j) = ∏ i, g (t i) := by
  let G : ℕ → R := fun i => if h : i < d then g (t ⟨i, h⟩) else 1
  have h1 : ∀ b j, g (place n t b j) = G (b + j * n) := fun b j => by
    unfold place
    simp only [G]
    split_ifs <;> simp [hg]
  have h2 : ∏ i, g (t i) = ∏ i ∈ Finset.range d, G i := by
    rw [Finset.prod_range]
    exact Finset.prod_congr rfl fun i _ => by simp [G]
  simp only [h1, Fin.prod_univ_two, Finset.prod_mul_distrib]
  simp only [Fin.val_zero, Fin.val_one, zero_mul, add_zero, one_mul]
  rw [← Finset.prod_range (fun i => G i), ← Finset.prod_range (fun i => G (i + n)), h2]
  simp only [add_comm _ n]
  rw [← Finset.prod_range_add]
  refine (Finset.prod_subset (Finset.range_mono (by omega)) fun i _ hi => ?_).symm
  simp only [Finset.mem_range, not_lt] at hi
  simp [G, Nat.not_lt.mpr hi]

/-- Only the first `d - n` denominators take a second letter. -/
theorem card_second (n : ℕ) {d : ℕ} (t : Fin d → Option (Fin 4)) :
    (Finset.univ.filter fun b : Fin n => (place n t b 1).isSome).card ≤ d - n := by
  rw [← Finset.card_range (d - n)]
  refine Finset.card_le_card_of_injOn Fin.val (fun b hb => ?_) Fin.val_injective.injOn
  have h := (Finset.mem_filter.mp hb).2
  unfold place at h
  split_ifs at h with h1
  · simp only [Fin.val_one, one_mul] at h1
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
  · simp at h

/-! ### The degree of divergence -/

variable {L : ℕ} {ι : Type} [Fintype ι]

/-- **The integrals converge superficially.** -/
theorem degree_of_integrable (hL : 0 < L) (A : ι → Fin L → ℤ) (e : ι → ℕ)
    (h : Integrable (factorBound (E := Fin 4 → ℝ) A e)) : 4 * L < ∑ i, e i := by
  classical
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  set n := ∑ i, e i with hn
  let B : ℝ := 1 + ∑ i, ∑ s, |(A i s : ℝ)|
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have h1 : ∀ (ℓ : Fin L → Fin 4 → ℝ) i, nu (reading (A i) ℓ) ≤ B * (1 + ‖ℓ‖) := by
    intro ℓ i
    have h2 : ‖reading (A i) ℓ‖ ≤ (∑ s, |(A i s : ℝ)|) * ‖ℓ‖ := by
      unfold reading
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm ℓ s) (abs_nonneg _)
    have h3 : ∑ s, |(A i s : ℝ)| ≤ ∑ i, ∑ s, |(A i s : ℝ)| :=
      Finset.single_le_sum (f := fun i => ∑ s, |(A i s : ℝ)|) (fun _ _ => by positivity)
        (Finset.mem_univ i)
    have h4 := norm_nonneg ℓ
    unfold nu
    simp only [B]
    nlinarith [mul_le_mul_of_nonneg_right h3 h4]
  have h2 : Integrable fun ℓ : Fin L → Fin 4 → ℝ => ((1 + ‖ℓ‖) ^ n)⁻¹ := by
    refine (h.const_mul (B ^ n)).mono' ?_ (Eventually.of_forall fun ℓ => ?_)
    · refine (Continuous.inv₀ (by fun_prop) fun ℓ => ?_).aestronglyMeasurable
      positivity
    · rw [Real.norm_of_nonneg (by positivity)]
      have h3 : ∏ i, nu (reading (A i) ℓ) ^ e i ≤ B ^ n * (1 + ‖ℓ‖) ^ n := by
        rw [← mul_pow, hn, ← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (nu_pos _).le _) fun i _ =>
          pow_le_pow_left₀ (nu_pos _).le (h1 ℓ i) _
      have h4 : 0 < ∏ i, nu (reading (A i) ℓ) ^ e i :=
        Finset.prod_pos fun i _ => pow_pos (nu_pos _) _
      have h5 : (0 : ℝ) < B ^ n := by positivity
      unfold factorBound
      rw [Finset.prod_inv_distrib, inv_le_comm₀ (by positivity) (by positivity), mul_inv, inv_inv]
      rw [inv_mul_le_iff₀ h5]
      exact h3
  have h3 := (integrable_fun_norm_addHaar (E := Fin L → Fin 4 → ℝ) volume
    (f := fun y : ℝ => ((1 + y) ^ n)⁻¹)).mp h2
  have hdim : Module.finrank ℝ (Fin L → Fin 4 → ℝ) = 4 * L := by
    simp [Module.finrank_pi_fintype, mul_comm]
  rw [hdim] at h3
  by_contra! hle
  have h4 : IntegrableOn (fun y : ℝ => y ^ (-1 : ℝ)) (Set.Ioi 1) := by
    refine ((h3.mono_set (Set.Ioi_subset_Ioi zero_le_one)).const_mul (2 ^ n)).mono' ?_ ?_
    · exact (measurable_id.pow_const _).aestronglyMeasurable
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with y hy
      have hy1 : (1 : ℝ) < y := hy
      have hy0 : 0 < y := by linarith
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg_one, smul_eq_mul]
      have h5 : (1 + y) ^ n ≤ 2 ^ n * y ^ n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith) n
      have h6 : y ^ n ≤ y ^ (4 * L - 1) * y := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ hy1.le (by omega)
      rw [← mul_assoc, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hy0 (by positivity),
        one_mul]
      calc (1 + y) ^ n ≤ 2 ^ n * y ^ n := h5
        _ ≤ 2 ^ n * (y ^ (4 * L - 1) * y) := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = _ := by ring
  exact absurd ((integrableOn_Ioi_rpow_iff zero_lt_one).mp h4) (by norm_num)

end

end QED.FourLoop.DressedLoop.Spectrum

end
