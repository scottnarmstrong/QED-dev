/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimFactorBounds
public import QED.ChainProof.SetDPhotonLimKernelExpansion
public import QED.ChainProof.SetDPhotonLimEnvelope

/-! # Bounds for individual surviving terms of the centered expansion -/

public section

open Complex Matrix
open QED.Integration.LoopParam QED.Integration.LoopWick

namespace QED.ChainProof.SetDWard

private theorem sd_radial_power_le {Q V₀ V : ℝ} (hQ : 0 ≤ Q)
    (hV₀ : 0 < V₀) (hV : V₀ ≤ V) {k p : ℕ} (hkp : k ≤ p) :
    Q ^ k * ((Q + V) ^ p)⁻¹ ≤ ((Q + V₀) ^ (p - k))⁻¹ := by
  have hd : 0 < Q + V₀ := add_pos_of_nonneg_of_pos hQ hV₀
  have hs : Q + V₀ ≤ Q + V := add_le_add_right hV _
  calc
    _ ≤ Q ^ k * ((Q + V₀) ^ p)⁻¹ := mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos hd _) (pow_le_pow_left₀ hd.le hs _)) (pow_nonneg hQ _)
    _ ≤ (Q + V₀) ^ k * ((Q + V₀) ^ p)⁻¹ := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hQ (le_add_of_nonneg_right hV₀.le) _)
        (inv_nonneg.mpr (pow_nonneg hd.le _))
    _ = _ := by
      have hp : (Q + V₀) ^ p = (Q + V₀) ^ k * (Q + V₀) ^ (p - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkp]
      rw [hp, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hd.ne'), one_mul]

/-- Every surviving even choice is pointwise bounded by its certified radial envelope. -/
theorem sd_softChoiceKernel_le (w : SdSoftWord) (hm : 0 < w.m) (hM : w.m ≤ w.M)
    (T : Finset (Fin 7)) (p : ℕ) (hEven : Even T.card) (hp : T.card / 2 ≤ p)
    (hT : ∀ i : Fin 4, sdSoftClosedIndex i ∈ T → w.isNumDeriv i = false ∧ w.flip i = true)
    (hExtra : (Fin.last 6 ∈ T ↔ w.bump = true))
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 < z i) (hA : (symanzikMatrix (sdSoftAlpha w.o) z).PosDef)
    (ℓ : Fin 3 → Fin 4 → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hconst : ∀ i, ‖sdSoftWordConst w z i‖ ≤
      C * if sdSoftShiftFlag w i then sdSoftShiftAbs w.o z (sdSoftWordRow w i) else 1)
    (hlinear : ∀ i, ‖sdSoftWordLinear w ℓ i‖ ≤
      C * (sdSoftVarianceRoot w.o z (sdSoftWordRow w i) *
        Real.sqrt (euclQuad (symanzikMatrix (sdSoftAlpha w.o) z) ℓ)))
    (hden : (sdMomentDenom w.g w.j w.bump).length = p) :
    let ctr := sdMomentCenter w.g w.j w.bump (sdSoftChoiceState w T)
      (decide (0 ∈ T)) (decide (1 ∈ T))
    let sh := sdMomentShift w.g w.j w.bump (sdSoftChoiceState w T)
    ‖sdSoftChoiceKernel w T p z ℓ‖ ≤ C ^ 7 *
      sdSoftRadialEnvelope w.o w.m (sdMomentDenom w.g w.j w.bump) ctr sh z ℓ := by
  intro ctr sh
  let Q := euclQuad (symanzikMatrix (sdSoftAlpha w.o) z) ℓ
  let V := symanzikV (sdSoftAlpha w.o) (sdSoftOffset w.m) (sdSoftMass w.m w.M) z
  let V₀ := sdSoftRadialV w.o w.m z
  have hu : 0 < symanzikU (sdSoftAlpha w.o) z := hA.det_pos
  have hQ : 0 ≤ Q := sd_euclQuad_nonneg_of_posDef hA ℓ
  have hV₀ : 0 < V₀ := mul_pos (pow_pos hm _) (div_pos (sd_softFTerms_eval_pos w.o z hz) hu)
  have hV : V₀ ≤ V := sd_softF_div_le_remainder w.o hm hM z (fun i => (hz i).le) hu
  have hd : 0 < Q + V := add_pos_of_nonneg_of_pos hQ (hV₀.trans_le hV)
  let H := (ctr.map (sdSoftVarianceRoot w.o z)).prod
  let S := (sh.map (sdSoftShiftAbs w.o z)).prod
  have hH : 0 ≤ H := List.prod_nonneg fun c hc => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact Real.sqrt_nonneg _
  have hS : 0 ≤ S := List.prod_nonneg fun c hc => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact div_nonneg (abs_nonneg _) hu.le
  have hl :
      (∏ i ∈ T, ‖sdSoftWordLinear w ℓ i‖) ≤ C ^ T.card * (H * Q ^ (T.card / 2)) := by
    have hh := Finset.prod_le_prod₀ (s := T) (fun i _ => norm_nonneg (sdSoftWordLinear w ℓ i))
      (fun i _ => hlinear i)
    simp only [Finset.prod_mul_distrib, Finset.prod_const] at hh
    rw [sd_softChoice_center_prod w T hT hExtra] at hh
    change _ ≤ C ^ T.card * (H * (Real.sqrt Q) ^ T.card) at hh
    have hk : T.card = 2 * (T.card / 2) := by have := Nat.even_iff.mp hEven; omega
    have hsqrt : (Real.sqrt Q) ^ T.card = Q ^ (T.card / 2) := calc
      _ = (Real.sqrt Q) ^ (2 * (T.card / 2)) := congrArg (fun n => (Real.sqrt Q) ^ n) hk
      _ = _ := by rw [pow_mul, Real.sq_sqrt hQ]
    simpa only [hsqrt] using hh
  have hc :
      (∏ i ∈ Finset.univ \ T, ‖sdSoftWordConst w z i‖) ≤
        C ^ (7 - T.card) * S := by
    have hh := Finset.prod_le_prod₀ (s := Finset.univ \ T)
      (fun i _ => norm_nonneg (sdSoftWordConst w z i)) (fun i _ => hconst i)
    simp only [Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin] at hh
    rwa [sd_softChoice_shift_prod] at hh
  have hT₇ : T.card ≤ 7 := by simpa using Finset.card_le_univ T
  have hsum : C ^ T.card * C ^ (7 - T.card) = C ^ 7 := by
    rw [← pow_add, Nat.add_sub_of_le hT₇]
  have hh :
      (∏ i ∈ T, ‖sdSoftWordLinear w ℓ i‖) *
        (∏ i ∈ Finset.univ \ T, ‖sdSoftWordConst w z i‖) ≤ C ^ 7 * (H * S) * Q ^ (T.card / 2) := by
    calc
      _ ≤ (C ^ T.card * (H * Q ^ (T.card / 2))) * (C ^ (7 - T.card) * S) :=
        mul_le_mul hl hc (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (mul_nonneg (pow_nonneg hC _) (mul_nonneg hH (pow_nonneg hQ _)))
      _ = (C ^ T.card * C ^ (7 - T.card)) * (H * S) * Q ^ (T.card / 2) := by ring
      _ = _ := by rw [hsum]
  unfold sdSoftChoiceKernel
  simp only [norm_mul, norm_prod, norm_inv, norm_pow, norm_real]
  change _ * (‖Q + V‖ ^ p)⁻¹ ≤ _
  rw [Real.norm_of_nonneg hd.le]
  refine (mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr (pow_nonneg hd.le _))).trans ?_
  rw [mul_assoc]
  have hn := mul_le_mul_of_nonneg_left (sd_radial_power_le hQ hV₀ hV hp)
    (mul_nonneg (pow_nonneg hC 7) (mul_nonneg hH hS))
  have hk := sd_softChoice_center_length w T hT hExtra
  change ctr.length = T.card at hk
  unfold sdSoftRadialEnvelope
  rw [hden, hk]
  change _ ≤ C ^ 7 * ((H * S) * ((Q + V₀) ^ (p - T.card / 2))⁻¹)
  simpa only [mul_assoc]
    using hn

end QED.ChainProof.SetDWard

end
