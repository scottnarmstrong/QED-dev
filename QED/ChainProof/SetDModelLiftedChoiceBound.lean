/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelLiftSelections
public import QED.ChainProof.SetDModelLiftedAngular
public import QED.ChainProof.SetDPhotonLimKernelExpansion
public import QED.ChainProof.SetDPhotonLimEnvelope
import QED.ChainProof.SetDPhotonLimChoiceProducts

/-!
# Pointwise bounds for the raised word choices

Use the full centered degree of a surviving product, including the
extra closed factors, to absorb its radial power.
-/

public section

open Complex Matrix
open QED.ChainProof.SetDWard QED.Integration.LoopParam QED.Integration.LoopWick

namespace QED.ChainProof.SetDModel

/-- A single raised word term with the common radial denominator power. -/
@[expose] noncomputable def sdModelLiftedChoiceKernel (w : SdSoftWord)
    (T : Finset (Fin 7)) (l : List (Fin 8 × Fin 4)) (z : Fin 8 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  sdSoftChoiceKernel w T 14 z ℓ *
    (l.map fun j => sdModelClosedLiftFactor w.o z ℓ j.1 j.2).prod

private theorem radial_power_le {Q V₀ V : ℝ} (hQ : 0 ≤ Q)
    (hV₀ : 0 < V₀) (hV : V₀ ≤ V) {k p : ℕ} (hkp : k ≤ p) :
    Q ^ k * ((Q + V) ^ p)⁻¹ ≤ ((Q + V₀) ^ (p - k))⁻¹ := by
  have hd : 0 < Q + V₀ := add_pos_of_nonneg_of_pos hQ hV₀
  have hs : Q + V₀ ≤ Q + V := add_le_add_right hV _
  calc
    _ ≤ Q ^ k * ((Q + V₀) ^ p)⁻¹ := mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos hd _) (pow_le_pow_left₀ hd.le hs _)) (pow_nonneg hQ _)
    _ ≤ (Q + V₀) ^ k * ((Q + V₀) ^ p)⁻¹ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hQ (le_add_of_nonneg_right hV₀.le) _)
        (inv_nonneg.mpr (pow_nonneg hd.le _))
    _ = _ := by
      have hp : (Q + V₀) ^ p = (Q + V₀) ^ k * (Q + V₀) ^ (p - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkp]
      rw [hp, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hd.ne'), one_mul]

private theorem list_prod_center {ι : Type*} (r : List ι) (G : ι → ℝ) (s : ℝ) :
    (r.map (fun i => G i * s)).prod = (r.map G).prod * s ^ r.length := by
  induction r with
  | nil => simp
  | cons i r ih => simp only [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ]; ring

private theorem radial_length_lifted (g : Fin 3) (j : Fin 4) (bump : Bool) :
    (sdMomentDenom g j bump ++ sdModelLiftExtra g j bump).length = 14 := by
  fin_cases g <;> fin_cases j <;> cases bump <;> decide +kernel

/-- Each combined even choice is dominated by the certified lifted radial envelope. -/
theorem sdModel_liftedChoiceKernel_le (w : SdSoftWord) (hm : w.m = 1) (hM : w.M = 1)
    (T : Finset (Fin 7)) (l : List (Fin 8 × Fin 4))
    (hl : l.map Prod.fst = sdModelLiftExtra w.g w.j w.bump)
    (hT : ∀ i : Fin 4, sdSoftClosedIndex i ∈ T → w.isNumDeriv i = false ∧ w.flip i = true)
    (hExtra : (Fin.last 6 ∈ T ↔ w.bump = true))
    (he : (T.card + (sdModelLiftCenter l).length) % 2 = 0)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 < z i) (hA : (symanzikMatrix (sdSoftAlpha w.o) z).PosDef)
    (ℓ : Fin 3 → Fin 4 → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i, ‖sdSoftWordConst w z i‖ ≤
      C * if sdSoftShiftFlag w i then sdSoftShiftAbs w.o z (sdSoftWordRow w i) else 1)
    (hn : ∀ i, ‖sdSoftWordLinear w ℓ i‖ ≤
      C * (sdSoftVarianceRoot w.o z (sdSoftWordRow w i) *
        Real.sqrt (euclQuad (symanzikMatrix (sdSoftAlpha w.o) z) ℓ))) :
    let ctr := sdMomentCenter w.g w.j w.bump (sdSoftChoiceState w T)
      (decide (0 ∈ T)) (decide (1 ∈ T))
    let sh := sdMomentShift w.g w.j w.bump (sdSoftChoiceState w T)
    ‖sdModelLiftedChoiceKernel w T l z ℓ‖ ≤ (C ^ 7 * 4 ^ l.length) *
      sdSoftRadialEnvelope w.o 1 (sdMomentDenom w.g w.j w.bump ++
        sdModelLiftExtra w.g w.j w.bump) (ctr ++ sdModelLiftCenter l)
        (sh ++ sdModelLiftShift l) z ℓ := by
  intro ctr sh
  let Q := euclQuad (symanzikMatrix (sdSoftAlpha w.o) z) ℓ
  let V := symanzikV (sdSoftAlpha w.o) (sdSoftOffset w.m) (sdSoftMass w.m w.M) z
  let V₀ := sdSoftRadialV w.o 1 z
  let H := sdSoftVarianceRoot w.o z
  let S := sdSoftShiftAbs w.o z
  let B := sdSoftNumeratorBound w.o (ctr ++ sdModelLiftCenter l) (sh ++ sdModelLiftShift l) z
  let k := T.card + (sdModelLiftCenter l).length
  have hC₀ : ctr.length = T.card := sd_softChoice_center_length w T hT hExtra
  have hclen : (ctr ++ sdModelLiftCenter l).length = k := by rw [List.length_append, hC₀]
  have hkle : k ≤ 14 := by
    have hh := sdModel_lifted_even_degree_parity w.g w.j w.bump (sdSoftChoiceState w T)
      (decide (0 ∈ T)) (decide (1 ∈ T)) l hl (by rwa [hclen])
    have hh₁ := hh.1
    change (ctr ++ sdModelLiftCenter l).length ≤ 14 at hh₁
    rwa [hclen] at hh₁
  have hkp : k / 2 ≤ 14 := by omega
  have hu : 0 < symanzikU (sdSoftAlpha w.o) z := hA.det_pos
  have hQ : 0 ≤ Q := sd_euclQuad_nonneg_of_posDef hA ℓ
  have hV₀ : 0 < V₀ :=
    mul_pos (pow_pos zero_lt_one _) (div_pos (sd_softFTerms_eval_pos w.o z hz) hu)
  have hV : V₀ ≤ V := by
    rw [show V₀ = sdSoftRadialV w.o 1 z from rfl, ← hm]
    exact sd_softF_div_le_remainder w.o (by rw [hm]; norm_num) (by rw [hm, hM])
      z (fun i => (hz i).le) hu
  have hd : 0 < Q + V := add_pos_of_nonneg_of_pos hQ (hV₀.trans_le hV)
  have hH (r : List (Fin 8)) : 0 ≤ (r.map H).prod := List.prod_nonneg fun c hc => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact Real.sqrt_nonneg _
  have hS (r : List (Fin 8)) : 0 ≤ (r.map S).prod := List.prod_nonneg fun c hc => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact div_nonneg (abs_nonneg _) hu.le
  have hlin :
      (∏ i ∈ T, ‖sdSoftWordLinear w ℓ i‖) ≤
        C ^ T.card * ((ctr.map H).prod * (Real.sqrt Q) ^ T.card) := by
    have hh := Finset.prod_le_prod₀ (s := T)
      (fun i _ => norm_nonneg (sdSoftWordLinear w ℓ i)) (fun i _ => hn i)
    simp only [Finset.prod_mul_distrib, Finset.prod_const] at hh
    rw [sd_softChoice_center_prod w T hT hExtra] at hh
    exact hh
  have hcon :
      (∏ i ∈ Finset.univ \ T, ‖sdSoftWordConst w z i‖) ≤ C ^ (7 - T.card) * (sh.map S).prod := by
    have hh := Finset.prod_le_prod₀ (s := Finset.univ \ T)
      (fun i _ => norm_nonneg (sdSoftWordConst w z i)) (fun i _ => hc i)
    simp only [Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin] at hh
    rwa [sd_softChoice_shift_prod] at hh
  have hLift := sdModel_norm_closedLiftProduct_le w.o z hA ℓ l
  change _ ≤ 4 ^ l.length *
    (((sdModelLiftCenter l).map fun i => H i * Real.sqrt Q).prod *
      ((sdModelLiftShift l).map S).prod) at hLift
  rw [list_prod_center] at hLift
  have hP :=
    mul_le_mul (mul_le_mul hlin hcon (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (pow_nonneg hC _) (mul_nonneg (hH ctr) (pow_nonneg (Real.sqrt_nonneg _) _))))
      hLift (norm_nonneg _)
      (mul_nonneg (mul_nonneg (pow_nonneg hC _) (mul_nonneg (hH ctr)
        (pow_nonneg (Real.sqrt_nonneg _) _))) (mul_nonneg (pow_nonneg hC _) (hS sh)))
  have ht : T.card ≤ 7 := by simpa using Finset.card_le_univ T
  have hpower : (Real.sqrt Q) ^ k = Q ^ (k / 2) := by
    have hh : k = 2 * (k / 2) := by change k % 2 = 0 at he; omega
    calc
      _ = (Real.sqrt Q) ^ (2 * (k / 2)) := congrArg (fun n => (Real.sqrt Q) ^ n) hh
      _ = _ := by rw [pow_mul, Real.sq_sqrt hQ]
  have hB : 0 ≤ B := by exact mul_nonneg (hH _) (hS _)
  have hP' : (∏ i ∈ T, ‖sdSoftWordLinear w ℓ i‖) *
      (∏ i ∈ Finset.univ \ T, ‖sdSoftWordConst w z i‖) *
      ‖(l.map fun j => sdModelClosedLiftFactor w.o z ℓ j.1 j.2).prod‖ ≤
      (C ^ 7 * 4 ^ l.length) * B * Q ^ (k / 2) := by
    refine hP.trans (le_of_eq ?_)
    unfold B sdSoftNumeratorBound
    change _ = (C ^ 7 * 4 ^ l.length) *
      (((ctr ++ sdModelLiftCenter l).map H).prod *
        ((sh ++ sdModelLiftShift l).map S).prod) * Q ^ (k / 2)
    simp only [List.map_append, List.prod_append]
    have hCpow : C ^ 7 = C ^ T.card * C ^ (7 - T.card) := by
      rw [← pow_add, Nat.add_sub_of_le ht]
    rw [← hpower, show k = T.card + (sdModelLiftCenter l).length from rfl, pow_add, hCpow]
    ring
  unfold sdModelLiftedChoiceKernel sdSoftChoiceKernel
  simp only [norm_mul, norm_prod, norm_inv, norm_pow, norm_real]
  change _ * (‖Q + V‖ ^ 14)⁻¹ * _ ≤ _
  rw [Real.norm_of_nonneg hd.le, mul_right_comm,
    sdSoftRadialEnvelope, radial_length_lifted, hclen]
  refine (mul_le_mul_of_nonneg_right hP' (inv_nonneg.mpr (pow_nonneg hd.le _))).trans ?_
  change _ ≤ (C ^ 7 * 4 ^ l.length) * (B * _)
  rw [mul_assoc, ← mul_assoc (C ^ 7 * 4 ^ l.length)]
  exact mul_le_mul_of_nonneg_left (radial_power_le hQ hV₀ hV hkp)
    (mul_nonneg (mul_nonneg (pow_nonneg hC _) (by positivity)) hB)

end QED.ChainProof.SetDModel
