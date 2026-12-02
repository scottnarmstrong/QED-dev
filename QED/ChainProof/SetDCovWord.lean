/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamWardExpansion
public import QED.TwoLoop.LimitCovarianceLorentz
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! # Spin covariance of the contracted light-by-light numerator word -/

public section

open Complex Matrix
open QED.ChainProof.SetDNest
open QED.ChainProof.SetDWard
open QED.TwoLoop.LimitCovariance
open QED.Dirac (gamma)

namespace QED.ChainProof.SetDCov

variable {L : Matrix (Fin 4) (Fin 4) ℝ} {S T : SetDSpinMatrix}

private theorem metric_diagonal_cov (i j : Fin 4) :
    Minkowski.metric i j = if i = j then Minkowski.metric i i else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Minkowski.metric]

private theorem photon_metric_contract (hS : IsSpinLift L S T) (a b : Fin 4) :
    ∑ i, (Minkowski.metric i i : ℂ) * (L i a : ℂ) * (L i b : ℂ) =
      if a = b then (Minkowski.metric a a : ℂ) else 0 := by
  have hr : ∑ i, Minkowski.metric i i * L i a * L i b = Minkowski.metric a b := by
    rw [← hS.lorentz_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he (j : Fin 4) : L i a * L j b * Minkowski.metric i j =
        if j = i then L i a * L i b * Minkowski.metric i i else 0 := by
      by_cases hj : j = i
      · simp only [hj, ↓reduceIte]
      · rw [metric_diagonal_cov i j, ite_eq_right (Ne.symm hj), mul_zero, ite_eq_right hj]
    rw [Finset.sum_congr rfl fun j _ => he j]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hc : ∑ i, (Minkowski.metric i i : ℂ) * (L i a : ℂ) * (L i b : ℂ) =
      (Minkowski.metric a b : ℂ) := by exact_mod_cast hr
  rw [hc, metric_diagonal_cov a b]
  split <;> simp only [ofReal_zero]

private theorem product_metric_contract (hS : IsSpinLift L S T) (a b : Fin 3 → Fin 4) :
    (∑ u : Fin 3 → Fin 4, ∏ i,
      (Minkowski.metric (u i) (u i) : ℂ) * (L (u i) (a i) : ℂ) * (L (u i) (b i) : ℂ)) =
        if a = b then ∏ i, (Minkowski.metric (a i) (a i) : ℂ) else 0 := by
  have he := (Fintype.prod_sum (fun (i : Fin 3) (j : Fin 4) =>
    (Minkowski.metric j j : ℂ) * (L j (a i) : ℂ) * (L j (b i) : ℂ))).symm
  rw [he]
  simp only [photon_metric_contract hS]
  by_cases hab : a = b
  · subst b
    simp
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! h
      exact hab (funext h)
    rw [ite_eq_right hab]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem multilinear_gamma (hS : IsSpinLift L S T)
    (f : MultilinearMap ℂ (fun _ : Fin 3 => SetDSpinMatrix) SetDSpinMatrix) (u : Fin 3 → Fin 4) :
    f (fun i => S * gamma (u i) * T) =
      ∑ a : Fin 3 → Fin 4, (∏ i, (L (u i) (a i) : ℂ)) • f (fun i => gamma (a i)) := by
  simp only [hS.mul_gamma_mul, MultilinearMap.map_sum, MultilinearMap.map_smul_univ]

private theorem multilinear_scalar_gamma (hS : IsSpinLift L S T)
    (f : MultilinearMap ℂ (fun _ : Fin 3 => SetDSpinMatrix) ℂ) (u : Fin 3 → Fin 4) :
    f (fun i => S * gamma (u i) * T) =
      ∑ a : Fin 3 → Fin 4, (∏ i, (L (u i) (a i) : ℂ)) * f (fun i => gamma (a i)) := by
  simp only [hS.mul_gamma_mul, MultilinearMap.map_sum, MultilinearMap.map_smul_univ, smul_eq_mul]

private theorem weighted_contract {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module ℂ V] (w : ι → ℂ) (c : ι → ι → ℂ)
    (F : ι → V) (G : ι → ℂ)
    (h : ∀ a b, ∑ u, w u * c u b * c u a = if b = a then w b else 0) :
    (∑ u, w u • ((∑ b, c u b * G b) • (∑ a, c u a • F a))) =
      ∑ u, w u • (G u • F u) := by
  calc
    _ = ∑ u, ∑ b, ∑ a, ((w u * c u b * c u a) * G b) • F a := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_smul]
      simp only [Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      congr 1
      ring
    _ = ∑ a, ∑ b, ∑ u, ((w u * c u b * c u a) * G b) • F a := sum3_rev _
    _ = ∑ a, ∑ b, (if b = a then w b else 0) • (G b • F a) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_smul, ← Finset.sum_mul, h, smul_smul]
    _ = _ := by
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem weighted_gamma_contract (hS : IsSpinLift L S T)
    (f : MultilinearMap ℂ (fun _ : Fin 3 => SetDSpinMatrix) SetDSpinMatrix)
    (g : MultilinearMap ℂ (fun _ : Fin 3 => SetDSpinMatrix) ℂ) :
    (∑ u : Fin 3 → Fin 4, (∏ i, (Minkowski.metric (u i) (u i) : ℂ)) •
      (g (fun i => S * gamma (u i) * T) • f (fun i => S * gamma (u i) * T))) =
      ∑ u : Fin 3 → Fin 4, (∏ i, (Minkowski.metric (u i) (u i) : ℂ)) •
        (g (fun i => gamma (u i)) • f (fun i => gamma (u i))) := by
  simp only [multilinear_gamma hS, multilinear_scalar_gamma hS]
  apply weighted_contract
  intro a b
  rw [← product_metric_contract hS]
  exact Finset.sum_congr rfl fun u _ => by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]

private theorem fin3_ne01 : (0 : Fin 3) ≠ 1 := by decide
private theorem fin3_ne02 : (0 : Fin 3) ≠ 2 := by decide
private theorem fin3_ne12 : (1 : Fin 3) ≠ 2 := by decide

private noncomputable def openWord (A B : SetDSpinMatrix) :
    MultilinearMap ℂ (fun _ : Fin 3 => SetDSpinMatrix) SetDSpinMatrix where
  toFun G := G 0 * A * G 1 * B * G 2
  map_update_add' G i x y := by
    fin_cases i <;>
      simp only [Fin.reduceFinMk, Function.update_self, Function.update_of_ne fin3_ne01,
      Function.update_of_ne fin3_ne02,
      Function.update_of_ne (Ne.symm fin3_ne01),
      Function.update_of_ne fin3_ne12,
      Function.update_of_ne (Ne.symm fin3_ne02),
      Function.update_of_ne (Ne.symm fin3_ne12)] <;>
      simp only [Matrix.mul_add, Matrix.add_mul]
  map_update_smul' G i c x := by
    fin_cases i <;>
      simp only [Fin.reduceFinMk, Function.update_self, Function.update_of_ne fin3_ne01,
      Function.update_of_ne fin3_ne02,
      Function.update_of_ne (Ne.symm fin3_ne01),
      Function.update_of_ne fin3_ne12,
      Function.update_of_ne (Ne.symm fin3_ne02),
      Function.update_of_ne (Ne.symm fin3_ne12)] <;>
      simp only [Matrix.mul_smul, Matrix.smul_mul]

private noncomputable def closedWord (o : Bool) (g : Fin 3) (N : Fin 4 → SetDSpinMatrix)
    (J : SetDSpinMatrix) : MultilinearMap ℂ (fun _ : Fin 3 => SetDSpinMatrix) ℂ where
  toFun G := sdSlotTrace
    (sdSlotGammas (G (if o then 1 else 0)) (G (if o then 0 else 1)) (G 2) J g) N
  map_update_add' G i x y := by
    cases o <;> fin_cases g <;> fin_cases i <;>
      simp only [sdSlotTrace, sdSlotGammas, Bool.false_eq_true, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons,
        Fin.reduceFinMk, Function.update_self,
        Function.update_of_ne fin3_ne01,
        Function.update_of_ne fin3_ne02,
        Function.update_of_ne (Ne.symm fin3_ne01),
        Function.update_of_ne fin3_ne12,
        Function.update_of_ne (Ne.symm fin3_ne02),
        Function.update_of_ne (Ne.symm fin3_ne12)] <;>
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  map_update_smul' G i c x := by
    cases o <;> fin_cases g <;> fin_cases i <;>
      simp only [sdSlotTrace, sdSlotGammas, Bool.false_eq_true, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons,
        Fin.reduceFinMk, Function.update_self,
        Function.update_of_ne fin3_ne01,
        Function.update_of_ne fin3_ne02,
        Function.update_of_ne (Ne.symm fin3_ne01),
        Function.update_of_ne fin3_ne12,
        Function.update_of_ne (Ne.symm fin3_ne02),
        Function.update_of_ne (Ne.symm fin3_ne12)] <;>
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private theorem closedWord_current_sum {ι : Type*} [Fintype ι] (o : Bool) (g : Fin 3)
    (N : Fin 4 → SetDSpinMatrix) (G : Fin 3 → SetDSpinMatrix) (c : ι → ℂ) (J : ι → SetDSpinMatrix) :
    closedWord o g N (∑ i, c i • J i) G = ∑ i, c i * closedWord o g N (J i) G := by
  change sdSlotTrace (sdSlotGammas _ _ _ (∑ i, c i • J i) g) N =
    ∑ i, c i * sdSlotTrace (sdSlotGammas _ _ _ (J i) g) N
  fin_cases g <;>
    simp only [sdSlotTrace, sdSlotGammas,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons,
      Fin.reduceFinMk, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

/-- The photon metrics contract the paired gamma indices after conjugation of the spin word. -/
private theorem contracted_gamma_word (hS : IsSpinLift L S T) (o : Bool) (g : Fin 3)
    (A B : SetDSpinMatrix) (N : Fin 4 → SetDSpinMatrix) (μ : Fin 4) :
    (∑ u : Fin 3 → Fin 4, (∏ i, (Minkowski.metric (u i) (u i) : ℂ)) •
      (closedWord o g N (S * gamma μ * T) (fun i => S * gamma (u i) * T) •
        openWord A B (fun i => S * gamma (u i) * T))) =
      ∑ a, (L μ a : ℂ) • ∑ u : Fin 3 → Fin 4,
        (∏ i, (Minkowski.metric (u i) (u i) : ℂ)) •
          (closedWord o g N (gamma a) (fun i => gamma (u i)) •
            openWord A B (fun i => gamma (u i))) := by
  simp only [hS.mul_gamma_mul μ, closedWord_current_sum, Finset.sum_smul,
    Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [← smul_comm (L μ a : ℂ), ← Finset.smul_sum]
  rw [weighted_gamma_contract hS]

/-- The open word times the closed trace, with all three paired photon indices contracted. -/
@[expose] noncomputable def sdCovContractedWord (o : Bool) (g : Fin 3)
    (A B : SetDSpinMatrix) (N : Fin 4 → SetDSpinMatrix) (μ : Fin 4) : SetDSpinMatrix :=
  ∑ u : Fin 3 → Fin 4, (∏ i, (Minkowski.metric (u i) (u i) : ℂ)) •
    (sdSlotTrace (sdParamGammas o g u (gamma μ)) N •
      (gamma (u 0) * A * gamma (u 1) * B * gamma (u 2)))

private theorem sdCov_trace_conj (hS : IsSpinLift L S T) (X : SetDSpinMatrix) :
    (S * X * T).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hS.mul_eq_one', Matrix.one_mul]

private theorem sdCov_slotGammas_conj (o : Bool) (g : Fin 3)
    (G : Fin 3 → SetDSpinMatrix) (J : SetDSpinMatrix) (i : Fin 4) :
    S * (sdSlotGammas (G (if o then 1 else 0)) (G (if o then 0 else 1)) (G 2) J g i) * T =
      sdSlotGammas (S * G (if o then 1 else 0) * T) (S * G (if o then 0 else 1) * T)
        (S * G 2 * T) (S * J * T) g i := by
  fin_cases g <;> fin_cases i <;> rfl

/-- Spin conjugation with a transformed internal numerator gives the vector action on the
external gamma index. -/
theorem sdCovContractedWord_map (hS : IsSpinLift L S T) (o : Bool) (g : Fin 3)
    (A B : SetDSpinMatrix) (N : Fin 4 → SetDSpinMatrix) (μ : Fin 4) :
    S * sdCovContractedWord o g A B N μ * T =
      ∑ a, (L μ a : ℂ) • sdCovContractedWord o g (S * A * T) (S * B * T)
        (fun i => S * N i * T) a := by
  let G (u : Fin 3 → Fin 4) := fun i => S * gamma (u i) * T
  have hc (u : Fin 3 → Fin 4) :
      sdSlotTrace (sdParamGammas o g u (gamma μ)) N =
        closedWord o g (fun i => S * N i * T) (S * gamma μ * T) (G u) := by
    change sdSlotTrace (sdParamGammas o g u (gamma μ)) N =
      sdSlotTrace (sdSlotGammas _ _ _ _ g) (fun i => S * N i * T)
    unfold sdParamGammas
    have he (i : Fin 4) := sdCov_slotGammas_conj (S := S) (T := T) o g
      (fun i => gamma (u i)) (gamma μ) i
    dsimp only [G]
    unfold sdSlotTrace
    rw [← he 0, ← he 1, ← he 2, ← he 3]
    simp only [← hS.mul_mul_mul]
    exact (sdCov_trace_conj hS _).symm
  unfold sdCovContractedWord
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hc]
  simp only [hS.mul_mul_mul]
  exact contracted_gamma_word hS o g (S * A * T) (S * B * T) (fun i => S * N i * T) μ

private theorem slotTrace_update_sum {ι : Type*} [Fintype ι]
    (H N : Fin 4 → SetDSpinMatrix) (j : Fin 4) (c : ι → ℂ) (V : ι → SetDSpinMatrix) :
    sdSlotTrace H (Function.update N j (∑ i, c i • V i)) =
      ∑ i, c i * sdSlotTrace H (Function.update N j (V i)) := by
  fin_cases j <;>
    simp only [sdSlotTrace, Fin.reduceFinMk, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2),
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

/-- The differentiated slot is linear in its inserted numerator. -/
theorem sdCovContractedWord_update_sum {ι : Type*} [Fintype ι]
    (o : Bool) (g : Fin 3) (A B : SetDSpinMatrix) (N : Fin 4 → SetDSpinMatrix) (μ j : Fin 4)
    (c : ι → ℂ) (V : ι → SetDSpinMatrix) :
    sdCovContractedWord o g A B (Function.update N j (∑ i, c i • V i)) μ =
      ∑ i, c i • sdCovContractedWord o g A B (Function.update N j (V i)) μ := by
  unfold sdCovContractedWord
  simp only [slotTrace_update_sum, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => smul_comm _ _ _

end QED.ChainProof.SetDCov

end
