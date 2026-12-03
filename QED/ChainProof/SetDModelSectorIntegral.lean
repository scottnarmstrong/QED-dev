/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelSectorBound
public import QED.ChainProof.SetDPhotonLimSimplex
import QED.ChainProof.SetDPhotonLimParameterBound
import QED.ChainProof.SetDWardParamShiftBound
import QED.ChainProof.SetDPhotonLimPolyIdentities
import QED.ChainProof.SetDPhotonLimTree0
import QED.ChainProof.SetDPhotonLimTree1
import QED.ChainProof.SetDPhotonLimTree2
import QED.ChainProof.SetDPhotonLimTree3
import QED.ChainProof.SetDPhotonLimTree4
import QED.ChainProof.SetDPhotonLimTree5
import QED.ChainProof.SetDPhotonLimTree6
import QED.ChainProof.SetDPhotonLimTree7

/-!
# Integrable angular majorants for signed radial powers

The sector cover translates a signed bound on the generating rays to an
ordinary product of integrable negative powers on the original simplex.
-/

public section

open MeasureTheory Set
open QED.ChainProof.SetDWard
open QED.Integration.Feynman (simplexPoint simplexSet simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (mergeWeights)

namespace QED.ChainProof.SetDModel

private theorem soft_sector_choose (o : Bool) (j : Fin 8) :
    ∃ tr : SdPhotonSector 8 SdSoftLeafData,
      tr.check (sdSoftLeafCheck o (sdCertifiedSoftRay o)) (sdSoftInitialRays j) = true := by
  fin_cases j
  · exact sd_softTreeCheck0 o
  · exact sd_softTreeCheck1 o
  · exact sd_softTreeCheck2 o
  · exact sd_softTreeCheck3 o
  · exact sd_softTreeCheck4 o
  · exact sd_softTreeCheck5 o
  · exact sd_softTreeCheck6 o
  · exact sd_softTreeCheck7 o

private theorem sectorRatio_le_simplex (o : Bool) (den center shift : List (Fin 8))
    (a κ : ℝ) (b : ℕ)
    (hgood : ∀ i : Fin 38, let R := sdCertifiedSoftRay o i
      a * R.u + (b : ℝ) * R.f - (sdSoftLineOrder center R.h : ℝ) / 2 -
        (sdSoftLineOrder shift R.s : ℝ) ≤ κ * (sdSoftLineOrder den R.w : ℝ))
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 < z i) (hs : ∑ i, z i = 1)
    (pivot : Fin 8) (hp : ∀ i, z i ≤ z pivot) :
    sdModelSectorRatio o center shift a b z ≤ sdModelSectorConstant o center shift a b *
      Real.exp (κ * sdSoftRealOrder den (fun i => Real.log (z pivot / z i))) := by
  let w (i : Fin 8) := Real.log (z pivot / z i)
  have hw (i : Fin 8) : 0 ≤ w i := Real.log_nonneg ((one_le_div (hz i)).mpr (hp i))
  have hzero : w pivot = 0 := by simp [w]
  have h₈ : (8 : ℝ)⁻¹ ≤ z pivot := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hp i
    rw [hs] at hh
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    change 1 ≤ (8 : ℝ) * z pivot at hh
    linarith
  have h₁ : z pivot ≤ 1 := by
    have hh := Finset.single_le_sum (f := z) (fun i _ => (hz i).le) (Finset.mem_univ pivot)
    rwa [hs] at hh
  obtain ⟨tr, ht⟩ := soft_sector_choose o pivot
  obtain ⟨A, y, d, hcheck, hy, hsum⟩ :=
    sd_photonSector_cover _ tr (sdSoftInitialRays pivot) w hw ht
  rw [sd_softInitialRays_weight hzero] at hsum
  have hx (i : Fin 8) : z i = z pivot * Real.exp (-sdSectorWeight A y i) := by
    rw [hsum]
    dsimp only [w]
    rw [Real.exp_neg, Real.exp_log (div_pos (hz pivot) (hz i)), inv_div,
      mul_div_cancel₀ _ (hz pivot).ne']
  have hh := sdModel_sectorRatio_le o den center shift a κ b A y hy d hcheck
    (fun j => hgood (d.2.2.getD j.val 0)) z h₈ h₁ hx
  rwa [hsum] at hh

private theorem sectorConstant_nonneg (o : Bool) (center shift : List (Fin 8)) (a : ℝ) (b : ℕ) :
    0 ≤ sdModelSectorConstant o center shift a b := by
  have hc (P : SdSoftTerms) : 0 ≤ sdSoftCoeffNorm P := by
    exact List.sum_nonneg fun c hc => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
      exact abs_nonneg _
  have hU : 0 ≤ if 0 ≤ a then (8 : ℝ)⁻¹ ^ 3 else sdSoftCoeffNorm (sdSoftUTerms o) + 1 := by
    split <;> first | positivity | linarith [hc (sdSoftUTerms o)]
  unfold sdModelSectorConstant
  apply div_nonneg _ (by positivity)
  apply mul_nonneg _ (Real.rpow_nonneg hU _)
  apply mul_nonneg
  · exact List.prod_nonneg fun c hc => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      exact Real.sqrt_nonneg _
  · exact List.prod_nonneg fun c hm => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
      exact hc _

/-- A logarithmic exponent less than one on all certified rays gives an
absolutely integrable angular bound for the repeated simplex parameters. -/
theorem sdModel_integrableOn_sectorRatio {n : ℕ} (hn : 0 < n)
    (o : Bool) (c : Fin (n + 1) → Fin 8) (hc : Function.Surjective c)
    (center shift : List (Fin 8)) (a κ : ℝ) (hk₀ : 0 ≤ κ) (hk₁ : κ < 1) (b : ℕ)
    (hgood : ∀ i : Fin 38, let R := sdCertifiedSoftRay o i
      a * R.u + (b : ℝ) * R.f - (sdSoftLineOrder center R.h : ℝ) / 2 -
        (sdSoftLineOrder shift R.s : ℝ) ≤ κ * (sdSoftLineOrder (List.ofFn c) R.w : ℝ)) :
    IntegrableOn (fun x => sdModelSectorRatio o center shift a b
      (mergeWeights c (simplexPoint x))) (simplexSet n) := by
  let C := sdModelSectorConstant o center shift a b
  let F (x : Fin n → ℝ) := sdModelSectorRatio o center shift a b (mergeWeights c (simplexPoint x))
  have hC : 0 ≤ C := sectorConstant_nonneg o center shift a b
  have hme : Measurable F := by
    have hZ : Continuous (fun x : Fin n → ℝ => mergeWeights c (simplexPoint x)) := by
      refine continuous_pi fun i => ?_
      unfold mergeWeights
      exact continuous_finsetSum _ fun k _ => QED.Integration.TwoLoop.continuous_simplexPoint k
    unfold F sdModelSectorRatio
    have hP (P : SdSoftTerms) : Measurable (fun x : Fin n → ℝ =>
        sdSoftEval P (mergeWeights c (simplexPoint x))) :=
      ((sd_softEval_continuous P).comp hZ).measurable
    have hcent (L : List (Fin 8)) : Measurable (fun x : Fin n → ℝ =>
        (L.map fun i => Real.sqrt
          |sdSoftEval (sdSoftHTerms o i) (mergeWeights c (simplexPoint x))|).prod) := by
      induction L with
      | nil => exact measurable_const
      | cons i L ih =>
        exact (Real.continuous_sqrt.measurable.comp
          (continuous_abs.measurable.comp (hP _))).mul ih
    have hsh (L : List (Fin 8)) : Measurable (fun x : Fin n → ℝ =>
        (L.map fun i =>
          |sdSoftEval (sdSoftSTerms o i) (mergeWeights c (simplexPoint x))|).prod) := by
      induction L with
      | nil => exact measurable_const
      | cons i L ih => exact ((continuous_abs.measurable.comp (hP _))).mul ih
    exact (((hcent center).mul (hsh shift)).mul ((hP _).pow_const _)).div ((hP _).pow_const _)
  have hi := (QED.Integration.TwoLoop.integrableOn_prod_simplexPoint_rpow
    (Finset.univ : Finset (Fin (n + 1))) (s := κ) hk₀ hk₁).const_mul C
  refine hi.mono' hme.aestronglyMeasurable ?_
  filter_upwards [sd_simplexPoint_pos_ae hn] with x hx
  let z := simplexPoint x
  let Z := mergeWeights c z
  have hZz (i : Fin (n + 1)) : z i ≤ Z (c i) := by
    apply Finset.single_le_sum (fun k _ => (hx.2 k).le)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  have hZ (i : Fin 8) : 0 < Z i := by
    obtain ⟨k, rfl⟩ := hc i
    exact (hx.2 k).trans_le (hZz k)
  have hs : ∑ i, Z i = 1 :=
    (QED.Integration.TwoLoop.sum_mergeWeights c z).trans (simplexPoint_mem_stdSimplex hx.1).2
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 8)) Z Finset.univ_nonempty
  have hp₁ : Z p ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun i _ => (hZ i).le) (Finset.mem_univ p)
  have hpow : 0 ≤ F x := by
    unfold F sdModelSectorRatio
    apply div_nonneg _ (pow_nonneg (sd_softFTerms_eval_pos o Z hZ).le _)
    apply mul_nonneg
    · exact mul_nonneg (List.prod_nonneg fun u hu => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
        exact Real.sqrt_nonneg _) (List.prod_nonneg fun u hu => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
          exact abs_nonneg _)
    · apply Real.rpow_nonneg
      rw [← sd_softU_eval]
      exact sd_symanzikU_nonneg _ _ fun i => (hZ i).le
  rw [Real.norm_of_nonneg hpow]
  refine (sectorRatio_le_simplex o (List.ofFn c) center shift a κ b hgood Z hZ hs p
    (fun i => hp i (Finset.mem_univ i))).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC
  have hsum : sdSoftRealOrder (List.ofFn c) (fun i => Real.log (Z p / Z i)) =
      ∑ i, Real.log (Z p / Z (c i)) := by
    rw [sdSoftRealOrder, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hsum, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le)
  intro i _
  rw [Real.rpow_def_of_pos (hx.2 i), Real.exp_le_exp,
    Real.log_div (hZ p).ne' (hZ (c i)).ne']
  have hlog := Real.log_le_log (hx.2 i) (hZz i)
  have htop := Real.log_nonpos (hZ p).le hp₁
  have hle : Real.log (Z p) - Real.log (Z (c i)) ≤ -Real.log (z i) := by
    linarith only [hlog, htop]
  calc
    _ ≤ κ * (-Real.log (z i)) := mul_le_mul_of_nonneg_left hle hk₀
    _ = _ := by change _ = Real.log (z i) * -κ; ring

end QED.ChainProof.SetDModel
