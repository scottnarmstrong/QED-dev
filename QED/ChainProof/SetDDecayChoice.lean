/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDecayDominated
public import QED.ChainProof.SetDDecayJoint
public import QED.ChainProof.SetDPhotonLimChoiceIntegral
import all QED.ChainProof.SetDPhotonLimChoiceProducts
import Mathlib.Algebra.BigOperators.Fin

/-! # The closed-mass dependence of one even term of the soft kernel

The closed mass occurs in the diagonal entries of the closed numerators and, linearly in its
square, in the denominator. Each even term is therefore a fixed function times the scalar
heavy-mass factor.
-/

public section

open Complex Matrix
open QED.Integration.LoopParam QED.Integration.LoopWick

namespace QED.ChainProof.SetDDecay

open QED.ChainProof.SetDWard

/-- Change the closed-loop mass of a scalar word. -/
@[expose] def withMass (w : SdSoftWord) (M : ℝ) : SdSoftWord := { w with M := M }

/-- The closed constant factor is a mass insertion in this position. -/
@[expose] def massFlag (w : SdSoftWord) : Fin 7 → Bool :=
  Fin.snoc (Fin.addCases (motive := fun _ => _) (fun _ : Fin 2 => false)
    (fun i : Fin 4 => !w.isNumDeriv i && !w.flip i)) false

/-- A mass insertion is proportional to the mass, and no other constant depends on it. -/
theorem wordConst_withMass (w : SdSoftWord) (M : ℝ) (z : Fin 8 → ℝ) (i : Fin 7) :
    sdSoftWordConst (withMass w M) z i =
      (if massFlag w i then (M : ℂ) else 1) * sdSoftWordConst (withMass w 1) z i := by
  induction i using Fin.lastCases with
  | last =>
    simp only [massFlag, sdSoftWordConst, Fin.snoc_last, Bool.false_eq_true, ite_false, one_mul]
    rfl
  | cast i =>
    simp only [massFlag, sdSoftWordConst, Fin.snoc_castSucc]
    induction i using Fin.addCases (m := 2) (n := 4) with
    | left k =>
      simp only [Fin.addCases_left, Bool.false_eq_true, ite_false, one_mul]
      rfl
    | right k =>
      simp only [Fin.addCases_right]
      have hd (t : ℝ) : (withMass w t).isNumDeriv k = w.isNumDeriv k := rfl
      have hp (t : ℝ) : (withMass w t).closedPair k = w.closedPair k := rfl
      have hs (t : ℝ) : -(withMass w t).m * sdSoftLineShift (withMass w t).o z
          (sdClosedRow (withMass w t).g k) = -w.m * sdSoftLineShift w.o z (sdClosedRow w.g k) := rfl
      have hM (t : ℝ) : (withMass w t).M = t := rfl
      have hr (t : ℝ) : (withMass w t).ρ = w.ρ := rfl
      simp only [sdSoftClosedConst, hd, hp, hs, hM, hr]
      by_cases hn : w.isNumDeriv k = true
      · simp [hn]
      have hn' : w.isNumDeriv k = false := Bool.eq_false_of_not_eq_true hn
      by_cases hf : w.flip k = true
      · have hoff : (w.closedPair k).1 ≠ (w.closedPair k).2 := fun h =>
          bne_iff_ne.mp hf (congrArg sdWeylBlock h)
        simp [hn', hf, sdSoftElectronConst, hoff]
      · have hf' : w.flip k = false := Bool.eq_false_of_not_eq_true hf
        have hsame : sdWeylBlock (w.closedPair k).1 = sdWeylBlock (w.closedPair k).2 := by
          by_contra hh
          exact hf (bne_iff_ne.mpr hh)
        simp [hn', hf', sdSoftElectronConst, sd_gamma_entry_eq_zero_of_weylBlock hsame]

/-- The insertions of a permitted choice are exactly the closed slots in the mass state. -/
theorem massFlag_prod (w : SdSoftWord) (T : Finset (Fin 7))
    (hT : ∀ i : Fin 4, sdSoftClosedIndex i ∈ T → w.isNumDeriv i = false ∧ w.flip i = true)
    (x : ℂ) :
    (∏ i ∈ Finset.univ \ T, if massFlag w i then x else 1) =
      x ^ momentMass w.j w.bump (sdSoftChoiceState w T) := by
  have hpow : x ^ momentMass w.j w.bump (sdSoftChoiceState w T) =
      (((sdMomentClosed w.j w.bump).filter
        (fun i => sdSoftChoiceState w T i == 0)).map fun _ => x).prod := by
    rw [List.map_const', List.prod_replicate, momentMass]
  have hfilter : Finset.univ.filter (fun i => i ∉ T) = Finset.univ \ T := by ext; simp
  rw [hpow]
  conv_lhs => rw [← hfilter]
  rw [Finset.prod_filter, Fin.prod_univ_castSucc, Fin.prod_univ_add (a := 2) (b := 4)]
  simp only [massFlag, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.addCases_left, Fin.addCases_right, Bool.false_eq_true, ite_false, ite_self,
    Finset.prod_const_one, one_mul, mul_one, sdMomentClosed, List.filter_filter,
    sd_prod_filter_finRange]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := hT i
  have he : (i.natAdd 2).castSucc = sdSoftClosedIndex i := rfl
  rw [he]
  by_cases hm : sdSoftClosedIndex i ∈ T
  · obtain ⟨h₁, h₂⟩ := hi hm
    simp [sdSoftChoiceState, hm, h₂]
  · by_cases hj : i = w.j <;> cases hb : w.bump <;> cases hf : w.flip i <;>
      simp [sdSoftChoiceState, SdSoftWord.isNumDeriv, hm, hj, hb, hf] <;> simp_all

/-- The mass-independent numerator of one even term. -/
@[expose] noncomputable def choiceNumerator (w : SdSoftWord) (T : Finset (Fin 7))
    (z : Fin 8 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  (∏ i ∈ T, sdSoftWordLinear w ℓ i) * ∏ i ∈ Finset.univ \ T, sdSoftWordConst (withMass w 1) z i

/-- The mass-independent part of the completed-square denominator. -/
@[expose] noncomputable def choiceBase (w : SdSoftWord) (z : Fin 8 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) : ℝ :=
  euclQuad (symanzikMatrix (sdSoftAlpha w.o) z) ℓ +
    (sdSoftRadialV w.o w.m z - w.m ^ 2 * closedWeight z)

private theorem radialV_sub (o : Bool) (m : ℝ) (z : Fin 8 → ℝ)
    (hU : symanzikU (sdSoftAlpha o) z ≠ 0) :
    sdSoftRadialV o m z - m ^ 2 * closedWeight z =
      m ^ 2 * ((coefVec (sdSoftAlpha o) z sdSoftTime) ⬝ᵥ
        (symanzikMatrix (sdSoftAlpha o) z)⁻¹ *ᵥ (coefVec (sdSoftAlpha o) z sdSoftTime)) := by
  let U := symanzikU (sdSoftAlpha o) z
  let A := symanzikMatrix (sdSoftAlpha o) z
  let B := coefVec (sdSoftAlpha o) z sdSoftTime
  have he : B ⬝ᵥ A⁻¹ *ᵥ B = (B ⬝ᵥ A.adjugate *ᵥ B) / U := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec, dotProduct_smul,
      smul_eq_mul, div_eq_inv_mul]
    rfl
  unfold sdSoftRadialV
  rw [← sd_softF_eval]
  change m ^ 2 * ((U * closedWeight z + B ⬝ᵥ A.adjugate *ᵥ B) / U) - m ^ 2 * closedWeight z =
    m ^ 2 * (B ⬝ᵥ A⁻¹ *ᵥ B)
  rw [he, add_div, mul_div_cancel_left₀ _ (show U ≠ 0 from hU)]
  ring

theorem choiceBase_nonneg (w : SdSoftWord) {z : Fin 8 → ℝ}
    (hA : (symanzikMatrix (sdSoftAlpha w.o) z).PosDef) (ℓ : Fin 3 → Fin 4 → ℝ) :
    0 ≤ choiceBase w z ℓ := by
  unfold choiceBase
  rw [radialV_sub w.o w.m z hA.det_pos.ne']
  exact add_nonneg (sd_euclQuad_nonneg_of_posDef hA ℓ)
    (mul_nonneg (sq_nonneg _) (quadratic_nonneg_loopParam hA.inv _))

private theorem choice_denominator (w : SdSoftWord) (M : ℝ) {z : Fin 8 → ℝ}
    (hA : (symanzikMatrix (sdSoftAlpha w.o) z).PosDef) (ℓ : Fin 3 → Fin 4 → ℝ) :
    euclQuad (symanzikMatrix (sdSoftAlpha w.o) z) ℓ +
      symanzikV (sdSoftAlpha w.o) (sdSoftOffset w.m) (sdSoftMass w.m M) z =
        choiceBase w z ℓ + M ^ 2 * closedWeight z := by
  unfold choiceBase
  rw [radialV_sub w.o w.m z hA.det_pos.ne', sd_softV_eq, closedWeight]
  ring

/-- The mass dependence of a permitted even term is the scalar heavy-mass factor. -/
theorem choiceKernel_withMass (w : SdSoftWord) (M : ℝ) (T : Finset (Fin 7)) (p κ : ℕ)
    (hT : ∀ i : Fin 4, sdSoftClosedIndex i ∈ T → w.isNumDeriv i = false ∧ w.flip i = true)
    (hκ : momentMass w.j w.bump (sdSoftChoiceState w T) = 2 * κ) {z : Fin 8 → ℝ}
    (hA : (symanzikMatrix (sdSoftAlpha w.o) z).PosDef) (ℓ : Fin 3 → Fin 4 → ℝ) :
    sdSoftChoiceKernel (withMass w M) T p z ℓ =
      (heavyFactor κ p (choiceBase w z ℓ) (closedWeight z) M : ℂ) * choiceNumerator w T z ℓ := by
  have hc : (∏ i ∈ Finset.univ \ T, sdSoftWordConst (withMass w M) z i) =
      (M : ℂ) ^ (2 * κ) * ∏ i ∈ Finset.univ \ T, sdSoftWordConst (withMass w 1) z i := by
    simp_rw [wordConst_withMass w M, Finset.prod_mul_distrib]
    rw [massFlag_prod w T hT, hκ]
  have hl : (∏ i ∈ T, sdSoftWordLinear (withMass w M) ℓ i) = ∏ i ∈ T, sdSoftWordLinear w ℓ i := rfl
  unfold sdSoftChoiceKernel
  rw [hc, hl]
  change _ * _ * (((euclQuad (symanzikMatrix (sdSoftAlpha w.o) z) ℓ +
    symanzikV (sdSoftAlpha w.o) (sdSoftOffset w.m) (sdSoftMass w.m M) z : ℝ) : ℂ) ^ p)⁻¹ = _
  rw [choice_denominator w M hA ℓ]
  simp only [heavyFactor, choiceNumerator, ofReal_mul, ofReal_pow, ofReal_inv]
  ring

/-- The certified envelope controls the mass-independent majorant. -/
theorem choice_majorant_le (w : SdSoftWord) (hm : 0 < w.m) (T : Finset (Fin 7)) (p κ : ℕ)
    (hEven : Even T.card) (hp : T.card / 2 ≤ p) (hκp : κ + T.card / 2 ≤ p)
    (hT : ∀ i : Fin 4, sdSoftClosedIndex i ∈ T → w.isNumDeriv i = false ∧ w.flip i = true)
    (hExtra : (Fin.last 6 ∈ T ↔ w.bump = true))
    (hκ : momentMass w.j w.bump (sdSoftChoiceState w T) = 2 * κ)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 < z i) (hA : (symanzikMatrix (sdSoftAlpha w.o) z).PosDef)
    (ℓ : Fin 3 → Fin 4 → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hconst : ∀ i, ‖sdSoftWordConst (withMass w w.m) z i‖ ≤
      C * if sdSoftShiftFlag w i then sdSoftShiftAbs w.o z (sdSoftWordRow w i) else 1)
    (hlinear : ∀ i, ‖sdSoftWordLinear w ℓ i‖ ≤
      C * (sdSoftVarianceRoot w.o z (sdSoftWordRow w i) *
        Real.sqrt (euclQuad (symanzikMatrix (sdSoftAlpha w.o) z) ℓ)))
    (hden : (sdMomentDenom w.g w.j w.bump).length = p) :
    (closedWeight z ^ κ)⁻¹ *
        ((choiceBase w z ℓ + w.m ^ 2 * closedWeight z) ^ (p - κ))⁻¹ * ‖choiceNumerator w T z ℓ‖ ≤
      ((w.m ^ (2 * κ))⁻¹ * C ^ 7) * decayEnvelope w.o w.m (sdMomentDenom w.g w.j w.bump)
        (sdMomentCenter w.g w.j w.bump (sdSoftChoiceState w T)
          (decide (0 ∈ T)) (decide (1 ∈ T)))
        (sdMomentShift w.g w.j w.bump (sdSoftChoiceState w T)) κ z ℓ := by
  let ctr := sdMomentCenter w.g w.j w.bump (sdSoftChoiceState w T)
    (decide (0 ∈ T)) (decide (1 ∈ T))
  let sh := sdMomentShift w.g w.j w.bump (sdSoftChoiceState w T)
  let Q := euclQuad (symanzikMatrix (sdSoftAlpha w.o) z) ℓ
  let D := Q + sdSoftRadialV w.o w.m z
  let N := sdSoftNumeratorBound w.o ctr sh z
  have hu : 0 < symanzikU (sdSoftAlpha w.o) z := hA.det_pos
  have hD : 0 < D := add_pos_of_nonneg_of_pos (sd_euclQuad_nonneg_of_posDef hA ℓ)
    (mul_pos (pow_pos hm _) (div_pos (sd_softFTerms_eval_pos w.o z hz) hu))
  have hDe : choiceBase w z ℓ + w.m ^ 2 * closedWeight z = D := by
    simp only [choiceBase, D, Q]
    ring
  have hW := closedWeight_pos hz
  have hk : ctr.length = T.card := sd_softChoice_center_length w T hT hExtra
  have h₀ := sd_softChoiceKernel_le (withMass w w.m) hm le_rfl T p hEven hp hT hExtra z hz hA ℓ
    hC hconst hlinear hden
  rw [choiceKernel_withMass w w.m T p κ hT hκ hA ℓ, norm_mul, norm_real] at h₀
  have hfac : ‖heavyFactor κ p (choiceBase w z ℓ) (closedWeight z) w.m‖ =
      w.m ^ (2 * κ) * (D ^ p)⁻¹ := by
    rw [heavyFactor, hDe, Real.norm_of_nonneg (by positivity)]
  have henv : sdSoftRadialEnvelope w.o w.m (sdMomentDenom w.g w.j w.bump) ctr sh z ℓ =
      N * (D ^ (p - T.card / 2))⁻¹ := by
    unfold sdSoftRadialEnvelope
    rw [hden, hk]
  have henv' : sdSoftRadialEnvelope w.o w.m ((sdMomentDenom w.g w.j w.bump).drop κ) ctr sh z ℓ =
      N * (D ^ (p - κ - T.card / 2))⁻¹ := by
    unfold sdSoftRadialEnvelope
    rw [List.length_drop, hden, hk]
  rw [hfac] at h₀
  change w.m ^ (2 * κ) * (D ^ p)⁻¹ * ‖choiceNumerator w T z ℓ‖ ≤
    C ^ 7 * sdSoftRadialEnvelope w.o w.m (sdMomentDenom w.g w.j w.bump) ctr sh z ℓ at h₀
  rw [henv] at h₀
  unfold decayEnvelope
  change _ ≤ _ * (_ * sdSoftRadialEnvelope w.o w.m ((sdMomentDenom w.g w.j w.bump).drop κ)
    ctr sh z ℓ)
  rw [henv', hDe]
  have e₁ : (D ^ (p - κ))⁻¹ = D ^ κ * (D ^ p)⁻¹ := by
    have hh : D ^ p = D ^ κ * D ^ (p - κ) := by rw [← pow_add]; congr 1; omega
    rw [hh, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hD.ne'), one_mul]
  have e₂ : (D ^ (p - κ - T.card / 2))⁻¹ = D ^ κ * (D ^ (p - T.card / 2))⁻¹ := by
    have hh : D ^ (p - T.card / 2) = D ^ κ * D ^ (p - κ - T.card / 2) := by
      rw [← pow_add]; congr 1; omega
    rw [hh, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hD.ne'), one_mul]
  rw [e₁, e₂]
  have hmp : 0 < w.m ^ (2 * κ) := pow_pos hm _
  have hh := mul_le_mul_of_nonneg_left h₀
    (show 0 ≤ (closedWeight z ^ κ)⁻¹ * (w.m ^ (2 * κ))⁻¹ * D ^ κ by positivity)
  calc
    _ = (closedWeight z ^ κ)⁻¹ * (w.m ^ (2 * κ))⁻¹ * D ^ κ *
        (w.m ^ (2 * κ) * (D ^ p)⁻¹ * ‖choiceNumerator w T z ℓ‖) := by
      field_simp
    _ ≤ _ := hh
    _ = _ := by ring

end QED.ChainProof.SetDDecay

end
