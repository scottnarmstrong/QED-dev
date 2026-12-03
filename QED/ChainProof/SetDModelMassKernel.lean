/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamWordLimit
public import QED.TwoLoop.PauliZero
import QED.TwoLoop.MassScalingBasic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Rescaling the massless-photon set (d) word

A numerator derivative leaves five powers of the mass in a nine-line word.
A denominator derivative leaves seven powers in a ten-line word. In both
cases the twelve-dimensional loop dilation gives the word degree minus one.
-/

public section

open Complex Matrix MeasureTheory MvPolynomial
open QED.ChainProof.SetDWard
open QED.Integration.LoopParam
open QED.Integration.LoopWick (euclQuad wickArg)
open QED.Integration.Feynman (simplexPoint)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.TwoLoop.MassScaling (dot_smul restMomentum_smul)

namespace QED.ChainProof.SetDModel

private theorem scale_coefVec {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (z : Fin (n + 1) → ℝ) (q : Fin (n + 1) → ℝ) (m : ℝ) :
    coefVec a z (m • q) = m • coefVec a z q := by
  funext s
  simp only [coefVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem scale_paramShift {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (p : Fin (n + 1) → Fin 4 → ℝ) (x : Fin n → ℝ) (m : ℝ) :
    loopParamShift a (m • p) x = m • loopParamShift a p x := by
  have he : energyShift a (m • p) (simplexPoint x) = m • energyShift a p (simplexPoint x) := by
    unfold energyShift
    change (symanzikMatrix a (simplexPoint x))⁻¹ *ᵥ
      coefVec a (simplexPoint x) (m • fun i => p i 0) = _
    rw [scale_coefVec, mulVec_smul]
  have hs : spatialShift a (m • p) (simplexPoint x) = m • spatialShift a p (simplexPoint x) := by
    funext s c
    unfold spatialShift
    change ((symanzikMatrix a (simplexPoint x))⁻¹ *ᵥ
      coefVec a (simplexPoint x) (m • fun i => p i c.succ)) s = _
    rw [scale_coefVec, mulVec_smul]
    rfl
  funext s μ
  simp only [loopParamShift, he, hs, Pi.smul_apply]
  induction μ using Fin.cases <;> simp only [loopMomenta, Fin.cons_zero, Fin.cons_succ,
    Pi.smul_apply]

private theorem scale_symanzikV {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (p : Fin (n + 1) → Fin 4 → ℝ) (M z : Fin (n + 1) → ℝ) (m : ℝ) :
    symanzikV a (m • p) (m • M) z = m ^ 2 * symanzikV a p M z := by
  have hB : symanzikVector a (m • p) z = m • symanzikVector a p z := by
    funext s μ
    exact congrFun (scale_coefVec a z (fun i => p i μ) m) s
  simp only [symanzikV, hB, Pi.smul_apply, smul_eq_mul, dot_smul, mul_sub, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem scale_euclQuad {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ)
    (ℓ : Fin L → Fin 4 → ℝ) (m : ℝ) :
    euclQuad A (m • ℓ) = m ^ 2 * euclQuad A ℓ := by
  simp only [euclQuad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  exact Finset.sum_congr rfl fun μ _ => by ring

private theorem scale_wickArg {L : ℕ} (ℓ : Fin L → Fin 4 → ℝ) (m : ℝ)
    (j : Fin L × Fin 4) : wickArg (m • ℓ) j = (m : ℂ) * wickArg ℓ j := by
  by_cases hj : j.2 = 0 <;>
    simp only [wickArg, hj, ite_true, ite_false, Pi.smul_apply, smul_eq_mul, ofReal_mul]
  ring

private theorem scale_pvL {n d : ℕ} (hd : d + 13 = 2 * (n + 1)) {m : ℝ} (hm : 0 < m)
    (a : Fin (n + 1) → Fin 3 → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M : Fin (n + 1) → ℝ) (P Q : MvPolynomial (Fin 3 × Fin 4) ℂ)
    (hP : ∀ z, eval (fun j => (m : ℂ) * z j) P = (m : ℂ) ^ d * eval z Q) :
    pvL a (m • p) (m • M) P = (m : ℂ)⁻¹ * pvL a p M Q := by
  let k := euclNumeratorKernelLoopParam a (m • p) (m • M) P 0
  let f := euclNumeratorKernelLoopParam a p M Q 0
  have hmC : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have hk (x : Fin n → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
      k x (m • ℓ) = ((m : ℂ) ^ 13)⁻¹ * f x ℓ := by
    have harg (j : Fin 3 × Fin 4) :
        wickArg (m • ℓ) j - (loopParamShift a (m • p) x j.1 j.2 : ℂ) =
        (m : ℂ) * (wickArg ℓ j - (loopParamShift a p x j.1 j.2 : ℂ)) := by
      simp only [scale_wickArg, scale_paramShift, Pi.smul_apply, smul_eq_mul, ofReal_mul, mul_sub]
    simp only [k, f, euclNumeratorKernelLoopParam, harg, hP, ofReal_zero, zero_mul,
      sub_zero, scale_euclQuad, scale_symanzikV, ofReal_mul, ofReal_pow, ← mul_add, mul_pow]
    rw [← pow_mul, ← hd, pow_add, mul_inv, mul_inv]
    field_simp
  have hint (x : Fin n → ℝ) : ∫ ℓ, k x ℓ = (m : ℂ)⁻¹ * ∫ ℓ, f x ℓ := by
    have hh := Measure.integral_comp_smul_of_nonneg
      (volume : Measure (Fin 3 → Fin 4 → ℝ)) (k x) m (hR := hm.le)
    simp only [Module.finrank_pi_fintype, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, smul_eq_mul] at hh
    norm_num at hh
    simp only [hk, integral_const_mul] at hh
    apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 12 hmC))
    rw [← hh]
    rw [show (13 : ℕ) = 12 + 1 by decide, pow_add, pow_one, mul_inv, mul_assoc]
  change (n.factorial : ℂ) * (∫ x in QED.Integration.Feynman.simplexSet n, I ^ 3 * ∫ ℓ, k x ℓ) =
    (m : ℂ)⁻¹ * ((n.factorial : ℂ) *
      ∫ x in QED.Integration.Feynman.simplexSet n, I ^ 3 * ∫ ℓ, f x ℓ)
  simp_rw [hint]
  simp_rw [mul_left_comm (I ^ 3), integral_const_mul]
  ring

private theorem eval_scale_electron (m : ℝ) (q : Fin 4 → ℂ) (r s : Fin 4) :
    eval (fun μ => (m : ℂ) * q μ) (sdElectronPoly m r s) =
      (m : ℂ) * eval q (sdElectronPoly 1 r s) := by
  simp only [sdElectronPoly, map_sub, eval_C, map_sum, map_mul, eval_X, ofReal_one,
    mul_sub, Finset.mul_sum]
  congr 1
  · split_ifs <;> simp
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem eval_scale_dot (m : ℝ) (q : Fin 4 → ℂ) (v : Fin 4 → ℝ) :
    eval (fun μ => (m : ℂ) * q μ) (sdDotPoly v) =
      (m : ℂ) * eval q (sdDotPoly v) := by
  simp only [sdDotPoly, map_sum, map_mul, eval_C, eval_X, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem eval_scale_word_factor (m : ℝ) (v : Fin 4 → ℝ) (g : Fin 3) (bump : Bool)
    (j : Fin 4) (rs : Fin 9 → Fin 4 × Fin 4) (i : Fin 9) (q : Fin 4 → ℂ) :
    eval (fun μ => (m : ℂ) * q μ) (sdParamWordPoly m m v false g (some bump) j rs i) =
      (m : ℂ) ^ sdParamWordDegree false g (some bump) j i *
        eval q (sdParamWordPoly 1 1 v false g (some bump) j rs i) := by
  refine Fin.addCases (m := 5) (n := 4) ?_ ?_ i
  · intro j
    simp only [sdParamWordPoly, sdParamWordDegree, Fin.addCases_left]
    fin_cases j <;> simp [eval_scale_electron]
  · intro i
    by_cases h : i = j
    · subst i
      cases bump <;>
        simp [sdParamWordPoly, sdParamWordDegree, sdParamSlotPoly, sdParamSlotDegree,
          sdUnchangedSlotPoly, sdParamMask, eval_scale_electron, eval_scale_dot, pow_two]
      ring
    · simp [sdParamWordPoly, sdParamWordDegree, sdParamSlotPoly, sdParamSlotDegree,
        sdUnchangedSlotPoly, sdParamMask, h, eval_scale_electron]

private theorem eval_scale_word_product {n : ℕ} (a : Fin n → Fin 3 → ℝ)
    (p : Fin n → Fin 4 → ℝ) (P Q : Fin n → MvPolynomial (Fin 4) ℂ)
    (K : ℂ) (d : Fin n → ℕ) (m : ℝ)
    (hfactor : ∀ i q, eval (fun μ => (m : ℂ) * q μ) (P i) =
      (m : ℂ) ^ d i * eval q (Q i)) (z : Fin 3 × Fin 4 → ℂ) :
    eval (fun j => (m : ℂ) * z j) (sdProductPoly a (m • p) P K) =
      (m : ℂ) ^ (∑ i, d i) * eval z (sdProductPoly a p Q K) := by
  have hline (i : Fin n) :
      sdComplexLine a (m • p) (fun j => (m : ℂ) * z j) i =
        fun μ => (m : ℂ) * sdComplexLine a p z i μ := by
    funext μ
    simp only [sdComplexLine, Pi.smul_apply, smul_eq_mul, ofReal_mul, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [sd_productPoly_eval, hline, hfactor, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

private theorem scale_offsets (m : ℝ) (g : Fin 3) :
    sdParamOffsets g (restMomentum m) 0 = m • sdParamOffsets g (restMomentum 1) 0 := by
  have he : restMomentum m = m • restMomentum 1 := by
    simpa only [mul_one] using restMomentum_smul m 1
  funext i
  refine Fin.addCases (m := 5) (n := 4) ?_ ?_ i
  · intro j
    simp only [sdParamOffsets, Pi.smul_apply, Fin.addCases_left]
    fin_cases j <;> simp [he]
  · intro j
    simp [sdParamOffsets]

private theorem scale_masses (m : ℝ) : sdParamMasses 0 m m = m • sdParamMasses 0 1 1 := by
  funext i
  fin_cases i <;> simp [sdParamMasses]

private theorem repeat_smul {E : Type*} [SMul ℝ E] (m : ℝ) (p : Fin 9 → E) (j : Fin 4) :
    sdParamRepeat (m • p) j = m • sdParamRepeat p j := by
  funext i
  induction i using Fin.lastCases <;>
    simp only [sdParamRepeat, Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply]

private theorem word_degree_num :
    ∀ (g : Fin 3) (j : Fin 4), ∑ i, sdParamWordDegree false g (some false) j i = 5 := by
  decide +kernel

private theorem word_degree_den :
    ∀ (g : Fin 3) (j : Fin 4), ∑ i, sdParamWordDegree false g (some true) j i = 7 := by
  decide +kernel

/-- At fixed charge the differentiated massless-photon word has mass degree minus one. -/
theorem sdModel_physicalWord_scale {m : ℝ} (hm : 0 < m)
    (o : Bool) (g : Fin 3) (v : Fin 4 → ℝ) (bump : Bool) (j : Fin 4)
    (rs : Fin 9 → Fin 4 × Fin 4) (K : ℂ) :
    sdParamWordValue o g 0 m m (restMomentum m) 0 v false (some bump) j rs K =
      (m : ℂ)⁻¹ * sdParamWordValue o g 0 1 1 (restMomentum 1) 0 v false (some bump) j rs K := by
  let a := sdParamAlpha o g
  let p := sdParamOffsets g (restMomentum 1) 0
  let B := sdParamMasses 0 1 1
  let P (t : ℝ) := sdParamWordPoly t t v false g (some bump) j rs
  let d := sdParamWordDegree false g (some bump) j
  have hP (i q) := eval_scale_word_factor m v g bump j rs i q
  cases bump with
  | false =>
    simp only [sdParamWordValue, Bool.false_eq_true, Option.some.injEq, ↓reduceIte]
    conv_lhs => rw [scale_offsets m, scale_masses m]
    apply scale_pvL (n := 8) (d := 5) (by decide) hm
    intro z
    have h := eval_scale_word_product a p (P m) (P 1) K d m hP z
    have hd : (∑ i, d i) = 5 := word_degree_num g j
    rwa [hd] at h
  | true =>
    simp only [sdParamWordValue, ↓reduceIte]
    conv_lhs => rw [scale_offsets m, scale_masses m]
    simp only [repeat_smul]
    apply scale_pvL (n := 9) (d := 7) (by decide) hm
    intro z
    let P' (t : ℝ) : Fin 10 → MvPolynomial (Fin 4) ℂ := Fin.snoc (P t) 1
    let d' : Fin 10 → ℕ := Fin.snoc d 0
    have hP' (i : Fin 10) (q : Fin 4 → ℂ) :
        eval (fun μ => (m : ℂ) * q μ) (P' m i) = (m : ℂ) ^ d' i * eval q (P' 1 i) := by
      induction i using Fin.lastCases with
      | last => simp only [P', d', Fin.snoc_last, map_one, pow_zero, mul_one]
      | cast i => simpa only [P', d', Fin.snoc_castSucc] using hP i q
    have h := eval_scale_word_product (sdParamRepeat a j) (sdParamRepeat p j)
      (P' m) (P' 1) K d' m hP' z
    have hd : (∑ i, d' i) = 7 := by
      rw [Fin.sum_univ_castSucc]
      simp only [d', Fin.snoc_last, Fin.snoc_castSucc, add_zero]
      exact word_degree_den g j
    rwa [hd] at h

end QED.ChainProof.SetDModel
