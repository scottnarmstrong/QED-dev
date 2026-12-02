/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimChoiceProducts

/-! # Pointwise centered and shifted numerator estimates -/

public section

open Complex Matrix
open QED.Integration.LoopParam QED.Integration.LoopWick

namespace QED.ChainProof.SetDWard

private theorem sd_norm_gamma_le (μ r s : Fin 4) : ‖Dirac.gamma μ r s‖ ≤ 1 := by
  fin_cases μ <;> fin_cases r <;> fin_cases s <;>
    norm_num [Dirac.gamma, norm_I, norm_neg]

private theorem sd_norm_softElectronConst_le (m₀ t : ℝ) (r s : Fin 4) :
    ‖sdSoftElectronConst m₀ t r s‖ ≤ |m₀| + |t| := by
  unfold sdSoftElectronConst
  apply (norm_add_le _ _).trans
  apply add_le_add
  · split <;> simp
  · rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (sd_norm_gamma_le _ _ _) (abs_nonneg _)).trans_eq (mul_one _)

private theorem sd_norm_softElectronConst_same (m₀ t : ℝ) {r s : Fin 4}
    (h : sdWeylBlock r = sdWeylBlock s) :
    ‖sdSoftElectronConst m₀ t r s‖ ≤ |m₀| := by
  simp only [sdSoftElectronConst, sd_gamma_entry_eq_zero_of_weylBlock h, mul_zero, add_zero]
  split <;> simp

private theorem sd_norm_softElectronConst_other (m₀ t : ℝ) {r s : Fin 4}
    (h : sdWeylBlock r ≠ sdWeylBlock s) :
    ‖sdSoftElectronConst m₀ t r s‖ ≤ |t| := by
  have hrs : r ≠ s := fun hr => h (congrArg sdWeylBlock hr)
  simp only [sdSoftElectronConst, ite_eq_right hrs, zero_add, norm_mul, norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (sd_norm_gamma_le _ _ _) (abs_nonneg _)).trans_eq (mul_one _)

private theorem sd_norm_softElectronLinear_four {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.PosDef) (a : Fin 3 → ℝ) (r s : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) :
    ‖sdSoftElectronLinear a r s ℓ‖ ≤
      4 * (Real.sqrt (a ⬝ᵥ A⁻¹ *ᵥ a) * Real.sqrt (euclQuad A ℓ)) := by
  refine (sd_norm_softElectronLinear_le hA a r s ℓ).trans
    (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  calc
    _ ≤ ∑ _ : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun μ _ => by
      have hη : ‖(Minkowski.metric μ μ : ℂ)‖ = 1 := by
        fin_cases μ <;> norm_num [Minkowski.metric]
      rw [norm_mul, hη, one_mul]
      exact sd_norm_gamma_le _ _ _
    _ = _ := by norm_num

/-- Each row variance factor expressed as the square root of the polynomial quotient. -/
@[expose] noncomputable def sdSoftVarianceRoot (o : Bool) (z : Fin 8 → ℝ) (i : Fin 8) : ℝ :=
  Real.sqrt (|sdSoftEval (sdSoftHTerms o i) z| / symanzikU (sdSoftAlpha o) z)

/-- The absolute value of the time shift in units of external mass. -/
@[expose] noncomputable def sdSoftShiftAbs (o : Bool) (z : Fin 8 → ℝ) (i : Fin 8) : ℝ :=
  |sdSoftEval (sdSoftSTerms o i) z| / symanzikU (sdSoftAlpha o) z

theorem sd_softVarianceRoot_eq (o : Bool) (z : Fin 8 → ℝ)
    (hA : (symanzikMatrix (sdSoftAlpha o) z).PosDef) (i : Fin 8) :
    sdSoftVarianceRoot o z i =
      Real.sqrt (sdSoftAlpha o i ⬝ᵥ (symanzikMatrix (sdSoftAlpha o) z)⁻¹ *ᵥ sdSoftAlpha o i) := by
  have hnon := quadratic_nonneg_loopParam hA.inv (sdSoftAlpha o i)
  rw [sd_soft_variance_eq] at hnon ⊢
  have hU : 0 < symanzikU (sdSoftAlpha o) z := hA.det_pos
  have hH : 0 ≤ sdSoftEval (sdSoftHTerms o i) z := by
    exact (div_le_div_iff_of_pos_right hU).mp (by simpa using hnon)
  rw [sdSoftVarianceRoot, abs_of_nonneg hH]

theorem sd_softShiftAbs_eq (o : Bool) (z : Fin 8 → ℝ)
    (hU : 0 < symanzikU (sdSoftAlpha o) z) (i : Fin 8) :
    sdSoftShiftAbs o z i = |sdSoftLineShift o z i| := by
  rw [sdSoftShiftAbs, sd_softLineShift_eq, abs_div, abs_of_nonneg hU.le]

private theorem sd_openConst_exists_bound (w : SdSoftWord) :
    ∃ B, 0 ≤ B ∧ ∀ z : Fin 8 → ℝ, (∀ i, 0 ≤ z i) →
      symanzikU (sdSoftAlpha w.o) z ≠ 0 → ∀ i, ‖sdSoftOpenConst w z i‖ ≤ B := by
  classical
  have hs (i : Fin 2) := sd_softLineShift_bounded w.o (sdSoftOpenRow i)
  choose C hC hc using hs
  let B := ∑ i, C i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hC i
  refine ⟨|w.m| * (2 + B), mul_nonneg (abs_nonneg _) (by positivity), ?_⟩
  intro z hz hdet i
  have hs' := hc i z hz hdet
  have hi : C i ≤ B := Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ _)
  have ht := (abs_sub _ _).trans (add_le_add_right (hs'.trans hi) |(1 : ℝ)|)
  unfold sdSoftOpenConst
  refine (sd_norm_softElectronConst_le _ _ _ _).trans ?_
  rw [abs_mul]
  have h1 : |(1 : ℝ) - sdSoftLineShift w.o z (sdSoftOpenRow i)| ≤ 1 + B := by
    simpa only [abs_one] using ht
  calc
    _ ≤ |w.m| + |w.m| * (1 + B) :=
      add_le_add_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) _
    _ = _ := by ring

/-- One uniform (C) bounds all affine factors, retaining the exact
row-variance and closed-shift powers needed for integrability. -/
theorem sd_softWord_factor_bounds (w : SdSoftWord) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : Fin 8 → ℝ), (∀ i, 0 ≤ z i) →
      (symanzikMatrix (sdSoftAlpha w.o) z).PosDef → ∀ ℓ : Fin 3 → Fin 4 → ℝ,
      (∀ i, ‖sdSoftWordConst w z i‖ ≤
        C * (if sdSoftShiftFlag w i then sdSoftShiftAbs w.o z (sdSoftWordRow w i) else 1)) ∧
      (∀ i, ‖sdSoftWordLinear w ℓ i‖ ≤
        C * (sdSoftVarianceRoot w.o z (sdSoftWordRow w i) *
          Real.sqrt (euclQuad (symanzikMatrix (sdSoftAlpha w.o) z) ℓ))) := by
  obtain ⟨B, hB, hconst⟩ := sd_openConst_exists_bound w
  let C := 4 + B + |w.M| + |w.m|
  have hC : 1 ≤ C := by dsimp only [C]; linarith [abs_nonneg w.M, abs_nonneg w.m]
  have h4 : 4 ≤ C := by dsimp only [C]; linarith [abs_nonneg w.M, abs_nonneg w.m]
  have hBC : B ≤ C := by dsimp only [C]; linarith [abs_nonneg w.M, abs_nonneg w.m]
  have hMC : |w.M| ≤ C := by dsimp only [C]; linarith [abs_nonneg w.m]
  have hmC : |w.m| ≤ C := by dsimp only [C]; linarith [abs_nonneg w.M]
  refine ⟨C, hC, fun z hz hA ℓ => ⟨?_, ?_⟩⟩
  have hu : 0 < symanzikU (sdSoftAlpha w.o) z := hA.det_pos
  · intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [sdSoftWordConst, sdSoftShiftFlag, Fin.snoc_last, Bool.false_eq_true,
        ite_false, mul_one]
      cases w.bump
      · simpa using hC
      · simpa using (show 0 ≤ C from (by norm_num : (0 : ℝ) ≤ 1).trans hC)
    | cast i =>
      simp only [sdSoftWordConst, sdSoftShiftFlag, sdSoftWordRow, Fin.snoc_castSucc]
      induction i using Fin.addCases (m := 2) (n := 4) with
      | left k =>
        simp only [Fin.addCases_left, Bool.false_eq_true, ite_false, mul_one]
        exact (hconst z hz hu.ne' k).trans hBC
      | right k =>
        simp only [Fin.addCases_right, sdSoftClosedConst]
        by_cases hn : w.isNumDeriv k = true
        · simp only [hn, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true,
            mul_one, norm_neg]
          exact (sd_norm_gamma_le _ _ _).trans hC
        · have hn' : w.isNumDeriv k = false := Bool.eq_false_of_not_eq_true hn
          simp only [hn', Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and]
          by_cases hf : w.flip k = true
          · have hoff : sdWeylBlock (w.closedPair k).1 ≠ sdWeylBlock (w.closedPair k).2 :=
              bne_iff_ne.mp hf
            simp only [hf, ↓reduceIte, sd_softShiftAbs_eq w.o z hu]
            refine (sd_norm_softElectronConst_other _ _ hoff).trans ?_
            rw [abs_mul, abs_neg]
            exact mul_le_mul_of_nonneg_right hmC (abs_nonneg _)
          · have hf' : w.flip k = false := Bool.eq_false_of_not_eq_true hf
            have hsame : sdWeylBlock (w.closedPair k).1 = sdWeylBlock (w.closedPair k).2 := by
              by_contra hc
              exact hf (bne_iff_ne.mpr hc)
            simp only [hf', Bool.false_eq_true, ite_false, mul_one]
            exact (sd_norm_softElectronConst_same _ _ hsame).trans hMC
  · have hbnd (i : Fin 8) (r s : Fin 4) :=
      (sd_norm_softElectronLinear_four hA (sdSoftAlpha w.o i) r s ℓ).trans
        (mul_le_mul_of_nonneg_right h4 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [sdSoftWordLinear, sdSoftWordRow, Fin.snoc_last, sd_softVarianceRoot_eq w.o z hA]
      cases w.bump
      · simp only [Bool.false_eq_true, ite_false, norm_zero]
        positivity
      · simp only [↓reduceIte, norm_mul, norm_neg, Complex.norm_ofNat]
        refine (mul_le_mul_of_nonneg_left (sd_norm_wickLine_le hA _ ℓ _) (by norm_num)).trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    | cast i =>
      simp only [sdSoftWordLinear, sdSoftWordRow, Fin.snoc_castSucc]
      induction i using Fin.addCases (m := 2) (n := 4) with
      | left k =>
        simp only [Fin.addCases_left, sdSoftOpenLinear, sd_softVarianceRoot_eq w.o z hA]
        exact hbnd _ _ _
      | right k =>
        simp only [Fin.addCases_right, sdSoftClosedLinear, sd_softVarianceRoot_eq w.o z hA]
        split
        · simp only [norm_zero]
          positivity
        · exact hbnd _ _ _

end QED.ChainProof.SetDWard

end
