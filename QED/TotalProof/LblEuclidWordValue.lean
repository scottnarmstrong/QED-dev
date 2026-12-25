/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblEuclidWord
import QED.ChainProof.SetDWardParamPolynomials
import QED.ChainProof.SetDWardParamWordBounds

/-!
# The parametric value of a model word is its Euclidean integral
-/

public section

open MeasureTheory Set Matrix Complex MvPolynomial Filter
open QED.ChainProof.SetDWard
open QED.ChainProof.SetDNest
open QED.Integration.LoopParam
open QED.Integration.LoopWick (wickArg)
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.TotalProof.Lbl

/-- The energies of the nine lines at rest. -/
@[expose] def wordEnergy (m : ℝ) : Fin 9 → ℝ := ![0, 0, 0, m, m, 0, 0, 0, 0]

private theorem offsets_eq (g : Fin 3) (m : ℝ) :
    sdParamOffsets g (restMomentum m) 0 = restOffset (wordEnergy m) := by
  funext i μ
  refine Fin.addCases (m := 5) (n := 4) (fun i => ?_) (fun i => ?_) i
  · simp only [sdParamOffsets, Fin.addCases_left]
    fin_cases i <;> fin_cases μ <;> simp [restOffset, wordEnergy, restMomentum]
  · simp only [sdParamOffsets, Fin.addCases_right, ite_self]
    fin_cases i <;> fin_cases μ <;> rfl

private theorem word_mass_le (γ : Fin 3 → ℝ) (m : ℝ) (i : Fin 9) :
    wordEnergy m i ^ 2 ≤ sdParamMasses γ m 1 i ^ 2 := by
  fin_cases i <;> simp [wordEnergy, sdParamMasses, sq_nonneg]

private theorem inner_energy (m : ℝ) (j : Fin 4) : wordEnergy m (j.natAdd 5) = 0 := by
  fin_cases j <;> rfl

private theorem inner_mass (γ : Fin 3 → ℝ) (m : ℝ) (j : Fin 4) :
    sdParamMasses γ m 1 (j.natAdd 5) = 1 := by
  fin_cases j <;> rfl

private theorem row_three (o : Bool) (g : Fin 3) : sdParamRows o g 3 = ![-1, 0, 0] := by
  revert o g; decide

private theorem row_four (o : Bool) (g : Fin 3) : sdParamRows o g 4 = ![-1, -1, 0] := by
  revert o g; decide

private theorem word_massive {γ : Fin 3 → ℝ} (hγ : ∀ i, 0 < γ i) (m : ℝ) (i : Fin 9)
    (h3 : i ≠ 3) (h4 : i ≠ 4) : wordEnergy m i ^ 2 ≠ sdParamMasses γ m 1 i ^ 2 := by
  have h0 := (hγ 0).ne'
  have h1 := (hγ 1).ne'
  have h2 := (hγ 2).ne'
  fin_cases i <;> simp [wordEnergy, sdParamMasses] at h3 h4 ⊢
  exacts [(pow_ne_zero 2 h0).symm, (pow_ne_zero 2 h1).symm, (pow_ne_zero 2 h2).symm]

private theorem sum_row_three (o : Bool) (g : Fin 3) (ℓ : Fin 3 → Fin 4 → ℝ) :
    sqE (fun μ => ∑ s, (sdParamRows o g 3 s : ℝ) * ℓ s μ) = sqE (ℓ 0) := by
  simp only [row_three, Fin.sum_univ_three, sqE]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp

private theorem sum_row_four (o : Bool) (g : Fin 3) (ℓ : Fin 3 → Fin 4 → ℝ) :
    sqE (fun μ => ∑ s, (sdParamRows o g 4 s : ℝ) * ℓ s μ) = sqE (ℓ 0 + ℓ 1) := by
  simp only [row_four, Fin.sum_univ_three, sqE]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp
  ring

private theorem word_soft (o : Bool) (g : Fin 3) {γ : Fin 3 → ℝ} (hγ : ∀ i, 0 < γ i) (m : ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) :
    ∏ i, softWeight (n := 8) (sdParamRows o g) (wordEnergy m) (sdParamMasses γ m 1) i ℓ =
      (1 + (sqE (ℓ 0))⁻¹) * (1 + (sqE (ℓ 0 + ℓ 1))⁻¹) := by
  have h1 (i : Fin 9) (h3 : i ≠ 3) (h4 : i ≠ 4) :
      softWeight (n := 8) (sdParamRows o g) (wordEnergy m) (sdParamMasses γ m 1) i ℓ = 1 :=
    ite_eq_right (word_massive hγ m i h3 h4)
  have h3 : softWeight (n := 8) (sdParamRows o g) (wordEnergy m) (sdParamMasses γ m 1) 3 ℓ =
      1 + (sqE (ℓ 0))⁻¹ := by
    have e3 : wordEnergy m 3 ^ 2 = sdParamMasses γ m 1 3 ^ 2 := by simp [wordEnergy, sdParamMasses]
    rw [← sum_row_three o g]
    exact ite_eq_left e3
  have h4 : softWeight (n := 8) (sdParamRows o g) (wordEnergy m) (sdParamMasses γ m 1) 4 ℓ =
      1 + (sqE (ℓ 0 + ℓ 1))⁻¹ := by
    have e4 : wordEnergy m 4 ^ 2 = sdParamMasses γ m 1 4 ^ 2 := by simp [wordEnergy, sdParamMasses]
    rw [← sum_row_four o g]
    exact ite_eq_left e4
  rw [← h3, ← h4]
  exact Finset.prod_eq_mul (3 : Fin 9) (4 : Fin 9) (by decide) (fun i _ hi => h1 i hi.1 hi.2)
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)

private theorem word_massless (o : Bool) (g : Fin 3) {γ : Fin 3 → ℝ} (hγ : ∀ i, 0 < γ i) (m : ℝ)
    (i : Fin 9) (h : wordEnergy m i ^ 2 = sdParamMasses γ m 1 i ^ 2) :
    ∃ s, sdParamAlpha o g i s ≠ 0 := by
  refine ⟨0, ?_⟩
  by_cases h3 : i = 3
  · subst h3
    rw [sdParamAlpha, row_three]; simp
  by_cases h4 : i = 4
  · subst h4
    rw [sdParamAlpha, row_four]; simp
  exact absurd h (word_massive hγ m i h3 h4)

private theorem productPoly_repeat_one (a : Fin 9 → Fin 3 → ℝ) (p : Fin 9 → Fin 4 → ℝ)
    (P : Fin 9 → MvPolynomial (Fin 4) ℂ) (K : ℂ) (j : Fin 4) :
    sdProductPoly (sdParamRepeat a j) (sdParamRepeat p j) (Fin.snoc P 1) K =
      sdProductPoly a p P K := by
  have h (i : Fin 9) :
      sdLinePoly (sdParamRepeat a j) (sdParamRepeat p j) i.castSucc = sdLinePoly a p i := by
    funext μ
    simp only [sdLinePoly, sdParamRepeat, Fin.snoc_castSucc]
  unfold sdProductPoly
  rw [Fin.prod_univ_castSucc, Fin.snoc_last, map_one, mul_one]
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  rw [h, Fin.snoc_castSucc]

private theorem repeated_alpha (o : Bool) (g : Fin 3) (j : Fin 4) :
    (fun (i : Fin 10) (s : Fin 3) => (sdParamRepeat (sdParamRows o g) j i s : ℝ)) =
      sdParamRepeat (sdParamAlpha o g) j := by
  funext i s
  induction i using Fin.lastCases <;>
    simp only [sdParamRepeat, sdParamAlpha, Fin.snoc_castSucc, Fin.snoc_last]

private theorem repeated_offset (m : ℝ) (j : Fin 4) :
    sdParamRepeat (restOffset (n := 8) (wordEnergy m)) j =
      restOffset (n := 9) (sdParamRepeat (wordEnergy m) j) := by
  funext i
  induction i using Fin.lastCases <;>
    simp only [sdParamRepeat, restOffset, Fin.snoc_castSucc, Fin.snoc_last]

variable (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (m : ℝ) (ρ : Fin 4) (j : Fin 4)
  (rs : Fin 9 → Fin 4 × Fin 4) (K : ℂ)

private theorem value_nine (hγ : ∀ i, 0 < γ i) :
    Integrable (wordE o g γ m ρ false j rs K) ∧
      sdParamWordValue o g γ m 1 (restMomentum m) 0 (sdRaisedDirection ρ) false (some false) j rs
          K =
        I ^ 3 * ∫ ℓ, wordE o g γ m ρ false j rs K ℓ := by
  have hdeg := sd_paramWordPoly_degree m 1 (sdRaisedDirection ρ) false g (some false) j rs
  have hI := lbl_integrable_word (n := 8) o (sdParamRows o g) (sdParamClass g)
    (sd_paramRows_class o g) (restOffset (wordEnergy m)) (wordEnergy m) (sdParamMasses γ m 1)
    (sdParamWordPoly m 1 (sdRaisedDirection ρ) false g (some false) j rs) K _ hdeg
    (sd_paramWordDegree_le_two false g (some false) j)
    (sd_paramBasis_wordNumerator o false g j) (word_mass_le γ m) (word_soft o g hγ m)
  have h := partContour (L := 3) (n := 8) (sdParamAlpha o g) (wordEnergy m) (sdParamMasses γ m 1)
    (sdProductPoly (sdParamAlpha o g) (restOffset (wordEnergy m))
      (sdParamWordPoly m 1 (sdRaisedDirection ρ) false g (some false) j rs) K)
    (lt_of_le_of_lt (Nat.add_le_add_right (sd_productPoly_degree_le _ _ _ K _ hdeg) _)
      (sd_paramWordDegree_num_total false g j))
    (sd_paramAlpha_span o g) (word_mass_le γ m) ⟨5, by simp [wordEnergy, sdParamMasses]⟩
    (word_massless o g hγ m) hI
  have he : wordE o g γ m ρ false j rs K = fun ℓ =>
      eval (wickArg ℓ) (sdProductPoly (sdParamAlpha o g) (restOffset (wordEnergy m))
        (sdParamWordPoly m 1 (sdRaisedDirection ρ) false g (some false) j rs) K) *
        ∏ i, (lineE (n := 8) (sdParamAlpha o g) (wordEnergy m) (sdParamMasses γ m 1) i ℓ)⁻¹ := by
    funext ℓ
    simp only [wordE, offsets_eq, Bool.false_eq_true, ite_false, mul_one]
    rfl
  rw [he]
  refine ⟨h.1, ?_⟩
  simp only [sdParamWordValue, Option.some.injEq, Bool.false_eq_true, ite_false, offsets_eq]
  exact h.2

private theorem value_ten (hγ : ∀ i, 0 < γ i) :
    Integrable (wordE o g γ m ρ true j rs K) ∧
      sdParamWordValue o g γ m 1 (restMomentum m) 0 (sdRaisedDirection ρ) false (some true) j rs K =
        I ^ 3 * ∫ ℓ, wordE o g γ m ρ true j rs K ℓ := by
  let P := sdParamWordPoly m 1 (sdRaisedDirection ρ) false g (some true) j rs
  let d := sdParamWordDegree false g (some true) j
  let R : Fin 10 → MvPolynomial (Fin 4) ℂ := Fin.snoc P 1
  let d' : Fin 10 → ℕ := Fin.snoc d 0
  let e' := sdParamRepeat (wordEnergy m) j
  let M' := sdParamRepeat (sdParamMasses γ m 1) j
  let A := sdParamRepeat (sdParamAlpha o g) j
  have hdeg (i : Fin 10) : (R i).totalDegree ≤ d' i := by
    induction i using Fin.lastCases with
    | last => simp only [R, d', Fin.snoc_last, totalDegree_one, le_refl]
    | cast i =>
      simp only [R, d', Fin.snoc_castSucc, P, d]
      exact sd_paramWordPoly_degree _ _ _ _ _ _ _ _ _
  have hd₂ (i : Fin 10) : d' i ≤ 2 := by
    induction i using Fin.lastCases with
    | last => simp only [d', Fin.snoc_last, Nat.zero_le]
    | cast i =>
      simp only [d', Fin.snoc_castSucc, d]
      exact sd_paramWordDegree_le_two _ _ _ _ _
  have hM (i : Fin 10) : e' i ^ 2 ≤ M' i ^ 2 := by
    induction i using Fin.lastCases <;> simp only [e', M', sdParamRepeat, Fin.snoc_last,
      Fin.snoc_castSucc] <;> exact word_mass_le _ _ _
  have hw (ℓ : Fin 3 → Fin 4 → ℝ) :
      ∏ i, softWeight (n := 9) (sdParamRepeat (sdParamRows o g) j) e' M' i ℓ =
        (1 + (sqE (ℓ 0))⁻¹) * (1 + (sqE (ℓ 0 + ℓ 1))⁻¹) := by
    rw [Fin.prod_univ_castSucc, ← word_soft o g hγ m ℓ]
    simp only [softWeight, e', M', sdParamRepeat, Fin.snoc_last, Fin.snoc_castSucc, inner_energy,
      inner_mass]
    norm_num
  have hI := lbl_integrable_word (n := 9) o (sdParamRepeat (sdParamRows o g) j)
    (sdParamRepeat (sdParamClass g) j) (sd_paramRepeatedRows_class o g j) (restOffset e') e' M' R K
    d' hdeg hd₂ (sd_paramBasis_wordDenominator o false g j) hM hw
  rw [repeated_alpha] at hI
  have h := partContour (L := 3) (n := 9) A e' M' (sdProductPoly A (restOffset e') R K)
    (lt_of_le_of_lt (Nat.add_le_add_right (sd_productPoly_degree_le _ _ _ K _ hdeg) _)
      (sd_paramWordDegree_den_total false g j))
    (fun y hy => sd_paramAlpha_span o g y fun i => by
      simpa only [A, sdParamRepeat, Fin.snoc_castSucc] using hy i.castSucc)
    hM ⟨Fin.last 9, by
      simp only [e', M', sdParamRepeat, Fin.snoc_last, inner_energy, inner_mass]; norm_num⟩
    (fun i hi => by
      induction i using Fin.lastCases with
      | last =>
        simp only [e', M', sdParamRepeat, Fin.snoc_last, inner_energy, inner_mass] at hi
        norm_num at hi
      | cast i =>
        simp only [e', M', sdParamRepeat, Fin.snoc_castSucc] at hi
        simpa only [A, sdParamRepeat, Fin.snoc_castSucc] using word_massless o g hγ m i hi) hI
  have hp : sdProductPoly A (restOffset e') R K =
      sdProductPoly (sdParamAlpha o g) (restOffset (wordEnergy m)) P K := by
    rw [← productPoly_repeat_one _ _ _ _ j, repeated_offset]
  have he : wordE o g γ m ρ true j rs K = fun ℓ =>
      eval (wickArg ℓ) (sdProductPoly A (restOffset e') R K) *
        ∏ i, (lineE (n := 9) A e' M' i ℓ)⁻¹ := by
    funext ℓ
    have hc (i : Fin 9) : lineE (n := 9) A e' M' i.castSucc ℓ =
        lineE (n := 8) (sdParamAlpha o g) (wordEnergy m) (sdParamMasses γ m 1) i ℓ := by
      simp only [lineE, A, e', M', sdParamRepeat, Fin.snoc_castSucc]
    have hl : lineE (n := 9) A e' M' (Fin.last 9) ℓ =
        lineE (n := 8) (sdParamAlpha o g) (wordEnergy m) (sdParamMasses γ m 1) (j.natAdd 5) ℓ := by
      simp only [lineE, A, e', M', sdParamRepeat, Fin.snoc_last]
    rw [hp, Fin.prod_univ_castSucc, hl]
    simp only [hc, wordE, offsets_eq, ite_true, ← mul_assoc]
    rfl
  rw [he]
  refine ⟨h.1, ?_⟩
  simp only [sdParamWordValue, ite_true, offsets_eq, repeated_offset]
  exact h.2

/-- Each model word at positive photon masses converges absolutely in Euclidean momentum space,
and its parametric value is this integral. -/
theorem lbl_wordValue (bump : Bool) (hγ : ∀ i, 0 < γ i) :
    Integrable (wordE o g γ m ρ bump j rs K) ∧
      sdParamWordValue o g γ m 1 (restMomentum m) 0 (sdRaisedDirection ρ) false (some bump) j rs K =
        I ^ 3 * ∫ ℓ, wordE o g γ m ρ bump j rs K ℓ := by
  cases bump
  · exact value_nine o g γ m ρ j rs K hγ
  · exact value_ten o g γ m ρ j rs K hγ

/-- The words are linear in their coefficient. -/
theorem wordE_mul (bump : Bool) (c : ℂ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    wordE o g γ m ρ bump j rs (c * K) ℓ = c * wordE o g γ m ρ bump j rs K ℓ := by
  simp only [wordE, sdProductPoly, map_mul, eval_C]
  ring

end QED.TotalProof.Lbl

end
