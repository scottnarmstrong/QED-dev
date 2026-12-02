/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimWordFactors
public import QED.ChainProof.SetDPhotonLimParity
import QED.ChainProof.SetDPhotonLimExpansion

/-! # Expansion of the reflected soft loop kernel in even monomials -/

public section

open Complex MvPolynomial
open QED.ChainProof.SetDNest (sdRaisedDirection)
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexPoint)
open QED.Integration.TwoLoop (mergeWeights)
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.ChainProof.SetDWard

/-- An even term of the reflected Wick kernel. -/
@[expose] noncomputable def sdSoftChoiceKernel (w : SdSoftWord)
    (T : Finset (Fin 7)) (p : ℕ) (z : Fin 8 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  (∏ i ∈ T, sdSoftWordLinear w ℓ i) *
    (∏ i ∈ Finset.univ \ T, sdSoftWordConst w z i) *
    (((euclQuad (symanzikMatrix (sdSoftAlpha w.o) z) ℓ +
      symanzikV (sdSoftAlpha w.o) (sdSoftOffset w.m) (sdSoftMass w.m w.M) z : ℝ) : ℂ) ^ p)⁻¹

/-- Grouping map for the word with a doubled closed line. -/
@[expose] def sdSoftRepeatClass (g : Fin 3) (j : Fin 4) : Fin 10 → Fin 8 :=
  sdParamRepeat (sdSoftClass g) j

theorem sd_softRepeatClass_map {Y : Type*} (q : Fin 8 → Y) (g : Fin 3) (j : Fin 4) :
    sdParamRepeat (q ∘ sdSoftClass g) j = q ∘ sdSoftRepeatClass g j := by
  funext i
  induction i using Fin.lastCases with
  | last => simp only [sdParamRepeat, sdSoftRepeatClass, Function.comp_apply, Fin.snoc_last]
  | cast i =>
    simp only [sdParamRepeat, sdSoftRepeatClass, Function.comp_apply, Fin.snoc_castSucc]

theorem sd_softClass_surjective (g : Fin 3) : Function.Surjective (sdSoftClass g) := by
  fin_cases g <;> decide +kernel

theorem sd_softRepeatClass_surjective (g : Fin 3) (j : Fin 4) :
    Function.Surjective (sdSoftRepeatClass g j) := by
  intro i
  obtain ⟨k, hk⟩ := sd_softClass_surjective g i
  exact ⟨k.castSucc, by simpa only [sdSoftRepeatClass, sdParamRepeat, Fin.snoc_castSucc] using hk⟩

theorem sd_softClass_rows (g : Fin 3) (j : Fin 4) :
    List.ofFn (sdSoftClass g) = sdMomentDenom g j false := by
  fin_cases g <;> fin_cases j <;> decide +kernel

theorem sd_softRepeatClass_rows (g : Fin 3) (j : Fin 4) :
    List.ofFn (sdSoftRepeatClass g j) = sdMomentDenom g j true := by
  fin_cases g <;> fin_cases j <;> decide +kernel

private theorem sd_softEven_expand
    (w : SdSoftWord) {n : ℕ} (a : Fin (n + 1) → Fin 3 → ℝ)
    (p : Fin (n + 1) → Fin 4 → ℝ) (M : Fin (n + 1) → ℝ)
    (P : MvPolynomial (Fin 3 × Fin 4) ℂ) (K : ℂ) (x : Fin n → ℝ) (z : Fin 8 → ℝ)
    (hA : symanzikMatrix a (simplexPoint x) = symanzikMatrix (sdSoftAlpha w.o) z)
    (hV : symanzikV a p M (simplexPoint x) =
      symanzikV (sdSoftAlpha w.o) (sdSoftOffset w.m) (sdSoftMass w.m w.M) z)
    (hEval : ∀ ℓ, eval
        (fun j => wickArg ℓ j - (loopParamShift a p x j.1 j.2 : ℂ)) P =
          K * ∏ i, (sdSoftWordConst w z i + sdSoftWordLinear w ℓ i))
    (ℓ : Fin 3 → Fin 4 → ℝ) :
    sdEvenWickKernel a p M P x ℓ = K *
      ∑ T ∈ (Finset.univ : Finset (Fin 7)).powerset.filter (fun T => Even T.card),
        sdSoftChoiceKernel w T (n + 1) z ℓ := by
  simp only [sdEvenWickKernel, sdEvenWickNumerator, hEval, sd_softWordLinear_neg,
    ← sub_eq_add_neg, ← mul_add, mul_div_assoc, hA, hV, ← ofReal_add]
  rw [sd_prod_central_even]
  simp only [sdSoftChoiceKernel, Finset.sum_mul, mul_assoc]

/-- The soft nine-line polynomial gives the affine expansion, after grouping the
coincident lines in the square completion. -/
theorem sd_evenWickKernel_nine_expand (w : SdSoftWord) (hb : w.bump = false) (hρ : w.ρ ≠ 0)
    (K : ℂ) (x : Fin 8 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    let a := sdParamAlpha w.o w.g
    let p := sdParamOffsets w.g (restMomentum w.m) 0
    let P := sdProductPoly a p
      (sdParamWordPoly w.m w.M (sdRaisedDirection w.ρ) false w.g (some false) w.j w.rs) K
    sdEvenWickKernel a p (sdParamMasses 0 w.m w.M) P x ℓ = K *
      ∑ T ∈ (Finset.univ : Finset (Fin 7)).powerset.filter (fun T => Even T.card),
        sdSoftChoiceKernel w T 9 (mergeWeights (sdSoftClass w.g) (simplexPoint x)) ℓ := by
  intro a p P
  let c := sdSoftClass w.g
  let z := mergeWeights c (simplexPoint x)
  refine sd_softEven_expand w a p _ P K x z ?_ ?_ ?_ ℓ
  · simpa only [a, sd_softAlpha_class] using sd_symanzikMatrix_merge c (sdSoftAlpha w.o) _
  · dsimp only [a, p]
    rw [sd_softAlpha_class, sd_softOffset_class, sd_softMass_class w.g w.m w.M]
    exact sd_symanzikV_merge c (sdSoftAlpha w.o) (sdSoftOffset w.m) (sdSoftMass w.m w.M) _
  · intro l
    unfold P
    rw [sd_productPoly_eval, ← sd_softWordLine_prod w hρ z l]
    simp only [hb]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [a, p]
    rw [sd_softAlpha_class, sd_softOffset_class]
    refine congrArg (fun q => eval q _) ?_
    funext μ
    exact sd_softComplexLine_eq c w.o w.m x l i μ

/-- The same expansion when the differentiated closed line is repeated. -/
theorem sd_evenWickKernel_ten_expand (w : SdSoftWord) (hb : w.bump = true) (hρ : w.ρ ≠ 0)
    (K : ℂ) (x : Fin 9 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    let a := sdParamRepeat (sdParamAlpha w.o w.g) w.j
    let p := sdParamRepeat (sdParamOffsets w.g (restMomentum w.m) 0) w.j
    let P := sdProductPoly a p (Fin.snoc
      (sdParamWordPoly w.m w.M (sdRaisedDirection w.ρ) false w.g (some true) w.j w.rs) 1) K
    sdEvenWickKernel a p (sdParamRepeat (sdParamMasses 0 w.m w.M) w.j) P x ℓ = K *
      ∑ T ∈ (Finset.univ : Finset (Fin 7)).powerset.filter (fun T => Even T.card),
        sdSoftChoiceKernel w T 10 (mergeWeights (sdSoftRepeatClass w.g w.j) (simplexPoint x)) ℓ :=
    by
  intro a p P
  let c := sdSoftRepeatClass w.g w.j
  let z := mergeWeights c (simplexPoint x)
  have hcA : a = sdSoftAlpha w.o ∘ c := by
    simp only [a, c, sd_softAlpha_class, sd_softRepeatClass_map]
  have hcP : p = sdSoftOffset w.m ∘ c := by
    simp only [p, c, sd_softOffset_class, sd_softRepeatClass_map]
  have hcM : sdParamRepeat (sdParamMasses 0 w.m w.M) w.j = sdSoftMass w.m w.M ∘ c := by
    rw [sd_softMass_class w.g w.m w.M]
    exact sd_softRepeatClass_map (sdSoftMass w.m w.M) w.g w.j
  refine sd_softEven_expand w a p _ P K x z ?_ ?_ ?_ ℓ
  · rw [hcA, sd_symanzikMatrix_merge]
  · rw [hcA, hcP, hcM, sd_symanzikV_merge]
  · intro l
    unfold P
    rw [sd_productPoly_eval, ← sd_softWordLine_prod w hρ z l, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_last, Fin.snoc_castSucc, map_one, mul_one, hb]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hcA, hcP]
    refine congrArg (fun q => eval q _) ?_
    funext μ
    simpa only [c, z, sdSoftRepeatClass, sdParamRepeat, Fin.snoc_castSucc, sdSoftWordLine] using
      sd_softComplexLine_eq c w.o w.m x l i.castSucc μ

end QED.ChainProof.SetDWard

end
