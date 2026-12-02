/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardSoftTensor
import QED.ChainProof.SetDWardParamPolynomials
import QED.ChainProof.SetDWardParamWordLimit
import QED.ChainProof.SetDWardValue
public import QED.TwoLoop.PauliZero

/-! # Conjugation of the Wick-parametric set (d) terms at rest -/

public section

open Complex Matrix MeasureTheory MvPolynomial
open scoped ComplexConjugate
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.ChainProof.SetDNest QED.ChainProof.SetDWard
open QED.TwoLoop.PauliZero
open QED.Dirac (gamma)
open QED.Integration.Feynman (simplexPoint)

namespace QED.ChainProof.SetDPauli

/-- The sign of a Weyl gamma matrix under entrywise conjugation. -/
@[expose] def sdConjSign (μ : Fin 4) : ℂ := if μ = 2 then -1 else 1

theorem sdConjSign_sq (μ : Fin 4) : sdConjSign μ * sdConjSign μ = 1 := by
  by_cases h : μ = 2 <;> simp [sdConjSign, h]

theorem conj_gamma_sdConjSign (μ r s : Fin 4) :
    conj (gamma μ r s) = sdConjSign μ * gamma μ r s := by
  fin_cases μ <;> fin_cases r <;> fin_cases s <;> norm_num [gamma, sdConjSign]

private def sdWickReflect (L : ℕ) : (Fin L → Fin 4 → ℝ) ≃ᵐ (Fin L → Fin 4 → ℝ) :=
  MeasurableEquiv.piCongrRight fun _ =>
    MeasurableEquiv.piCongrRight fun μ =>
      if μ = 0 ∨ μ = 2 then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ

private theorem sdWickReflect_apply {L : ℕ} (ℓ : Fin L → Fin 4 → ℝ) (s : Fin L) (μ : Fin 4) :
    sdWickReflect L ℓ s μ = if μ = 0 ∨ μ = 2 then -ℓ s μ else ℓ s μ := by
  change (if μ = 0 ∨ μ = 2 then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ)
    (ℓ s μ) = _
  split <;> rfl

private theorem measurePreserving_sdWickReflect (L : ℕ) :
    MeasurePreserving (sdWickReflect L) := by
  unfold sdWickReflect
  refine volume_preserving_pi fun _ => volume_preserving_pi fun μ => ?_
  by_cases h : μ = 0 ∨ μ = 2
  · simp only [h, ↓reduceIte]
    exact Measure.measurePreserving_neg volume
  · simp only [h, ↓reduceIte]
    exact MeasurePreserving.id volume

private theorem euclQuad_sdWickReflect {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ)
    (ℓ : Fin L → Fin 4 → ℝ) : euclQuad A (sdWickReflect L ℓ) = euclQuad A ℓ := by
  unfold euclQuad
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [sdWickReflect_apply]
  split <;> simp

private theorem wickArg_sdWickReflect {L : ℕ} (ℓ : Fin L → Fin 4 → ℝ)
    (s : Fin L) (μ : Fin 4) :
    conj (wickArg ℓ (s, μ)) = sdConjSign μ * wickArg (sdWickReflect L ℓ) (s, μ) := by
  fin_cases μ <;> simp [wickArg, sdWickReflect_apply, sdConjSign]

private theorem loopParamShift_two_eq_zero {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (hp : ∀ i, p i 2 = 0) (x : Fin n → ℝ) (s : Fin L) :
    loopParamShift a p x s 2 = 0 := by
  change spatialShift a p (simplexPoint x) s 1 = 0
  simp [spatialShift, coefVec, hp, mulVec, dotProduct]

private noncomputable def sdShiftedWick {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (x : Fin n → ℝ) (ℓ : Fin L → Fin 4 → ℝ) (j : Fin L × Fin 4) : ℂ :=
  wickArg ℓ j - (loopParamShift a p x j.1 j.2 : ℂ)

private theorem conj_sdComplexLine {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (hp : ∀ i, p i 2 = 0) (x : Fin n → ℝ) (ℓ : Fin L → Fin 4 → ℝ)
    (i : Fin (n + 1)) (μ : Fin 4) :
    conj (sdComplexLine a p (sdShiftedWick a p x ℓ) i μ) =
      sdConjSign μ * sdComplexLine a p (sdShiftedWick a p x (sdWickReflect L ℓ)) i μ := by
  simp only [sdComplexLine, sdShiftedWick, map_add, map_sum, map_mul, map_sub,
    conj_ofReal, wickArg_sdWickReflect]
  by_cases h : μ = 2
  · subst μ
    simp [sdConjSign, hp, loopParamShift_two_eq_zero a p hp, ← Finset.sum_neg_distrib]
  · simp [sdConjSign, h]

private theorem conj_pvL_sdWickReflect {n : ℕ}
    (a : Fin (n + 1) → Fin 3 → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (mass : Fin (n + 1) → ℝ) (P : MvPolynomial (Fin 3 × Fin 4) ℂ) (c : ℂ)
    (hP : ∀ x ℓ, conj (eval (sdShiftedWick a p x ℓ) P) =
      c * eval (sdShiftedWick a p x (sdWickReflect 3 ℓ)) P) :
    conj (pvL a p mass P) = -(c * pvL a p mass P) := by
  have hI : conj (I ^ 3) = -(I ^ 3) := by rw [map_pow, conj_I]; ring
  have hK (x : Fin n → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
      conj (euclNumeratorKernelLoopParam a p mass P 0 x ℓ) =
        c * euclNumeratorKernelLoopParam a p mass P 0 x (sdWickReflect 3 ℓ) := by
    simp only [euclNumeratorKernelLoopParam, map_mul, map_inv₀, map_pow, map_add,
      conj_ofReal, ofReal_zero, zero_mul, sub_zero, euclQuad_sdWickReflect]
    rw [← mul_assoc]
    exact congrArg (· * _) (hP x ℓ)
  have hInt (x : Fin n → ℝ) :
      conj (∫ ℓ, euclNumeratorKernelLoopParam a p mass P 0 x ℓ) =
        c * ∫ ℓ, euclNumeratorKernelLoopParam a p mass P 0 x ℓ := by
    rw [← integral_conj]
    simp_rw [hK]
    rw [integral_const_mul, (measurePreserving_sdWickReflect 3).integral_comp']
  have hOuter (x : Fin n → ℝ) :
      conj (I ^ 3 * ∫ ℓ, euclNumeratorKernelLoopParam a p mass P 0 x ℓ) =
        -(c * (I ^ 3 * ∫ ℓ, euclNumeratorKernelLoopParam a p mass P 0 x ℓ)) := by
    rw [map_mul, hI, hInt]
    ring
  simp only [pvL, map_mul, map_natCast, ← integral_conj, hOuter]
  rw [integral_neg, integral_const_mul]
  ring

private theorem conj_sdElectronPoly_eval (m : ℝ) (r s : Fin 4) (z w : Fin 4 → ℂ)
    (hz : ∀ μ, conj (z μ) = sdConjSign μ * w μ) :
    conj (eval z (sdElectronPoly m r s)) = eval w (sdElectronPoly m r s) := by
  simp only [sdElectronPoly, map_sub, eval_C, map_sum, map_mul, eval_X]
  have hc : conj (if r = s then (m : ℂ) else 0) = (if r = s then (m : ℂ) else 0) := by
    split <;> simp
  rw [hc]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  by_cases h : ν = μ
  · subst ν
    rw [conj_ofReal, hz, conj_gamma_sdConjSign]
    calc
      _ = (sdConjSign μ * sdConjSign μ) *
          ((Minkowski.metric μ μ : ℂ) * w μ * gamma μ r s) := by ring
      _ = _ := by rw [sdConjSign_sq, one_mul]
  · have hm : Minkowski.metric μ ν = 0 := by
      fin_cases μ <;> fin_cases ν <;> simp_all [Minkowski.metric]
    simp [hm]

private theorem lower_sdRaisedDirection (ρ : Fin 4) :
    Minkowski.lower (sdRaisedDirection ρ) = Pi.single ρ 1 := by
  funext μ
  rw [Minkowski.lower_eq]
  fin_cases ρ <;> fin_cases μ <;> simp [sdRaisedDirection, Minkowski.metric]

private theorem eval_sdDotPoly_raised (ρ : Fin 4) (z : Fin 4 → ℂ) :
    eval z (sdDotPoly (sdRaisedDirection ρ)) = z ρ := by
  classical
  simp [sdDotPoly, lower_sdRaisedDirection, Pi.single_apply, apply_ite (fun x : ℝ => (x : ℂ))]

private theorem conj_sdParamSlotPoly_eval (M : ℝ) (ρ : Fin 4) (g : Fin 3)
    (bump : Bool) (j i r s : Fin 4) (z w : Fin 4 → ℂ)
    (hz : ∀ μ, conj (z μ) = sdConjSign μ * w μ) :
    conj (eval z (sdParamSlotPoly M (sdRaisedDirection ρ) false g (some bump) j i r s)) =
      (if i = j then sdConjSign ρ else 1) *
        eval w (sdParamSlotPoly M (sdRaisedDirection ρ) false g (some bump) j i r s) := by
  by_cases h : i = j
  · cases bump <;> simp only [sdParamSlotPoly, sdParamMask, Bool.false_and, Bool.false_eq_true,
      sdUnchangedSlotPoly,
      h, ↓reduceIte, sd_slash_raisedDirection, eval_C, map_neg, conj_gamma_sdConjSign,
      map_mul, eval_sdDotPoly_raised, conj_sdElectronPoly_eval M r s z w hz, hz,
      map_ofNat] <;> ring
  · simp [sdParamSlotPoly, sdParamMask, sdUnchangedSlotPoly, h,
      conj_sdElectronPoly_eval _ _ _ _ _ hz]

private theorem conj_sdParamWordPoly_eval (m M : ℝ) (ρ : Fin 4) (g : Fin 3) (bump : Bool)
    (j : Fin 4) (rs : Fin 9 → Fin 4 × Fin 4) (i : Fin 9) (z w : Fin 4 → ℂ)
    (hz : ∀ μ, conj (z μ) = sdConjSign μ * w μ) :
    conj (eval z (sdParamWordPoly m M (sdRaisedDirection ρ) false g (some bump) j rs i)) =
      (if i = j.natAdd 5 then sdConjSign ρ else 1) *
        eval w (sdParamWordPoly m M (sdRaisedDirection ρ) false g (some bump) j rs i) := by
  refine Fin.addCases (m := 5) (n := 4) ?_ ?_ i
  · intro k
    have hk : (k.castAdd 4 : Fin 9) ≠ j.natAdd 5 := by
      intro h
      have hh := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hh
      omega
    simp only [sdParamWordPoly, Fin.addCases_left, hk, ↓reduceIte, one_mul]
    fin_cases k <;> simp [conj_sdElectronPoly_eval _ _ _ _ _ hz]
  · intro k
    have hk : (k.natAdd 5 : Fin 9) = j.natAdd 5 ↔ k = j := by
      constructor
      · intro h
        have hh := congrArg Fin.val h
        simp only [Fin.val_natAdd] at hh
        exact Fin.ext (by omega)
      · exact congrArg (Fin.natAdd 5)
    simpa only [sdParamWordPoly, Fin.addCases_right, hk] using
      conj_sdParamSlotPoly_eval M ρ g bump j k (rs (k.natAdd 5)).1 (rs (k.natAdd 5)).2 z w hz

private theorem conj_sdProductPoly_eval {n : ℕ}
    (a : Fin (n + 1) → Fin 3 → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (hp : ∀ i, p i 2 = 0) (P : Fin (n + 1) → MvPolynomial (Fin 4) ℂ)
    (K c d : ℂ) (l : Fin (n + 1)) (hK : conj K = c * K)
    (hP : ∀ i z w, (∀ μ, conj (z μ) = sdConjSign μ * w μ) →
      conj (eval z (P i)) = (if i = l then d else 1) * eval w (P i))
    (x : Fin n → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    conj (eval (sdShiftedWick a p x ℓ) (sdProductPoly a p P K)) =
      (c * d) * eval (sdShiftedWick a p x (sdWickReflect 3 ℓ)) (sdProductPoly a p P K) := by
  simp only [sd_productPoly_eval, map_mul, map_prod, hK]
  simp_rw [hP _ _ _ (conj_sdComplexLine a p hp x ℓ _), Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private theorem sdParamOffsets_rest_two (g : Fin 3) (m : ℝ) (i : Fin 9) :
    sdParamOffsets g (restMomentum m) 0 i 2 = 0 := by
  refine Fin.addCases (m := 5) (n := 4) ?_ ?_ i
  · intro k
    simp only [sdParamOffsets, Fin.addCases_left]
    fin_cases k <;> simp [restMomentum]
  · intro k
    simp [sdParamOffsets]

private theorem conj_sdParamWordValue_rest (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ)
    (m M : ℝ) (ρ : Fin 4) (bump : Bool) (j : Fin 4) (rs : Fin 9 → Fin 4 × Fin 4)
    (K c : ℂ) (hK : conj K = c * K) :
    conj (sdParamWordValue o g γ m M (restMomentum m) 0 (sdRaisedDirection ρ) false
      (some bump) j rs K) =
      -((c * sdConjSign ρ) *
        sdParamWordValue o g γ m M (restMomentum m) 0 (sdRaisedDirection ρ) false
          (some bump) j rs K) := by
  cases bump
  · simp only [sdParamWordValue, Bool.false_eq_true, Option.some.injEq, ↓reduceIte]
    apply conj_pvL_sdWickReflect
    exact conj_sdProductPoly_eval _ _ (sdParamOffsets_rest_two g m) _ _ _ _ _ hK
      (conj_sdParamWordPoly_eval m M ρ g false j rs)
  · simp only [sdParamWordValue, ↓reduceIte]
    apply conj_pvL_sdWickReflect
    refine conj_sdProductPoly_eval _ _ ?_ _ _ _ _ (j.natAdd 5).castSucc hK ?_
    · intro i
      induction i using Fin.lastCases <;>
        simpa only [sdParamRepeat, Fin.snoc_last, Fin.snoc_castSucc] using
          sdParamOffsets_rest_two g m _
    · intro i z w hz
      induction i using Fin.lastCases with
      | last =>
        have hne : Fin.last 9 ≠ (j.natAdd 5).castSucc := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_last, Fin.val_castSucc, Fin.val_natAdd] at hv
          omega
        simp only [Fin.snoc_last, hne, ↓reduceIte, map_one, one_mul]
      | cast i =>
        simpa only [Fin.snoc_castSucc, Fin.castSucc_inj] using
          conj_sdParamWordPoly_eval m M ρ g true j rs i z w hz

private theorem conj_sdParamSpinCoeff_gamma (o : Bool) (g : Fin 3) (u : Fin 3 → Fin 4)
    (μ α β : Fin 4) (a : SdOpenSpin) (b : SdClosedSpin) :
    conj (sdParamSpinCoeff (fun i => gamma (u i)) (sdParamGammas o g u (gamma μ)) α β a b) =
      sdConjSign μ *
        sdParamSpinCoeff (fun i => gamma (u i)) (sdParamGammas o g u (gamma μ)) α β a b := by
  rcases a with ⟨a₄, a₃, a₂, a₁⟩
  rcases b with ⟨b₀, b₇, b₆, b₅, b₄, b₃, b₂, b₁⟩
  have hs : ∀ i, sdConjSign i ^ 2 = 1 := fun i => by rw [pow_two, sdConjSign_sq]
  cases o <;> fin_cases g <;>
    simp only [sdParamSpinCoeff, sdParamGammas, sdSlotGammas, Bool.false_eq_true,
      ↓reduceIte, Matrix.cons_val_zero', Matrix.cons_val_succ',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, map_mul, conj_gamma_sdConjSign] <;>
    ring_nf <;> simp only [hs, one_mul, mul_one]

private theorem conj_sdParamPhotonFactor (u : Fin 3 → Fin 4) (i : Fin 3) (b : Bool) :
    conj (sdParamPhotonFactor u i b) = sdParamPhotonFactor u i b := by
  cases b <;> simp [sdParamPhotonFactor]

private theorem conj_sdParamGapValue_rest (o : Bool) (g : Fin 3)
    (mγ Λ m M : ℝ) (μ ρ : Fin 4) (bump : Bool) (j : Fin 4)
    (u : Fin 3 → Fin 4) (α β : Fin 4) :
    let V := sdParamGapValue o g mγ Λ m M (restMomentum m) 0 (sdRaisedDirection ρ)
      false (some bump) j u (sdParamGammas o g u (gamma μ)) α β 1
    conj V = -((sdConjSign μ * sdConjSign ρ) * V) := by
  dsimp only
  simp only [sdParamGapValue, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  apply conj_sdParamWordValue_rest
  simp only [map_mul, map_one, map_prod, conj_sdParamPhotonFactor, conj_sdParamSpinCoeff_gamma]
  ring

private theorem conj_sdParamFlavourDerivative_rest (mγ Λ m M : ℝ) (μ ρ α β : Fin 4) :
    let V := sdParamFlavourDerivative mγ Λ m M (restMomentum m) 0 (sdRaisedDirection ρ)
      α β (gamma μ)
    conj V = -((sdConjSign μ * sdConjSign ρ) * V) := by
  dsimp only
  simp only [sdParamFlavourDerivative, sdParamDerivGapValue, map_sum, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₀ _ =>
    Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun o _ =>
    Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun bump _ => ?_
  exact conj_sdParamGapValue_rest o g mγ Λ m M μ ρ bump j ![u₀, u₁, u₂] α β

private theorem conj_sdSoftVertexNorm (e : ℝ) :
    conj (sdSoftVertexNorm e) = -sdSoftVertexNorm e := by
  have h₇ (z : ℂ) : (-z) ^ 7 = -(z ^ 7) := by ring
  have h₉ (z : ℂ) : (-z) ^ 9 = -(z ^ 9) := by ring
  simp only [sdSoftVertexNorm, map_neg, map_div₀, map_one, conj_I, map_mul, map_inv₀,
    conj_ofReal, map_pow, div_neg, neg_mul, h₇, h₉]
  ring

/-- At rest the two external gamma indices carry the conjugation signs. The three
Wick Jacobian phases and the vertex normalization contribute cancelling signs. -/
theorem conj_sdSoftTensor_rest (e m mγ Λ M : ℝ) (μ ρ α β : Fin 4) :
    let W := sdSoftTensor e m mγ Λ M (restMomentum m) (restMomentum m)
    conj (W μ ρ α β) = (sdConjSign μ * sdConjSign ρ) * W μ ρ α β := by
  dsimp only [sdSoftTensor, Matrix.of_apply]
  simp only [sub_self, map_mul, conj_sdSoftVertexNorm, conj_sdParamFlavourDerivative_rest]
  ring

end QED.ChainProof.SetDPauli
