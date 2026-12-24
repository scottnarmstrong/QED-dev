/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtTotalSum

/-!
# The counterterm total of set (e) is real

Entrywise conjugation of `wickArg ℓ` is the reflection of the time components of `ℓ`. Hence the
parametric value `pvL` of `L` loops, for a numerator `P` whose coefficients satisfy `P̄ = c P`, has
conjugate `(-1) ^ L c pvL` (`conj_pvL_of_map`). For real multipliers `onePv` and `twoPv` are
therefore purely imaginary, and `ctW / i` is real (`ctW_eq`).
-/

public section

open Complex MeasureTheory MvPolynomial
open scoped ComplexConjugate
open QED.WickModel (Params)
open QED.Algebra.IBPCert
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexPoint simplexSet)

namespace QED.ChainProof.SetECtProj

/-! ### Conjugation of the parametric value -/

/-- The reflection of the time components. -/
def timeFlip (L : ℕ) : (Fin L → Fin 4 → ℝ) ≃ᵐ (Fin L → Fin 4 → ℝ) :=
  MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.piCongrRight fun μ =>
    if μ = 0 then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ

theorem timeFlip_apply {L : ℕ} (ℓ : Fin L → Fin 4 → ℝ) (s : Fin L) (μ : Fin 4) :
    timeFlip L ℓ s μ = if μ = 0 then -ℓ s μ else ℓ s μ := by
  change (if μ = 0 then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ) (ℓ s μ) = _
  split <;> rfl

theorem measurePreserving_timeFlip (L : ℕ) : MeasurePreserving (timeFlip L) := by
  unfold timeFlip
  refine volume_preserving_pi fun _ => volume_preserving_pi fun μ => ?_
  by_cases h : μ = 0
  · simp only [h, ↓reduceIte]
    exact Measure.measurePreserving_neg volume
  · simp only [h, ↓reduceIte]
    exact MeasurePreserving.id volume

theorem euclQuad_timeFlip {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
    euclQuad A (timeFlip L ℓ) = euclQuad A ℓ := by
  unfold euclQuad
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [timeFlip_apply]
  split <;> simp

theorem conj_wickArg {L : ℕ} (ℓ : Fin L → Fin 4 → ℝ) (j : Fin L × Fin 4) :
    conj (wickArg ℓ j) = wickArg (timeFlip L ℓ) j := by
  simp only [wickArg, timeFlip_apply]
  split <;> simp

/-- **The conjugate of a parametric value**, for a numerator with `P̄ = c P`. -/
theorem conj_pvL_of_map {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M : Fin (n + 1) → ℝ) {P : MvPolynomial (Fin L × Fin 4) ℂ} {c : ℂ}
    (hP : map (starRingEnd ℂ) P = C c * P) :
    conj (pvL a p M P) = (-1) ^ L * c * pvL a p M P := by
  have hK (x : Fin n → ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
      conj (euclNumeratorKernelLoopParam a p M P 0 x ℓ) =
        c * euclNumeratorKernelLoopParam a p M P 0 x (timeFlip L ℓ) := by
    have h : conj (eval (fun j => wickArg ℓ j - (loopParamShift a p x j.1 j.2 : ℂ)) P) =
        c * eval (fun j => wickArg (timeFlip L ℓ) j - (loopParamShift a p x j.1 j.2 : ℂ)) P := by
      rw [← eval_C (σ := Fin L × Fin 4) (f := fun j => wickArg (timeFlip L ℓ) j -
        (loopParamShift a p x j.1 j.2 : ℂ)) c, ← map_mul, ← hP, MvPolynomial.map_eval]
      congr 2
      funext j
      simp [conj_wickArg]
    simp only [euclNumeratorKernelLoopParam, map_mul, h, map_inv₀, map_pow, map_add, conj_ofReal,
      ofReal_zero, zero_mul, sub_zero, euclQuad_timeFlip, mul_assoc]
  have hInt (x : Fin n → ℝ) : conj (I ^ L * ∫ ℓ, euclNumeratorKernelLoopParam a p M P 0 x ℓ) =
      (-1) ^ L * c * (I ^ L * ∫ ℓ, euclNumeratorKernelLoopParam a p M P 0 x ℓ) := by
    rw [map_mul, map_pow, conj_I, ← integral_conj]
    simp_rw [hK]
    rw [integral_const_mul, (measurePreserving_timeFlip L).integral_comp', neg_pow]
    ring
  simp only [pvL, map_mul, map_natCast, ← integral_conj, hInt]
  rw [integral_const_mul]
  ring

/-! ### The numerators -/

theorem conj_polyEval : ∀ l : Poly, conj (Poly.eval (4 : ℂ) l) = Poly.eval 4 l
  | [] => by simp [Poly.eval]
  | a :: l => by
    have h : conj (4 : ℂ) = 4 := map_ofNat _ 4
    simp only [Poly.eval, map_add, map_mul, map_intCast, conj_polyEval l, h]

theorem map_tgPoly {ι : Type*} {d : Fin 5 → MvPolynomial ι ℂ}
    (hd : ∀ i, map (starRingEnd ℂ) (d i) = d i) (mx : Fin 5 → ℕ) (T : LinComb) :
    map (starRingEnd ℂ) (tgPoly d mx T) = tgPoly d mx T := by
  unfold tgPoly
  rw [map_list_sum, List.map_map]
  congr 2
  funext t
  simp [hd, conj_polyEval, map_prod]

theorem map_dTwo (s : Fin 2) (i : Fin 5) : map (starRingEnd ℂ) (dTwo s i) = dTwo s i := by
  have h : ∀ r q M, conj M = M → map (starRingEnd ℂ) (denP r q M) = denP r q M := fun r q M hM => by
    simp [denP, linP, map_sum, hM]
  refine h _ _ _ ?_
  fin_cases s <;> fin_cases i <;> simp

theorem map_twoP (Q : Params) (s : Fin 2) (c : Fin 2 → ℝ) :
    map (starRingEnd ℂ) (twoP Q s fun n => (c n : ℂ)) = C (-1) * twoP Q s fun n => (c n : ℂ) := by
  simp only [twoP, map_mul, map_sum, map_tgPoly (map_dTwo s), map_C, conj_ofReal, map_neg, conj_I,
    map_pow, map_inv₀, map_div₀, map_sub, map_ofNat, map_one]
  ring

theorem map_oneP (Q : Params) (c : Fin 3 → ℝ) :
    map (starRingEnd ℂ) (oneP Q fun n => (c n : ℂ)) = C 1 * oneP Q fun n => (c n : ℂ) := by
  have h : conj (2 : ℂ) = 2 := map_ofNat _ 2
  simp [oneP, oneNum, oneX, oneU, h]

/-! ### The values -/

/-- A number with `z̄ = -z` is `i` times its imaginary part. -/
theorem eq_I_mul_im {z : ℂ} (h : conj z = -z) : z = I * (z.im : ℂ) := by
  have h' : z.re = 0 := by
    have := congrArg Complex.re h
    simp only [conj_re, neg_re] at this
    linarith
  apply Complex.ext <;> simp [h']

theorem conj_twoPv (Q : Params) (s : Fin 2) (c : Fin 2 → ℝ) :
    conj (twoPv Q s fun n => (c n : ℂ)) = -twoPv Q s fun n => (c n : ℂ) := by
  have h := conj_pvL_of_map (twoS Q s).α (twoS Q s).q (twoS Q s).M (map_twoP Q s fun n => c n / 48)
  simpa [twoPv] using h

theorem conj_onePv (Q : Params) (c : Fin 3 → ℝ) :
    conj (onePv Q fun n => (c n : ℂ)) = -onePv Q fun n => (c n : ℂ) := by
  have h := conj_pvL_of_map (oneS Q).α (oneS Q).q (oneS Q).M (map_oneP Q fun n => c n / 48)
  simpa [onePv] using h

theorem conj_ctW (Q₀ Q₁ : Params) : conj (ctW Q₀ Q₁) = -ctW Q₀ Q₁ := by
  have h2 := fun s => conj_twoPv Q₀ s ![5 * Q₀.δ₁ - 4 * Q₀.δ₂, Q₀.δm - Q₀.δ₂]
  have h1 := conj_onePv Q₀ ![3 * (Q₀.δ₁ - Q₀.δ₂) ^ 2, 3 * (Q₀.δ₁ - Q₀.δ₂) * (Q₀.δm - Q₀.δ₂),
    (Q₀.δm - Q₀.δ₂) ^ 2]
  have h0 := conj_onePv Q₁ ![3 * Q₁.δ₁ - 2 * Q₁.δ₂, Q₁.δm - Q₁.δ₂, 0]
  have e2 : ∀ a b : ℝ, (fun n => ((![a, b] : Fin 2 → ℝ) n : ℂ)) = ![(a : ℂ), (b : ℂ)] :=
    fun a b => by funext n; fin_cases n <;> rfl
  have e3 : ∀ a b c : ℝ, (fun n => ((![a, b, c] : Fin 3 → ℝ) n : ℂ)) =
      ![(a : ℂ), (b : ℂ), (c : ℂ)] := fun a b c => by funext n; fin_cases n <;> rfl
  simp only [e2, e3] at h2 h1 h0
  push_cast at h2 h1 h0
  simp only [ctW, map_add, map_mul, map_pow, map_sum, conj_ofReal, h2, h1, h0,
    Finset.sum_neg_distrib]
  ring

/-- **`ctW / i` is real.** -/
theorem ctW_eq (Q₀ Q₁ : Params) : ctW Q₀ Q₁ = I * ((ctW Q₀ Q₁).im : ℂ) :=
  eq_I_mul_im (conj_ctW Q₀ Q₁)

end QED.ChainProof.SetECtProj

end
