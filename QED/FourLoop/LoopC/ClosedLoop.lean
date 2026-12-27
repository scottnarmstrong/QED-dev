/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.Link
public import QED.FourLoop.SetFour.OpenLoopSoft
public import QED.DimReg.FormalTraceTwoMatrix
import QED.TotalProof.LblWordDirac
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Group IV(c): the closed loop as an integral over its momentum

`loopTensor` is the closed loop for the mass `1`, after the integral over its momentum. The part
that is antisymmetric in the external photon and the derivative is the integral of the four words
`loops`.

* `sum_trace_mul_trace`: the product of two traces for the matrices `gammaE`;
* `loopVal_eq`: the four words for the mass `M` in units of `M`;
* `integrable_loopVal_index`, `integrable_loopVal`: they converge at real photon momenta;
* `loopTensor_sub_swap`: **the antisymmetric part of `loopTensor`**.
-/

@[expose] public section

open MeasureTheory Matrix
open QED.DimReg QED.DimReg.FormalTrace
open QED.TotalProof.Lbl
open QED.FourLoop.InnerLight (lineR lineDen lineDen_real lineDen_ne)
open QED.FourLoop.OpenPhoton (E4 Mat ringFive ringFour ringFour_neg integrable_ringFour
  loopTensor_sub_swap_one)

namespace QED.FourLoop.LoopC

theorem gammaE_anti (μ ν : Fin 4) :
    gammaE μ * gammaE ν + gammaE ν * gammaE μ = if μ = ν then -2 else 0 := by
  rw [QED.TotalProof.Lbl.Word.gammaE_anticomm]
  split_ifs
  · rw [neg_smul, ofNat_smul_eq_nsmul]; simp
  · rw [zero_smul]

/-- **The product of two traces** of words with propagators, summed over the indices. -/
theorem sum_trace_mul_trace {V : Type*} (x : V → Fin 4 → ℂ) (M m : ℂ) {l w : List (Factor V)}
    {Q P : Finset ℕ} (hl : ∀ q, countF q l = if q ∈ Q then 1 else 0)
    (hw : ∀ q, countF q w = if q ∈ Q then 1 else if q ∈ P then 2 else 0) :
    ∑ i : (Q ∪ P : Finset ℕ) → Fin 4,
      ((l.map (factorMat gammaE M x fun q => if h : q ∈ Q ∪ P then i ⟨q, h⟩ else 0)).prod).trace *
      ((w.map (factorMat gammaE m x fun q => if h : q ∈ Q ∪ P then i ⟨q, h⟩ else 0)).prod).trace =
        twoWord 4 (fun v v' => ∑ μ, x v μ * x v' μ) M m l w :=
  FormalTrace.sum_trace_mul_trace gammaE_anti x M m hl hw

/-! ### The propagators in units of the mass -/

section Scale

variable {M : ℝ}

/-- The numerator of a propagator with the mass `M`. -/
theorem numE_scale (hM : 0 < M) (l q : E4) : numE M (castE (l + q)) =
    (((sqE (l + q) + M ^ 2 : ℝ) : ℂ) * (M : ℂ)⁻¹) • lineR 1 (M⁻¹ • l) (M⁻¹ • q) := by
  have hc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hM.ne'
  have h0 : 0 ≤ sqE (l + q) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : sqE (M⁻¹ • l + M⁻¹ • q) = (M ^ 2)⁻¹ * sqE (l + q) := by
    simp only [sqE, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun μ _ => by ring
  have hn : numE 1 (castE (M⁻¹ • l) + castE (M⁻¹ • q)) = (M : ℂ)⁻¹ • numE M (castE (l + q)) := by
    have e : castE (M⁻¹ • l) + castE (M⁻¹ • q) = (M : ℂ)⁻¹ • castE (l + q) := by
      funext μ
      simp only [castE, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    simp only [numE, slashE, e, smul_sub, smul_smul, Finset.smul_sum, Pi.smul_apply, smul_eq_mul,
      inv_mul_cancel₀ hc, Complex.ofReal_one]
  have hd : ((sqE (l + q) + M ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hd' : lineDen 1 (castE (M⁻¹ • q)) (M⁻¹ • l) =
      ((M : ℂ) ^ 2)⁻¹ * ((sqE (l + q) + M ^ 2 : ℝ) : ℂ) := by
    rw [lineDen_real, hs]
    push_cast
    field_simp
  rw [lineR, hd', hn, smul_smul, smul_smul]
  refine (one_smul ℂ _).symm.trans (congrArg (· • _) ?_)
  field_simp

/-- A word of five vertices and propagators, divided by its lines. -/
theorem word_scale {G N R : Fin 5 → Mat} {D : Fin 5 → ℂ} {c : ℂ} (hD : ∀ j, D j ≠ 0)
    (hN : ∀ j, N j = (D j * c) • R j) :
    (G 0 * (N 0 * (G 1 * (N 1 * (G 2 * (N 2 * (G 3 * (N 3 * (G 4 * (N 4 * 1)))))))))).trace *
      ((D 0)⁻¹ * ((D 1)⁻¹ * ((D 2)⁻¹ * ((D 3)⁻¹ * ((D 4)⁻¹ * 1))))) =
    c ^ 5 * (G 0 * R 0 * G 1 * R 1 * G 2 * R 2 * G 3 * R 3 * G 4 * R 4).trace := by
  have h0 := hD 0
  have h1 := hD 1
  have h2 := hD 2
  have h3 := hD 3
  have h4 := hD 4
  simp only [hN, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul,
    Matrix.mul_assoc]
  field_simp

variable (q₁ q₃ l : E4) (r : Fin 4 → ℂ)

/-- The three momenta of the loop. -/
theorem vecAt_loop : vecAt (moms (castE q₁) (castE q₃) (castE l) r) lU = castE (l + 0) ∧
    vecAt (moms (castE q₁) (castE q₃) (castE l) r) (lU + k₁) = castE (l + q₁) ∧
    vecAt (moms (castE q₁) (castE q₃) (castE l) r) (lU + k₃) = castE (l + q₃) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext μ <;>
    simp [vecAt, moms, lU, k₁, k₃, Fin.sum_univ_five, castE] <;> ring

/-- The three lines of the loop. -/
theorem lineVal_loop : lineVal M (moms (castE q₁) (castE q₃) (castE l) r) 9 =
      ((sqE (l + 0) + M ^ 2 : ℝ) : ℂ) ∧
    lineVal M (moms (castE q₁) (castE q₃) (castE l) r) 10 = ((sqE (l + q₁) + M ^ 2 : ℝ) : ℂ) ∧
    lineVal M (moms (castE q₁) (castE q₃) (castE l) r) 11 = ((sqE (l + q₃) + M ^ 2 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := vecAt_loop q₁ q₃ l r
  have e (p : E4) : dotC (castE p) (castE p) = (sqE p : ℂ) := by
    simp only [dotC, castE, sqE]
    push_cast
    exact Finset.sum_congr rfl fun μ _ => by ring
  refine ⟨?_, ?_, ?_⟩
  · change sqAt _ lU + (M : ℂ) ^ 2 = _
    rw [sqAt, h1, e]; push_cast; ring
  · change sqAt _ (lU + k₁) + (M : ℂ) ^ 2 = _
    rw [sqAt, h2, e]; push_cast; ring
  · change sqAt _ (lU + k₃) + (M : ℂ) ^ 2 = _
    rw [sqAt, h3, e]; push_cast; ring

/-- **The closed loop in units of its mass.** -/
theorem loopVal_eq (hM : 0 < M) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    loopVal M (moms (castE q₁) (castE q₃) (castE l) r) (idxAt a u ρ) =
      (M : ℂ)⁻¹ ^ 5 * ringFour (M⁻¹ • q₁) (M⁻¹ • q₃) a u ρ (M⁻¹ • l) := by
  obtain ⟨v1, v2, v3⟩ := vecAt_loop q₁ q₃ l r
  obtain ⟨d1, d2, d3⟩ := lineVal_loop (M := M) q₁ q₃ l r
  have hp (v : Mom) (p : E4) (h : vecAt (moms (castE q₁) (castE q₃) (castE l) r) v =
      castE (l + p)) : factorMat gammaE (M : ℂ) (vecAt (moms (castE q₁) (castE q₃) (castE l) r))
        (idxAt a u ρ) (.prop v) = numE M (castE (l + p)) := by
    rw [← h]; rfl
  have w (i : Fin 5 → Fin 4) (p : Fin 5 → E4) := word_scale (G := fun j => gammaE (i j))
    (N := fun j => numE M (castE (l + p j))) (R := fun j => lineR 1 (M⁻¹ • l) (M⁻¹ • p j))
    (D := fun j => ((sqE (l + p j) + M ^ 2 : ℝ) : ℂ)) (c := (M : ℂ)⁻¹)
    (fun j => by
      have : 0 ≤ sqE (l + p j) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact Complex.ofReal_ne_zero.2 (by positivity))
    fun j => numE_scale hM l (p j)
  have w1 := w ![a 0, ρ, u, a 1, a 2] ![q₁, q₁, q₁, q₃, 0]
  have w2 := w ![a 0, a 1, ρ, u, a 2] ![q₁, q₃, q₃, q₃, 0]
  have w3 := w ![a 0, ρ, a 1, u, a 2] ![q₁, q₁, q₃, q₃, 0]
  have w4 := w ![a 0, a 1, a 2, u, ρ] ![q₁, q₃, 0, 0, 0]
  have g (q : ℕ) : factorMat gammaE (M : ℂ) (vecAt (moms (castE q₁) (castE q₃) (castE l) r))
      (idxAt a u ρ) (ix q) = gammaE (idxAt a u ρ q) := rfl
  simp only [loopVal, loops, wordMat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    List.sum_cons, List.sum_nil, hp _ _ v1, hp _ _ v2, hp _ _ v3, d1, d2, d3, g]
  simp only [Matrix.cons_val] at w1 w2 w3 w4
  simp only [ringFour, ringFive, Matrix.cons_val, smul_zero] at w1 w2 w3 w4 ⊢
  simp only [idxAt, List.getD_cons_zero, List.getD_cons_succ]
  push_cast at w1 w2 w3 w4 ⊢
  linear_combination -w1 - w2 - w3 + w4

/-- **The closed loop converges at real photon momenta**, for all values `i` of the indices. -/
theorem integrable_loopVal_index (hM : 0 < M) (i : ℕ → Fin 4) : Integrable fun l : E4 =>
    loopVal M (moms (castE q₁) (castE q₃) (castE l) r) i := by
  -- only the indices `0, …, 4` occur in the words
  have e (l : E4) : loopVal M (moms (castE q₁) (castE q₃) (castE l) r) i =
      loopVal M (moms (castE q₁) (castE q₃) (castE l) r) (idxAt ![i 0, i 1, i 2] (i 3) (i 4)) := rfl
  simp only [e, loopVal_eq _ _ _ _ hM]
  exact ((integrable_ringFour _ _ _ _ _).comp_smul (inv_ne_zero hM.ne')).const_mul _

/-- The closed loop with the photon indices `a`, the external photon `u` and the derivative `ρ`. -/
theorem integrable_loopVal (hM : 0 < M) (a : Fin 3 → Fin 4) (u ρ : Fin 4) : Integrable fun l : E4 =>
    loopVal M (moms (castE q₁) (castE q₃) (castE l) r) (idxAt a u ρ) :=
  integrable_loopVal_index q₁ q₃ r hM _

/-- **The part of the loop that is antisymmetric in `u, ρ`.** The photon momenta have the opposite
sign, since the electron carries `p + k` in the words. -/
theorem loopTensor_sub_swap (hM : 0 < M) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    (Real.pi : ℂ) ^ 2 * (loopTensor (M⁻¹ • -q₁) (M⁻¹ • -q₃) a u ρ -
      loopTensor (M⁻¹ • -q₁) (M⁻¹ • -q₃) a ρ u) =
    -(2 * (M : ℂ)) * ∫ l : E4, (loopVal M (moms (castE q₁) (castE q₃) (castE l) r) (idxAt a u ρ) -
      loopVal M (moms (castE q₁) (castE q₃) (castE l) r) (idxAt a ρ u)) := by
  have hc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hM.ne'
  set F : E4 → ℂ := fun q => ringFour (M⁻¹ • q₁) (M⁻¹ • q₃) a u ρ q -
    ringFour (M⁻¹ • q₁) (M⁻¹ • q₃) a ρ u q with hF
  have e1 : ∫ l : E4, (loopVal M (moms (castE q₁) (castE q₃) (castE l) r) (idxAt a u ρ) -
      loopVal M (moms (castE q₁) (castE q₃) (castE l) r) (idxAt a ρ u)) =
        (M : ℂ)⁻¹ * ∫ q, F q := by
    have h : ∀ l : E4, loopVal M (moms (castE q₁) (castE q₃) (castE l) r) (idxAt a u ρ) -
        loopVal M (moms (castE q₁) (castE q₃) (castE l) r) (idxAt a ρ u) =
          (M : ℂ)⁻¹ ^ 5 * F (M⁻¹ • l) := fun l => by
      rw [loopVal_eq _ _ _ _ hM, loopVal_eq _ _ _ _ hM, hF]; ring
    simp only [h]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg _ _ hM.le]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Complex.real_smul]
    push_cast
    field_simp
  have e2 : ∫ q, (ringFour (M⁻¹ • -q₁) (M⁻¹ • -q₃) a u ρ q -
      ringFour (M⁻¹ • -q₁) (M⁻¹ • -q₃) a ρ u q) = -∫ q, F q := by
    rw [← integral_neg_eq_self, ← integral_neg]
    refine integral_congr_ae (.of_forall fun q => ?_)
    simp only [smul_neg, ringFour_neg, hF]
    ring
  rw [loopTensor_sub_swap_one, e1, e2]
  field_simp

end Scale

end QED.FourLoop.LoopC

end
