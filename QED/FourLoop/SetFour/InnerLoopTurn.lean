/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerLoop
import QED.Integration.LoopWickEnergyPolynomial
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Group IV(d): the rotation of the loop energy, and bounds of the words

* `word_poly`: a word of four propagators is a polynomial of degree four in the loop energy;
* `turn_word`: the rotation of the energy in `∫ dt N(t) / (-t² + w)⁴` for `Im w < 0`;
* `entrySize`: the sum of the absolute values of the entries of a spin matrix, with the bounds
  `word_entrySize` and `word_entrySize_sub` of a word and of the difference of two words.
-/

@[expose] public section

open Complex MeasureTheory Matrix

namespace QED.FourLoop.InnerLight

/-! ### The numerator as a polynomial in the energy -/

theorem word_poly (H A : Fin 4 → Spin) (B : Spin) : ∃ a : Fin 5 → ℂ, ∀ z : ℂ,
    ringWord H (fun j => A j + z • B) = ∑ i, a i * z ^ (i : ℕ) := by
  let W (a b c d : Spin) : ℂ := trace (H 0 * a * H 1 * b * H 2 * c * H 3 * d)
  refine ⟨![W (A 0) (A 1) (A 2) (A 3),
    W B (A 1) (A 2) (A 3) + W (A 0) B (A 2) (A 3) + W (A 0) (A 1) B (A 3) + W (A 0) (A 1) (A 2) B,
    W B B (A 2) (A 3) + W B (A 1) B (A 3) + W B (A 1) (A 2) B + W (A 0) B B (A 3) +
      W (A 0) B (A 2) B + W (A 0) (A 1) B B,
    W B B B (A 3) + W B B (A 2) B + W B (A 1) B B + W (A 0) B B B, W B B B B], fun z => ?_⟩
  simp only [Fin.sum_univ_five, Matrix.cons_val]
  simp only [ringWord, W, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, trace_add, trace_smul,
    smul_eq_mul, smul_add]
  simp
  ring

/-! ### The rotation -/

open MvPolynomial in
/-- The rotation of the energy for a numerator of degree four. -/
theorem turn_poly (a : Fin 5 → ℂ) {w : ℂ} (hw : w.im < 0) :
    Integrable (fun t : ℝ => (∑ i, a i * (t : ℂ) ^ (i : ℕ)) * ((-(t : ℂ) ^ 2 + w) ^ 4)⁻¹) ∧
    Integrable (fun t : ℝ => (∑ i, a i * (I * (t : ℂ)) ^ (i : ℕ)) * (((t : ℂ) ^ 2 + w) ^ 4)⁻¹) ∧
    ∫ t : ℝ, (∑ i, a i * (t : ℂ) ^ (i : ℕ)) * ((-(t : ℂ) ^ 2 + w) ^ 4)⁻¹ =
      I * ∫ t : ℝ, (∑ i, a i * (I * (t : ℂ)) ^ (i : ℕ)) * (((t : ℂ) ^ 2 + w) ^ 4)⁻¹ := by
  let P : MvPolynomial (Fin 1) ℂ := ∑ i, C (a i) * X 0 ^ (i : ℕ)
  have hP : P.totalDegree ≤ 4 := by
    refine totalDegree_finsetSum_le fun i _ => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, totalDegree_X_pow]
    omega
  have hA : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := PosDef.one
  have hn : P.totalDegree + 1 < 2 * 4 := by omega
  have h1 := QED.Integration.LoopWick.integrable_eval_mul_inv_neg_quadratic_loopWick hA hw P hn
  have h2 := QED.Integration.LoopWick.integrable_eval_I_mul_inv_quadratic_loopWick hA hw P hn
  have h3 := QED.Integration.LoopWick.integral_eval_inv_neg_quadratic_wick_loopWick hA hw P hn
  have hm := volume_preserving_funUnique (Fin 1) ℝ
  have he := (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
  have e1 : (fun t : Fin 1 → ℝ => eval (fun j => (t j : ℂ)) P *
      ((-((t ⬝ᵥ (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ t : ℝ) : ℂ) + w) ^ 4)⁻¹) =
      (fun t : ℝ => (∑ i, a i * (t : ℂ) ^ (i : ℕ)) * ((-(t : ℂ) ^ 2 + w) ^ 4)⁻¹) ∘
        MeasurableEquiv.funUnique (Fin 1) ℝ := by
    funext t
    simp [P, dotProduct, sq]
  have e2 : (fun t : Fin 1 → ℝ => eval (fun j => I * (t j : ℂ)) P *
      ((((t ⬝ᵥ (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ t : ℝ) : ℂ) + w) ^ 4)⁻¹) =
      (fun t : ℝ => (∑ i, a i * (I * (t : ℂ)) ^ (i : ℕ)) * (((t : ℂ) ^ 2 + w) ^ 4)⁻¹) ∘
        MeasurableEquiv.funUnique (Fin 1) ℝ := by
    funext t
    simp [P, dotProduct, sq]
  rw [e1] at h1
  rw [e2] at h2
  rw [e1, e2, pow_one] at h3
  refine ⟨(hm.integrable_comp_emb he).mp h1, (hm.integrable_comp_emb he).mp h2, ?_⟩
  have h4 := hm.integral_comp he fun t : ℝ =>
    (∑ i, a i * (t : ℂ) ^ (i : ℕ)) * ((-(t : ℂ) ^ 2 + w) ^ 4)⁻¹
  have h5 := hm.integral_comp he fun t : ℝ =>
    (∑ i, a i * (I * (t : ℂ)) ^ (i : ℕ)) * (((t : ℂ) ^ 2 + w) ^ 4)⁻¹
  rw [← h4, ← h5]
  exact h3

/-- **The rotation of the energy** in a word of four propagators. -/
theorem turn_word (H A : Fin 4 → Spin) (B : Spin) {w : ℂ} (hw : w.im < 0) :
    Integrable (fun t : ℝ => ringWord H (fun j => A j + (t : ℂ) • B) *
      ((-(t : ℂ) ^ 2 + w) ^ 4)⁻¹) ∧
    Integrable (fun t : ℝ => ringWord H (fun j => A j + (I * (t : ℂ)) • B) *
      (((t : ℂ) ^ 2 + w) ^ 4)⁻¹) ∧
    ∫ t : ℝ, ringWord H (fun j => A j + (t : ℂ) • B) * ((-(t : ℂ) ^ 2 + w) ^ 4)⁻¹ =
      I * ∫ t : ℝ, ringWord H (fun j => A j + (I * (t : ℂ)) • B) *
        (((t : ℂ) ^ 2 + w) ^ 4)⁻¹ := by
  obtain ⟨a, ha⟩ := word_poly H A B
  simp only [ha]
  exact turn_poly a hw

/-! ### The size of a matrix -/

/-- The sum of the absolute values of the entries. -/
noncomputable def entrySize (A : Spin) : ℝ := ∑ i, ∑ j, ‖A i j‖

theorem entrySize_nonneg (A : Spin) : 0 ≤ entrySize A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem entrySize_add (A B : Spin) : entrySize (A + B) ≤ entrySize A + entrySize B := by
  simp only [entrySize, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => norm_add_le _ _

theorem entrySize_sub (A B : Spin) : entrySize (A - B) ≤ entrySize A + entrySize B := by
  simp only [entrySize, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => norm_sub_le _ _

theorem entrySize_smul (a : ℂ) (A : Spin) : entrySize (a • A) = ‖a‖ * entrySize A := by
  simp [entrySize, Finset.mul_sum]

theorem entrySize_sum {ι : Type*} (s : Finset ι) (A : ι → Spin) :
    entrySize (∑ i ∈ s, A i) ≤ ∑ i ∈ s, entrySize (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [entrySize]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (entrySize_add _ _).trans (by linarith)

theorem entrySize_mul (A B : Spin) : entrySize (A * B) ≤ entrySize A * entrySize B := by
  have h (i j : Fin 4) : ‖(A * B) i j‖ ≤ ∑ k, ‖A i k‖ * ‖B k j‖ := by
    rw [Matrix.mul_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_mul_le _ _)
  calc entrySize (A * B) ≤ ∑ i, ∑ j, ∑ k, ‖A i k‖ * ‖B k j‖ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = ∑ i, ∑ k, ‖A i k‖ * ∑ j, ‖B k j‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i, ∑ k, ‖A i k‖ * entrySize B := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact Finset.single_le_sum (f := fun k => ∑ j, ‖B k j‖)
          (fun k _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ k)
    _ = _ := by simp only [entrySize, Finset.sum_mul]

theorem trace_entrySize (A : Spin) : ‖trace A‖ ≤ entrySize A := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact Finset.single_le_sum (f := fun j => ‖A i j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)

theorem continuous_entrySize : Continuous entrySize := by
  unfold entrySize
  fun_prop

/-- The bound of a word by the sizes of its matrices. -/
theorem word_entrySize (H S : Fin 4 → Spin) :
    ‖ringWord H S‖ ≤ (∏ j, entrySize (H j)) * ∏ j, entrySize (S j) := by
  have h (A B C : Spin) {x : ℝ} (hx : entrySize A ≤ x) :
      entrySize (A * B * C) ≤ x * entrySize B * entrySize C := by
    refine (entrySize_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (entrySize_nonneg _))
    exact (entrySize_mul _ _).trans (mul_le_mul_of_nonneg_right hx (entrySize_nonneg _))
  refine (trace_entrySize _).trans ((h _ (H 3) (S 3) (h _ (H 2) (S 2) (h _ (H 1) (S 1)
    (entrySize_mul (H 0) (S 0))))).trans (le_of_eq ?_))
  simp only [Fin.prod_univ_four]
  ring

/-- The bound of a word whose four matrices have the size at most `b`. -/
theorem word_entrySize_le (H : Fin 4 → Spin) {S : Fin 4 → Spin} {b : ℝ}
    (h : ∀ j, entrySize (S j) ≤ b) :
    ‖ringWord H S‖ ≤ (∏ j, entrySize (H j)) * b ^ 4 := by
  refine (word_entrySize H S).trans (mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun j _ => entrySize_nonneg _))
  calc ∏ j, entrySize (S j) ≤ ∏ _j : Fin 4, b := by
        gcongr with j
        · exact fun j _ => entrySize_nonneg _
        · exact h j
    _ = b ^ 4 := by simp

/-- The bound of the difference of two words. -/
theorem word_entrySize_sub (H : Fin 4 → Spin) {S T : Fin 4 → Spin} {b d : ℝ}
    (hS : ∀ j, entrySize (S j) ≤ b) (hT : ∀ j, entrySize (T j) ≤ b)
    (hd : ∀ j, entrySize (S j - T j) ≤ d) :
    ‖ringWord H S - ringWord H T‖ ≤ 4 * ((∏ j, entrySize (H j)) * (d * b ^ 3)) := by
  have hb : 0 ≤ b := (entrySize_nonneg _).trans (hS 0)
  have hd0 : 0 ≤ d := (entrySize_nonneg _).trans (hd 0)
  have hH : 0 ≤ ∏ j, entrySize (H j) := Finset.prod_nonneg fun j _ => entrySize_nonneg _
  have key (V : Fin 4 → Spin) (i : Fin 4) (hi : entrySize (V i) ≤ d)
      (h : ∀ j, j ≠ i → entrySize (V j) ≤ b) :
      ‖ringWord H V‖ ≤ (∏ j, entrySize (H j)) * (d * b ^ 3) := by
    refine (word_entrySize H V).trans (mul_le_mul_of_nonneg_left ?_ hH)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine mul_le_mul hi ?_ (Finset.prod_nonneg fun j _ => entrySize_nonneg _) hd0
    calc ∏ j ∈ Finset.univ.erase i, entrySize (V j) ≤ ∏ _j ∈ Finset.univ.erase i, b := by
          gcongr with j hj
          · exact fun j _ => entrySize_nonneg _
          · exact h j (Finset.ne_of_mem_erase hj)
      _ = b ^ 3 := by simp
  have e : ringWord H S - ringWord H T = ringWord H ![S 0 - T 0, S 1, S 2, S 3] +
      ringWord H ![T 0, S 1 - T 1, S 2, S 3] + ringWord H ![T 0, T 1, S 2 - T 2, S 3] +
      ringWord H ![T 0, T 1, T 2, S 3 - T 3] := by
    simp only [ringWord, Matrix.cons_val, mul_sub, sub_mul, trace_sub]
    ring
  have h0 := key ![S 0 - T 0, S 1, S 2, S 3] 0 (hd 0) (by
    intro j hj; fin_cases j <;> first | exact absurd rfl hj | exact hS _)
  have h1 := key ![T 0, S 1 - T 1, S 2, S 3] 1 (hd 1) (by
    intro j hj; fin_cases j <;> first | exact absurd rfl hj | exact hS _ | exact hT _)
  have h2 := key ![T 0, T 1, S 2 - T 2, S 3] 2 (hd 2) (by
    intro j hj; fin_cases j <;> first | exact absurd rfl hj | exact hS _ | exact hT _)
  have h3 := key ![T 0, T 1, T 2, S 3 - T 3] 3 (hd 3) (by
    intro j hj; fin_cases j <;> first | exact absurd rfl hj | exact hT _)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h4 := (norm_add_le (ringWord H ![S 0 - T 0, S 1, S 2, S 3] +
    ringWord H ![T 0, S 1 - T 1, S 2, S 3]) (ringWord H ![T 0, T 1, S 2 - T 2, S 3]))
  have h5 := norm_add_le (ringWord H ![S 0 - T 0, S 1, S 2, S 3])
    (ringWord H ![T 0, S 1 - T 1, S 2, S 3])
  linarith

end QED.FourLoop.InnerLight

end
