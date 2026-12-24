/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEPCMat
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The change of a loop matrix when a block is decoupled

This file is independent of the family. `PPair` compares the matrix `M` and the linear form `V` of
a graph with `M'` and `V'`, where the momenta of a block (`I`) are decoupled from the others. The
changed lines have parameters at most `ai` and connect the block with outer chords (`O`), whose
parameters are at least `ao`. With `G = ai / ao`:

* `PPair.inv_sub`: the inverse changes by `√G / √(a r * a q)`;
* `PPair.mean_sub`: the means of the outer momenta change by `G`;
* `PPair.exp_sub`: the exponent `V · s` changes by `ai`;
* `PPair.det_sub`: the determinant changes by the factor `1 + O(√G)`.
-/

public section

namespace QED.ThreeLoopE.SetEPC

/-- The data of a block that is decoupled. -/
structure PPair (K ai ao : ℝ) (a : Fin 3 → ℝ) (M M' : Matrix (Fin 3) (Fin 3) ℝ)
    (V V' : Fin 3 → ℝ) (I O : Fin 3 → Bool) : Prop where
  m : PMat K a M
  m' : PMat K a M'
  ai_pos : 0 < ai
  ai_le : ai ≤ ao
  out : ∀ r, O r = true → ao ≤ a r
  disj : ∀ r, O r = true → I r = false
  dec : ∀ r s, I r ≠ I s → M' r s = 0
  supp : ∀ r s, M r s ≠ M' r s →
    (O r = true ∨ O s = true) ∧ (O r = true ∨ I r = true) ∧ (O s = true ∨ I s = true)
  dM : ∀ r s, |M r s - M' r s| ≤ K * ai
  V_le : ∀ q, |V q| ≤ K * a q
  V'_le : ∀ q, |V' q| ≤ K * a q
  suppV : ∀ q, V q ≠ V' q → O q = true ∨ I q = true
  dV : ∀ q, |V q - V' q| ≤ K * ai

/-- The constant of the perturbation bounds. -/
@[expose] def pC (K : ℝ) : ℝ := 1000 * (1 + pK K) ^ 4 * (1 + K) ^ 4

namespace PPair

variable {K ai ao : ℝ} {a : Fin 3 → ℝ} {M M' : Matrix (Fin 3) (Fin 3) ℝ} {V V' : Fin 3 → ℝ}
  {I O : Fin 3 → Bool} (h : PPair K ai ao a M M' V V' I O)
include h

theorem ao_pos : 0 < ao := h.ai_pos.trans_le h.ai_le

theorem inv_dec {r s : Fin 3} (hrs : I r ≠ I s) : pInv M' r s = 0 := by
  have z := h.dec
  have z01 := z 0 1; have z02 := z 0 2; have z12 := z 1 2
  have z10 := z 1 0; have z20 := z 2 0; have z21 := z 2 1
  rw [pInv, Matrix.adjugate_fin_three]
  cases h0 : I 0 <;> cases h1 : I 1 <;> cases h2 : I 2 <;>
    simp only [h0, h1, h2, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true,
      false_imp_iff, forall_const] at z01 z02 z12 z10 z20 z21 <;>
    fin_cases r <;> fin_cases s <;> simp_all

/-- The change of the inverse. -/
theorem inv_sub_eq (r q : Fin 3) : pInv M r q - pInv M' r q =
    -∑ u, ∑ v, pInv M r u * (M u v - M' u v) * pInv M' v q := by
  have e1 : ∑ u, ∑ v, pInv M r u * (M u v - M' u v) * pInv M' v q =
      ∑ v, (∑ u, pInv M r u * M u v) * pInv M' v q -
        ∑ u, pInv M r u * ∑ v, M' u v * pInv M' v q := by
    simp only [Fin.sum_univ_three]; ring
  rw [e1]
  simp only [h.m.inv_mul, h.m'.mul_inv]
  simp

private theorem G_nonneg : 0 ≤ ai / ao := div_nonneg h.ai_pos.le h.ao_pos.le

/-- An outer entry of an inverse, times a changed entry. -/
private theorem out_le {x : ℝ} {u : Fin 3} (hu : O u = true) (hx : |x| * a u ≤ pK K) :
    |x| * (K * ai) ≤ pK K * K * (ai / ao) := by
  have hK := h.m.K_pos; have := h.ao_pos; have := h.ai_pos
  have h1 : |x| * ao ≤ pK K := (mul_le_mul_of_nonneg_left (h.out u hu) (abs_nonneg _)).trans hx
  calc _ = |x| * ao * K * (ai / ao) := by field_simp
    _ ≤ _ := by gcongr

omit h in
private theorem sum_le {f : Fin 3 → Fin 3 → ℝ} {B : ℝ} (hf : ∀ u v, |f u v| ≤ B) :
    |∑ u, ∑ v, f u v| ≤ 9 * B := by
  calc _ ≤ ∑ u, ∑ v, |f u v| := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _u : Fin 3, ∑ _v : Fin 3, B := Finset.sum_le_sum fun u _ => Finset.sum_le_sum
        fun v _ => hf u v
    _ = _ := by simp; ring

/-- The columns of the block. -/
theorem inv_sub_in (r : Fin 3) {q : Fin 3} (hq : I q = true) :
    |pInv M r q - pInv M' r q| * a q ≤ 9 * (pK K ^ 2 * K * (ai / ao)) := by
  have hK := h.m.K_pos; have hP := h.m.pK_nonneg; have hG := h.G_nonneg
  have aq := h.m.pos q; have hai := h.ai_pos
  rw [h.inv_sub_eq, abs_neg, ← abs_of_pos aq, ← abs_mul, Finset.sum_mul]
  simp only [Finset.sum_mul]
  refine sum_le fun u v => ?_
  by_cases hv : I v = true
  · by_cases hM : M u v = M' u v
    · rw [hM]; simp; positivity
    have hu : O u = true := by
      rcases (h.supp u v hM).1 with h1 | h1
      · exact h1
      · rw [h.disj v h1] at hv; cases hv
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos aq, mul_assoc]
    calc _ ≤ |pInv M r u| * (K * ai) * (|pInv M' v q| * a q) := by gcongr; exact h.dM u v
      _ ≤ pK K * K * (ai / ao) * pK K := mul_le_mul (h.out_le hu (h.m.inv_le' r u))
        (h.m'.inv_le' v q) (by positivity) (by positivity)
      _ = _ := by ring
  · rw [h.inv_dec (by rw [hq]; exact hv)]; simp; positivity

/-- The rows outside the block. -/
theorem inv_sub_out {r : Fin 3} (hr : I r = false) (q : Fin 3) :
    |pInv M r q - pInv M' r q| * a q ≤ 162 * (pK K ^ 2 * (1 + pK K) * (1 + K) ^ 2 * (ai / ao)) := by
  have hK := h.m.K_pos; have hP := h.m.pK_nonneg; have hG := h.G_nonneg
  have aq := h.m.pos q; have hai := h.ai_pos
  have hB : 9 * (pK K ^ 2 * K * (ai / ao)) * (2 * K) * pK K ≤
      18 * (pK K ^ 2 * (1 + pK K) * (1 + K) ^ 2 * (ai / ao)) := by
    have : K * K ≤ (1 + K) ^ 2 := by nlinarith
    calc _ = 18 * (pK K ^ 2 * pK K * (K * K) * (ai / ao)) := by ring
      _ ≤ _ := by gcongr; linarith
  have hB' : pK K * K * (ai / ao) * pK K ≤
      18 * (pK K ^ 2 * (1 + pK K) * (1 + K) ^ 2 * (ai / ao)) := by
    have h1 : K ≤ (1 + K) ^ 2 := by nlinarith
    calc _ = 1 * (pK K ^ 2 * 1 * K * (ai / ao)) := by ring
      _ ≤ _ := by gcongr <;> linarith
  rw [h.inv_sub_eq, abs_neg, ← abs_of_pos aq, ← abs_mul, Finset.sum_mul]
  simp only [Finset.sum_mul]
  refine (sum_le (B := 18 * (pK K ^ 2 * (1 + pK K) * (1 + K) ^ 2 * (ai / ao)))
    fun u v => ?_).trans (le_of_eq (by ring))
  by_cases hM : M u v = M' u v
  · rw [hM]; simp; positivity
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos aq, mul_assoc]
  by_cases hu : O u = true
  · refine le_trans ?_ hB'
    calc _ ≤ |pInv M r u| * (K * ai) * (|pInv M' v q| * a q) := by gcongr; exact h.dM u v
      _ ≤ _ := mul_le_mul (h.out_le hu (h.m.inv_le' r u))
        (h.m'.inv_le' v q) (by positivity) (by positivity)
  · have hI : I u = true := (h.supp u v hM).2.1.resolve_left hu
    have h1 := h.inv_sub_in r hI
    rw [h.inv_dec (r := r) (s := u) (by rw [hr, hI]; simp), sub_zero] at h1
    have h2 : |M u v - M' u v| ≤ 2 * K * a u := by
      have := abs_sub (M u v) (M' u v)
      linarith [h.m.up u v, h.m'.up u v]
    refine le_trans ?_ hB
    calc _ ≤ |pInv M r u| * (2 * K * a u) * (|pInv M' v q| * a q) := by gcongr
      _ = |pInv M r u| * a u * (2 * K) * (|pInv M' v q| * a q) := by ring
      _ ≤ _ := by
        gcongr
        exact h.m'.inv_le' v q

private theorem pC_ge {n m : ℕ} (hn : n ≤ 4) (hm : m ≤ 4) :
    1000 * ((1 + pK K) ^ n * (1 + K) ^ m) ≤ pC K := by
  have hK := h.m.K_pos; have hP := h.m.pK_nonneg
  unfold pC
  rw [mul_assoc]
  gcongr <;> linarith

/-- **The change of the inverse.** -/
theorem inv_sub (r q : Fin 3) : |pInv M r q - pInv M' r q| * (√(a r) * √(a q)) ≤
    pC K * √(ai / ao) := by
  have hK := h.m.K_pos; have hP := h.m.pK_nonneg; have hG := h.G_nonneg
  obtain ⟨X, hX⟩ : ∃ X, X = 162 * (pK K ^ 2 * (1 + pK K) * (1 + K) ^ 2 * (ai / ao)) := ⟨_, rfl⟩
  have hin : 9 * (pK K ^ 2 * K * (ai / ao)) ≤ X := by
    have h1 : K ≤ (1 + K) ^ 2 := by nlinarith
    rw [hX]
    calc _ ≤ 162 * (pK K ^ 2 * 1 * K * (ai / ao)) := by
          have : 0 ≤ pK K ^ 2 * K * (ai / ao) := by positivity
          linarith
      _ ≤ _ := by gcongr; linarith
  have b2 : ∀ r q, |pInv M r q - pInv M' r q| * a q ≤ 2 * pK K := fun r q => by
    have := mul_le_mul_of_nonneg_right (abs_sub (pInv M r q) (pInv M' r q)) (h.m.pos q).le
    linarith [h.m.inv_le' r q, h.m'.inv_le' r q]
  have sy : ∀ r q, pInv M r q - pInv M' r q = pInv M q r - pInv M' q r := fun r q => by
    rw [h.m.inv_symm, h.m'.inv_symm]
  have key : (|pInv M r q - pInv M' r q| * a q) * (|pInv M r q - pInv M' r q| * a r) ≤
      X * (2 * pK K) := by
    have n1 := mul_nonneg (abs_nonneg (pInv M r q - pInv M' r q)) (h.m.pos r).le
    have n2 := mul_nonneg (abs_nonneg (pInv M r q - pInv M' r q)) (h.m.pos q).le
    have b3 := b2 q r; rw [← sy] at b3
    by_cases hq : I q = true
    · have h1 := (h.inv_sub_in r hq).trans hin
      exact mul_le_mul h1 b3 n1 (n2.trans h1)
    by_cases hr : I r = true
    · have h1 := (h.inv_sub_in q hr).trans hin
      rw [← sy] at h1
      rw [mul_comm]
      exact mul_le_mul h1 (b2 r q) n2 (n1.trans h1)
    · have h1 := h.inv_sub_out (by simpa using hr) q
      rw [← hX] at h1
      exact mul_le_mul h1 b3 n1 (n2.trans h1)
  refine abs_le_of_sq_le_sq' ?_ (by unfold pC; positivity) |>.2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (h.m.pos r).le, Real.sq_sqrt (h.m.pos q).le,
    Real.sq_sqrt hG]
  have c := h.pC_ge (n := 2) (m := 1) (by simp) (by simp)
  calc _ = (|pInv M r q - pInv M' r q| * a q) * (|pInv M r q - pInv M' r q| * a r) := by ring
    _ ≤ _ := key
    _ = 324 * (pK K ^ 3 * (1 + pK K) * (1 + K) ^ 2) * (ai / ao) := by rw [hX]; ring
    _ ≤ (1000 * ((1 + pK K) ^ 2 * (1 + K) ^ 1)) ^ 2 * (ai / ao) := by
      have : pK K ^ 3 ≤ (1 + pK K) ^ 3 := by gcongr; linarith
      have h3 : 0 ≤ (1 + pK K) ^ 4 * (1 + K) ^ 2 := by positivity
      gcongr
      calc _ ≤ 324 * ((1 + pK K) ^ 3 * (1 + pK K) * (1 + K) ^ 2) := by gcongr
        _ = 324 * ((1 + pK K) ^ 4 * (1 + K) ^ 2) := by ring
        _ ≤ 1000000 * ((1 + pK K) ^ 4 * (1 + K) ^ 2) := by linarith
        _ = _ := by ring
    _ ≤ _ := by gcongr

/-- **The change of the outer means.** -/
theorem mean_sub {r : Fin 3} (hr : I r = false) :
    |pMean M V r - pMean M' V' r| ≤ pC K * (ai / ao) := by
  have hK := h.m.K_pos; have hP := h.m.pK_nonneg; have hG := h.G_nonneg; have hai := h.ai_pos
  have e : pMean M V r - pMean M' V' r =
      ∑ q, ((pInv M r q - pInv M' r q) * V q + pInv M' r q * (V q - V' q)) := by
    simp only [pMean, Fin.sum_univ_three]; ring
  rw [e]
  have b : ∀ q ∈ Finset.univ, |(pInv M r q - pInv M' r q) * V q + pInv M' r q * (V q - V' q)| ≤
      163 * ((1 + pK K) ^ 3 * (1 + K) ^ 3) * (ai / ao) := fun q _ => by
    refine (abs_add_le _ _).trans ?_
    have h1 : |(pInv M r q - pInv M' r q) * V q| ≤
        162 * ((1 + pK K) ^ 3 * (1 + K) ^ 3) * (ai / ao) := by
      rw [abs_mul]
      calc _ ≤ |pInv M r q - pInv M' r q| * (K * a q) := by gcongr; exact h.V_le q
        _ = |pInv M r q - pInv M' r q| * a q * K := by ring
        _ ≤ 162 * (pK K ^ 2 * (1 + pK K) * (1 + K) ^ 2 * (ai / ao)) * K :=
          mul_le_mul_of_nonneg_right (h.inv_sub_out hr q) hK.le
        _ ≤ 162 * ((1 + pK K) ^ 2 * (1 + pK K) * (1 + K) ^ 2 * (ai / ao)) * (1 + K) := by
          gcongr <;> linarith
        _ = _ := by ring
    have h2 : |pInv M' r q * (V q - V' q)| ≤ ((1 + pK K) ^ 3 * (1 + K) ^ 3) * (ai / ao) := by
      by_cases hV : V q = V' q
      · rw [hV]; simp; positivity
      by_cases hq : I q = true
      · rw [h.inv_dec (by rw [hr, hq]; simp)]; simp; positivity
      have hO := (h.suppV q hV).resolve_right hq
      rw [abs_mul]
      calc _ ≤ |pInv M' r q| * (K * ai) := by gcongr; exact h.dV q
        _ ≤ pK K * K * (ai / ao) := h.out_le hO (h.m'.inv_le' r q)
        _ ≤ (1 + pK K) ^ 3 * (1 + K) ^ 3 * (ai / ao) := by
          gcongr
          · exact (by linarith : pK K ≤ 1 + pK K).trans (le_self_pow₀ (by linarith) (by simp))
          · exact (by linarith : K ≤ 1 + K).trans (le_self_pow₀ (by linarith) (by simp))
    linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ b).trans ?_)
  have c := mul_le_mul_of_nonneg_right (h.pC_ge (n := 3) (m := 3) (by simp) (by simp)) hG
  have h3 : 0 ≤ (1 + pK K) ^ 3 * (1 + K) ^ 3 * (ai / ao) := by positivity
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  linarith

/-- **The change of the exponent.** -/
theorem exp_sub : |∑ q, V q * pMean M V q - ∑ q, V' q * pMean M' V' q| ≤ pC K * ai := by
  have hK := h.m.K_pos; have hP := h.m.pK_nonneg; have hai := h.ai_pos
  have e : ∑ q, V q * pMean M V q - ∑ q, V' q * pMean M' V' q =
      ∑ q, (V q - V' q) * (pMean M V q + pMean M' V' q) -
        ∑ u, ∑ v, pMean M' V' u * (M u v - M' u v) * pMean M V v := by
    have e1 : ∑ u, ∑ v, pMean M' V' u * (M u v - M' u v) * pMean M V v =
        ∑ u, pMean M' V' u * ∑ v, M u v * pMean M V v -
          ∑ v, (∑ u, M' v u * pMean M' V' u) * pMean M V v := by
      have y := h.m'.symm
      simp only [Fin.sum_univ_three, y 1 0, y 2 0, y 2 1]; ring
    rw [e1]
    simp only [h.m.mul_mean, h.m'.mul_mean, Fin.sum_univ_three]
    ring
  have b := h.m.mean_le h.V_le
  have b' := h.m'.mean_le h.V'_le
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 3 * (pK K * K) := ⟨_, rfl⟩
  rw [← hZ] at b b'
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  have h1 : |∑ q, (V q - V' q) * (pMean M V q + pMean M' V' q)| ≤ 3 * (K * ai * (2 * Z)) := by
    have : ∀ q ∈ Finset.univ, |(V q - V' q) * (pMean M V q + pMean M' V' q)| ≤
        K * ai * (2 * Z) := fun q _ => by
      rw [abs_mul]
      gcongr
      · exact h.dV q
      · linarith [abs_add_le (pMean M V q) (pMean M' V' q), b q, b' q]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ this).trans ?_)
    simp
  have h2 : |∑ u, ∑ v, pMean M' V' u * (M u v - M' u v) * pMean M V v| ≤
      9 * (Z * (K * ai) * Z) := sum_le fun u v => by
    rw [abs_mul, abs_mul]
    gcongr
    exacts [b' u, h.dM u v, b v]
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
  have c := mul_le_mul_of_nonneg_right (h.pC_ge (n := 2) (m := 3) (by simp) (by simp)) hai.le
  refine le_trans ?_ c
  rw [hZ]
  have g1 : pK K * K ^ 2 ≤ (1 + pK K) ^ 2 * (1 + K) ^ 3 := by
    have a1 : pK K ≤ (1 + pK K) ^ 2 := by nlinarith
    have a2 : K ^ 2 ≤ (1 + K) ^ 3 := by nlinarith [pow_pos hK 2, pow_pos hK 3]
    gcongr
  have g2 : pK K ^ 2 * K ^ 3 ≤ (1 + pK K) ^ 2 * (1 + K) ^ 3 := by gcongr <;> linarith
  calc _ = (18 * (pK K * K ^ 2) + 81 * (pK K ^ 2 * K ^ 3)) * ai := by ring
    _ ≤ (18 * ((1 + pK K) ^ 2 * (1 + K) ^ 3) + 81 * ((1 + pK K) ^ 2 * (1 + K) ^ 3)) * ai := by
      gcongr
    _ ≤ _ := by
      gcongr
      have : 0 ≤ (1 + pK K) ^ 2 * (1 + K) ^ 3 := by positivity
      linarith

omit h in
private theorem tri_sub {x y z x' y' z' A B C D : ℝ} (hD : 0 ≤ D) (hx : |x| ≤ A) (hy : |y| ≤ B)
    (hz : |z| ≤ C) (hx' : |x'| ≤ A) (hy' : |y'| ≤ B) (dx : |x - x'| ≤ D * A)
    (dy : |y - y'| ≤ D * B) (dz : |z - z'| ≤ D * C) :
    |x * y * z - x' * y' * z'| ≤ 3 * D * (A * B * C) := by
  have hA := (abs_nonneg _).trans hx; have hB := (abs_nonneg _).trans hy
  have hC := (abs_nonneg _).trans hz
  have e : x * y * z - x' * y' * z' =
      (x - x') * y * z + x' * (y - y') * z + x' * y' * (z - z') := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  simp only [abs_mul]
  have h1 : |x - x'| * |y| * |z| ≤ D * A * B * C := by gcongr
  have h2 : |x'| * |y - y'| * |z| ≤ A * (D * B) * C := by gcongr
  have h3 : |x'| * |y'| * |z - z'| ≤ A * B * (D * C) := by gcongr
  linarith

/-- **The change of the determinant.** -/
theorem det_sub : |M.det - M'.det| ≤ pC K * √(ai / ao) * (a 0 * a 1 * a 2) := by
  have hK := h.m.K_pos; have hP := h.m.pK_nonneg; have hG := h.G_nonneg; have hai := h.ai_pos
  have hao := h.ao_pos
  have p := h.m.pos
  have sz : ∀ {N : Matrix (Fin 3) (Fin 3) ℝ}, PMat K a N → ∀ u v,
      |N u v| ≤ K * (√(a u) * √(a v)) := fun {N} hN u v => by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, mul_pow, Real.sq_sqrt (p u).le, Real.sq_sqrt (p v).le]
    have h1 := hN.up u v
    have h2 := hN.up v u; rw [hN.symm] at h2
    calc _ = |N u v| * |N u v| := sq _
      _ ≤ K * a u * (K * a v) := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hK.le (p u).le)
      _ = _ := by ring
  have ds : ∀ u v, |M u v - M' u v| ≤ 2 * √(ai / ao) * (K * (√(a u) * √(a v))) := fun u v => by
    by_cases hM : M u v = M' u v
    · rw [hM, sub_self, abs_zero]; positivity
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hG, Real.sq_sqrt (p u).le,
      Real.sq_sqrt (p v).le]
    have b1 : ∀ u v, |M u v - M' u v| ≤ 2 * (K * a u) := fun u v => by
      linarith [abs_sub (M u v) (M' u v), h.m.up u v, h.m'.up u v]
    have b2 := b1 v u
    rw [h.m.symm, h.m'.symm] at b2
    have g : ∀ {x : ℝ}, ao ≤ x → ai ≤ ai / ao * x := fun {x} hx => by
      calc ai = ai / ao * ao := by field_simp
        _ ≤ _ := by gcongr
    have pu := p u; have pv := p v
    rcases (h.supp u v hM).1 with hu | hv
    · calc _ = |M u v - M' u v| * |M u v - M' u v| := sq _
        _ ≤ K * (ai / ao * a u) * (2 * (K * a v)) := by
          refine mul_le_mul ((h.dM u v).trans ?_) b2 (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left (g (h.out u hu)) hK.le
        _ ≤ _ := by
          have : 0 ≤ ai / ao * (K ^ 2 * (a u * a v)) := by positivity
          linarith
    · calc _ = |M u v - M' u v| * |M u v - M' u v| := sq _
        _ ≤ K * (ai / ao * a v) * (2 * (K * a u)) := by
          refine mul_le_mul ((h.dM u v).trans ?_) (b1 u v) (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left (g (h.out v hv)) hK.le
        _ ≤ _ := by
          have : 0 ≤ ai / ao * (K ^ 2 * (a u * a v)) := by positivity
          linarith
  have t : ∀ u v w u' v' w' : Fin 3, √(a u) * √(a u') * (√(a v) * √(a v')) *
      (√(a w) * √(a w')) = a 0 * a 1 * a 2 →
      |M u u' * M v v' * M w w' - M' u u' * M' v v' * M' w w'| ≤
        6 * √(ai / ao) * K ^ 3 * (a 0 * a 1 * a 2) := fun u v w u' v' w' e => by
    refine (tri_sub (by positivity) (sz h.m u u') (sz h.m v v') (sz h.m w w') (sz h.m' u u')
      (sz h.m' v v') (ds u u') (ds v v') (ds w w')).trans (le_of_eq ?_)
    rw [← e]; ring
  have q0 := Real.mul_self_sqrt (p 0).le; have q1 := Real.mul_self_sqrt (p 1).le
  have q2 := Real.mul_self_sqrt (p 2).le
  have f : √(a 0) * √(a 0) * (√(a 1) * √(a 1)) * (√(a 2) * √(a 2)) = a 0 * a 1 * a 2 := by
    rw [q0, q1, q2]
  have t1 := t 0 1 2 0 1 2 (by rw [← f])
  have t2 := t 0 1 2 0 2 1 (by rw [← f]; ring)
  have t3 := t 0 1 2 1 0 2 (by rw [← f]; ring)
  have t4 := t 0 1 2 1 2 0 (by rw [← f]; ring)
  have t5 := t 0 1 2 2 0 1 (by rw [← f]; ring)
  have t6 := t 0 1 2 2 1 0 (by rw [← f]; ring)
  have c := h.pC_ge (n := 0) (m := 3) (by simp) (by simp)
  have k3 : K ^ 3 ≤ (1 + K) ^ 3 := by gcongr; linarith
  have fin : 36 * √(ai / ao) * K ^ 3 * (a 0 * a 1 * a 2) ≤
      pC K * √(ai / ao) * (a 0 * a 1 * a 2) := by
    have := p 0; have := p 1; have := p 2
    have n : 0 ≤ √(ai / ao) := Real.sqrt_nonneg _
    have : 36 * K ^ 3 ≤ pC K := by
      have : 0 ≤ (1 + K) ^ 3 := by positivity
      linarith
    calc _ = 36 * K ^ 3 * √(ai / ao) * (a 0 * a 1 * a 2) := by ring
      _ ≤ _ := by gcongr
  refine le_trans ?_ fin
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  rw [abs_le] at t1 t2 t3 t4 t5 t6 ⊢
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2]

end PPair

end QED.ThreeLoopE.SetEPC
