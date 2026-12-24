/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Loop matrices comparable with a diagonal form

This file is independent of the family. In the momenta of the three chords of an ordered chart the
matrix `M` of the quadratic form of a three-loop graph is comparable with the diagonal form of the
chord parameters `a₀ ≥ a₁ ≥ a₂`, and its entries satisfy `|M r s| ≤ K min (a r) (a s)` (`PMat`).

* `PMat.det_ge`, `PMat.det_le`: the determinant is comparable with `a₀ a₁ a₂`;
* `PMat.inv_le`: the entries of the inverse are at most `C / max (a r) (a s)`;
* `PMat.mean_le`, `PMat.mean_sq`: bounds for the solution `s` of `M s = V`;
* `PMat.inv_sub`, `PMat.mean_sub`: the change of the inverse and of the solution if `M` and `V`
  change.
-/

public section

namespace QED.ThreeLoopE.SetEPC

open Matrix

/-- The matrix `M` is comparable with the diagonal form `a`, up to the constant `K`. -/
structure PMat (K : ℝ) (a : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  one_le : 1 ≤ K
  pos : ∀ r, 0 < a r
  le₀₁ : a 1 ≤ a 0
  le₁₂ : a 2 ≤ a 1
  symm : ∀ r s, M r s = M s r
  low : ∀ v : Fin 3 → ℝ, ∑ r, a r * v r ^ 2 ≤ K * ∑ r, ∑ s, M r s * v r * v s
  up : ∀ r s, |M r s| ≤ K * a r

namespace PMat

variable {K : ℝ} {a : Fin 3 → ℝ} {M M' : Matrix (Fin 3) (Fin 3) ℝ} (h : PMat K a M)
  (h' : PMat K a M')
include h

theorem K_pos : 0 < K := zero_lt_one.trans_le h.one_le

/-- The determinant is bounded below by the product of the chords. -/
theorem det_ge : a 0 * a 1 * a 2 ≤ K ^ 3 * M.det := by
  have hK := h.K_pos
  have p0 := h.pos 0; have p1 := h.pos 1; have p2 := h.pos 2
  have s1 := h.symm 1 0; have s2 := h.symm 2 0; have s3 := h.symm 2 1
  have l0 := h.low ![1, 0, 0]
  have l1 := h.low ![-M 0 1, M 0 0, 0]
  have l2 := h.low ![M 0 1 * M 1 2 - M 0 2 * M 1 1, M 0 1 * M 0 2 - M 0 0 * M 1 2,
    M 0 0 * M 1 1 - M 0 1 ^ 2]
  simp only [Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons,
    s1, s2, s3] at l0 l1 l2
  have hdet : M.det = M 0 0 * M 1 1 * M 2 2 + 2 * (M 0 1 * M 1 2 * M 0 2) - M 0 0 * M 1 2 ^ 2 -
      M 0 1 ^ 2 * M 2 2 - M 0 2 ^ 2 * M 1 1 := by
    rw [det_fin_three, s1, s2, s3]; ring
  have m0 : a 0 ≤ K * M 0 0 := by linarith
  have q0 : 0 < M 0 0 := pos_of_mul_pos_right (p0.trans_le m0) hK.le
  obtain ⟨D, hD⟩ : ∃ D, D = M 0 0 * M 1 1 - M 0 1 ^ 2 := ⟨_, rfl⟩
  have m1 : a 1 * M 0 0 ≤ K * D := by
    refine le_of_mul_le_mul_right ?_ q0
    have : 0 ≤ a 0 * M 0 1 ^ 2 := by positivity
    rw [hD]; nlinarith
  have q1 : 0 < D := pos_of_mul_pos_right ((mul_pos p1 q0).trans_le m1) hK.le
  rw [← hD] at l2
  have m2 : a 2 * D ≤ K * M.det := by
    refine le_of_mul_le_mul_right ?_ q1
    have e : K * M.det * D = K * ((M 0 0 * (M 0 1 * M 1 2 - M 0 2 * M 1 1) *
        (M 0 1 * M 1 2 - M 0 2 * M 1 1) + M 0 1 * (M 0 1 * M 1 2 - M 0 2 * M 1 1) *
        (M 0 1 * M 0 2 - M 0 0 * M 1 2) + M 0 2 * (M 0 1 * M 1 2 - M 0 2 * M 1 1) * D) +
        (M 0 1 * (M 0 1 * M 0 2 - M 0 0 * M 1 2) * (M 0 1 * M 1 2 - M 0 2 * M 1 1) +
        M 1 1 * (M 0 1 * M 0 2 - M 0 0 * M 1 2) * (M 0 1 * M 0 2 - M 0 0 * M 1 2) +
        M 1 2 * (M 0 1 * M 0 2 - M 0 0 * M 1 2) * D) +
        (M 0 2 * D * (M 0 1 * M 1 2 - M 0 2 * M 1 1) +
        M 1 2 * D * (M 0 1 * M 0 2 - M 0 0 * M 1 2) + M 2 2 * D * D)) := by
      rw [hdet, hD]; ring
    rw [e]
    have n0 : 0 ≤ a 0 * (M 0 1 * M 1 2 - M 0 2 * M 1 1) ^ 2 := by positivity
    have n1 : 0 ≤ a 1 * (M 0 1 * M 0 2 - M 0 0 * M 1 2) ^ 2 := by positivity
    linarith [show a 2 * D * D = a 2 * D ^ 2 by ring]
  calc a 0 * a 1 * a 2 ≤ K * M 0 0 * a 1 * a 2 := by gcongr
    _ = K * (a 1 * M 0 0) * a 2 := by ring
    _ ≤ K * (K * D) * a 2 := by gcongr
    _ = K ^ 2 * (a 2 * D) := by ring
    _ ≤ K ^ 2 * (K * M.det) := by gcongr
    _ = _ := by ring

theorem det_pos : 0 < M.det := by
  have := h.det_ge
  have h1 : 0 < a 0 * a 1 * a 2 := mul_pos (mul_pos (h.pos 0) (h.pos 1)) (h.pos 2)
  exact pos_of_mul_pos_right (h1.trans_le this) (pow_nonneg h.K_pos.le _)

omit h in
private theorem two_mul_le {x y z t A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) (hz : |z| ≤ A)
    (ht : |t| ≤ B) : |x * y - z * t| ≤ 2 * (A * B) := by
  have hA := (abs_nonneg x).trans hx
  have h1 : |x * y| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hA
  have h2 : |z * t| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul hz ht (abs_nonneg _) hA
  have h3 := abs_sub (x * y) (z * t)
  linarith

/-- The cofactors. -/
theorem adj_le (r s : Fin 3) : |M.adjugate r s| * a r ≤ 2 * K ^ 2 * (a 0 * a 1 * a 2) := by
  have hK := h.K_pos
  have p0 := h.pos 0; have p1 := h.pos 1; have p2 := h.pos 2
  have u := h.up
  have u' : ∀ r s, |M r s| ≤ K * a s := fun r s => by rw [h.symm]; exact u s r
  have k01 : K * a 1 ≤ K * a 0 := by have := h.le₀₁; gcongr
  have k12 : K * a 2 ≤ K * a 1 := by have := h.le₁₂; gcongr
  have fin : ∀ {x A B c : ℝ}, 0 < c → |x| ≤ 2 * (K * A * (K * B)) → A * B * c = a 0 * a 1 * a 2 →
      |x| * c ≤ 2 * K ^ 2 * (a 0 * a 1 * a 2) := fun hc hx e =>
    (mul_le_mul_of_nonneg_right hx hc.le).trans (le_of_eq (by rw [← e]; ring))
  have e0 : a 1 * a 2 * a 0 = a 0 * a 1 * a 2 := by ring
  have e1 : a 0 * a 2 * a 1 = a 0 * a 1 * a 2 := by ring
  have t : ∀ {x y z t A B : ℝ}, |x| ≤ A → |y| ≤ B → |z| ≤ A → |t| ≤ B →
      |-(x * y) + z * t| ≤ 2 * (A * B) := fun hx hy hz ht => by
    rw [neg_add_eq_sub, abs_sub_comm]; exact two_mul_le hx hy hz ht
  have w : ∀ {x y z t A B : ℝ}, |x| ≤ A → |y| ≤ B → |z| ≤ A → |t| ≤ B →
      |x * y - z * t| ≤ 2 * (A * B) := two_mul_le
  have w' : ∀ {x y z t A B : ℝ}, |x| ≤ A → |y| ≤ B → |z| ≤ B → |t| ≤ A →
      |x * y - z * t| ≤ 2 * (A * B) := fun hx hy hz ht => by
    rw [mul_comm]; have := two_mul_le hy hx hz ht; linarith
  have t' : ∀ {x y z t A B : ℝ}, |x| ≤ A → |y| ≤ B → |z| ≤ B → |t| ≤ A →
      |-(x * y) + z * t| ≤ 2 * (A * B) := fun hx hy hz ht => by
    rw [neg_add_eq_sub, abs_sub_comm]; exact w' hx hy hz ht
  rw [adjugate_fin_three]
  fin_cases r <;> fin_cases s
  · exact fin p0 (w (u 1 1) (u 2 2) (u 1 2) (u 2 1)) e0
  · exact fin p0 (t (u' 0 1) (u 2 2) ((u' 0 2).trans k12) (u 2 1)) e0
  · exact fin p0 (w' (u' 0 1) (u' 1 2) (u' 0 2) (u 1 1)) e0
  · exact fin p1 (t (u' 1 0) (u 2 2) ((u 1 2).trans k01) (u 2 0)) e1
  · exact fin p1 (w (u 0 0) (u 2 2) (u 0 2) (u 2 0)) e1
  · exact fin p1 (t' (u 0 0) (u' 1 2) (u' 0 2) (u' 1 0)) e1
  · exact fin p2 (w' (u' 1 0) (u' 2 1) (u 1 1) (u' 2 0)) rfl
  · exact fin p2 (t' (u 0 0) (u' 2 1) (u' 0 1) (u' 2 0)) rfl
  · exact fin p2 (w (u 0 0) (u 1 1) (u 0 1) (u 1 0)) rfl

end PMat

/-! ### The inverse and the mean -/

/-- The inverse matrix. -/
@[expose] noncomputable def pInv (M : Matrix (Fin 3) (Fin 3) ℝ) (r s : Fin 3) : ℝ :=
  M.adjugate r s / M.det

/-- The solution of `M s = V`. -/
@[expose] noncomputable def pMean (M : Matrix (Fin 3) (Fin 3) ℝ) (V : Fin 3 → ℝ) (r : Fin 3) : ℝ :=
  ∑ q, pInv M r q * V q

/-- The constant in the bounds for the inverse. -/
@[expose] def pK (K : ℝ) : ℝ := 2 * K ^ 5

namespace PMat

variable {K : ℝ} {a : Fin 3 → ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ} (h : PMat K a M)
include h

theorem inv_symm (r s : Fin 3) : pInv M r s = pInv M s r := by
  have e : M.transpose = M := by ext r s; exact h.symm s r
  have := congrFun (congrFun (Matrix.adjugate_transpose M) s) r
  rw [e] at this
  rw [pInv, pInv, ← this]; rfl

/-- The entries of the inverse. -/
theorem inv_le (r s : Fin 3) : |pInv M r s| * a r ≤ pK K := by
  have hd := h.det_pos
  have hK := h.K_pos
  rw [pInv, abs_div, abs_of_pos hd, div_mul_eq_mul_div, div_le_iff₀ hd]
  calc _ ≤ 2 * K ^ 2 * (a 0 * a 1 * a 2) := h.adj_le r s
    _ ≤ 2 * K ^ 2 * (K ^ 3 * M.det) :=
      mul_le_mul_of_nonneg_left h.det_ge (by positivity)
    _ = _ := by unfold pK; ring

theorem inv_le' (r s : Fin 3) : |pInv M r s| * a s ≤ pK K := by
  rw [h.inv_symm]; exact h.inv_le s r

theorem pK_nonneg : 0 ≤ pK K := by have := h.K_pos; unfold pK; positivity

theorem mul_inv (r s : Fin 3) : ∑ q, M r q * pInv M q s = if r = s then 1 else 0 := by
  have hd := h.det_pos.ne'
  have := congrFun (congrFun (Matrix.mul_adjugate M) r) s
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at this
  have e : ∑ q, M r q * pInv M q s = (∑ q, M r q * M.adjugate q s) / M.det := by
    simp only [pInv, Fin.sum_univ_three]; ring
  rw [e, this, smul_eq_mul, mul_div_cancel_left₀ _ hd]

theorem inv_mul (r s : Fin 3) : ∑ q, pInv M r q * M q s = if r = s then 1 else 0 := by
  have := h.mul_inv s r
  simp only [h.inv_symm r, h.symm _ s, mul_comm (pInv M _ r)]
  rw [this]; simp only [eq_comm]

/-- The mean solves the linear system. -/
theorem mul_mean (V : Fin 3 → ℝ) (r : Fin 3) : ∑ q, M r q * pMean M V q = V r := by
  have h1 : ∑ q, M r q * pMean M V q = ∑ u, (∑ q, M r q * pInv M q u) * V u := by
    simp only [pMean, Fin.sum_univ_three]; ring
  rw [h1]
  simp [h.mul_inv]

/-- The mean is bounded if the linear form is bounded by the chords. -/
theorem mean_le {V : Fin 3 → ℝ} (hV : ∀ q, |V q| ≤ K * a q) (r : Fin 3) :
    |pMean M V r| ≤ 3 * (pK K * K) := by
  have hK := h.K_pos
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ q ∈ Finset.univ, |pInv M r q * V q| ≤ pK K * K := fun q _ => by
    rw [abs_mul]
    calc _ ≤ |pInv M r q| * (K * a q) := by gcongr; exact hV q
      _ = |pInv M r q| * a q * K := by ring
      _ ≤ _ := by gcongr; exact h.inv_le' r q
  refine (Finset.sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
  simp

/-- The mean is small for large chords. -/
theorem mean_sq (V : Fin 3 → ℝ) (r : Fin 3) :
    a r * pMean M V r ^ 2 ≤ K * ∑ q, V q * pMean M V q := by
  have h1 := h.low (pMean M V)
  have h2 : ∑ r, ∑ s, M r s * pMean M V r * pMean M V s = ∑ q, V q * pMean M V q := by
    refine Finset.sum_congr rfl fun q _ => ?_
    calc _ = (∑ s, M q s * pMean M V s) * pMean M V q := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by ring
      _ = _ := by rw [h.mul_mean]
  rw [h2] at h1
  refine le_trans ?_ h1
  exact Finset.single_le_sum (f := fun r => a r * pMean M V r ^ 2)
    (fun i _ => mul_nonneg (h.pos i).le (sq_nonneg _)) (Finset.mem_univ r)

/-- **The variational lower bound for the exponent**, for any trial vector `v`. -/
theorem trial (V v : Fin 3 → ℝ) :
    2 * ∑ q, V q * v q - ∑ r, ∑ s, M r s * v r * v s ≤ ∑ q, V q * pMean M V q := by
  have h1 := h.low fun q => pMean M V q - v q
  have h0 : 0 ≤ ∑ r, a r * (pMean M V r - v r) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (h.pos i).le (sq_nonneg _)
  have h2 := le_of_mul_le_mul_left (((mul_zero K).le.trans h0).trans h1) h.K_pos
  have m := h.mul_mean V
  simp only [Fin.sum_univ_three] at h2 m ⊢
  have m0 := m 0; have m1 := m 1; have m2 := m 2
  have s1 := h.symm 1 0; have s2 := h.symm 2 0; have s3 := h.symm 2 1
  rw [← m0, ← m1, ← m2]
  rw [s1, s2, s3] at h2 ⊢
  linear_combination h2

end PMat

end QED.ThreeLoopE.SetEPC
