/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordData
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The values of the polynomials of a sector

`val_envX`: the polynomials `Sector.envX` have the values of the variables `env` of `WordWick`,
times the determinant. `val_envR`: the values of these variables as functions of `covE` and of the
parameters of the lines.
-/

@[expose] public section

open Matrix QED.DimReg

namespace QED.FourLoop.QuenchedLoop

namespace Sparse

variable {x y : ℕ → ℝ}

/-- The value depends only on the variables that occur. -/
theorem val_congr {p : Sparse} (h : ∀ m ∈ p, ∀ i ∈ m.2, x i = y i) : val x p = val y p := by
  unfold val
  congr 1
  refine List.map_congr_left fun m hm => ?_
  rw [List.map_congr_left (h m hm)]

theorem val_substMon (τ : ℕ → Sparse) (v : List ℕ) :
    val x (substMon τ v) = (v.map fun i => val x (τ i)).prod := by
  induction v with
  | nil => simp [substMon, val_cons]
  | cons i v ih => rw [substMon, val_mul, ih, List.map_cons, List.prod_cons]

theorem val_subst (τ : ℕ → Sparse) (p : Sparse) :
    val x (subst τ p) = val (fun i => val x (τ i)) p := by
  induction p with
  | nil => simp [subst]
  | cons m p ih =>
    have e : subst τ (m :: p) = scale m.1 [] (substMon τ m.2) ++ subst τ p := rfl
    rw [e, val_append, val_scale, val_substMon, ih, val_cons]
    simp

theorem val_atZero (h : x 9 = 0) (p : Sparse) : val x (atZero p) = val x p := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    have e : atZero (m :: p) = if !m.2.contains 9 then m :: atZero p else atZero p := by
      rw [atZero, List.filter_cons]
      rfl
    rw [e, val_cons]
    split
    · rw [val_cons, ih]
    · next h1 =>
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.contains_iff_mem] at h1
      rw [List.prod_eq_zero (List.mem_map.2 ⟨9, h1, h⟩), ih]
      ring

theorem val_one : val x [(1, [])] = 1 := by simp [val_cons]

theorem val_range (n : ℕ) (f : ℕ → Sparse) :
    val x (total (List.range n) f) = ∑ k ∈ Finset.range n, val x (f k) := by
  rw [val_total, Finset.sum_range, ← List.sum_ofFn, ← List.map_coe_finRange_eq_range, List.map_map,
    List.ofFn_eq_map]
  rfl

end Sparse

namespace Num

open Sparse

noncomputable section

variable {L : ℕ} {x : ℕ → ℝ}

/-! ### Determinant and inverse -/

theorem val_cross (a b c d : Sparse) : val x (Electron.cross a b c d) =
    val x a * val x b - val x c * val x d := by
  simp only [Electron.cross, val_append, val_mul, val_scale, List.map_nil, List.prod_nil]
  push_cast
  ring

variable {M : Matrix (Fin L) (Fin L) ℝ} {m : ℕ → ℕ → Sparse}

theorem val_detX (hL : L ≤ 3) (h : ∀ i j : Fin L, val x (m i j) = M i j) :
    val x (detX L m) = M.det := by
  interval_cases L
  · simp [detX, val_cons]
  · simp [detX, ← h]
  · simp [detX, Matrix.det_fin_two, ← h, val_cross]
  · simp only [detX, Matrix.det_fin_three, ← h, val_cross, val_append, val_mul, val_scale,
      List.map_nil, List.prod_nil, Fin.val_zero, Fin.val_one, Fin.val_two]
    push_cast
    ring

theorem val_adjX (hL : L ≤ 3) (h : ∀ i j : Fin L, val x (m i j) = M i j) (a b : Fin L) :
    val x (adjX L m a b) = M.adjugate a b := by
  interval_cases L
  · exact a.elim0
  · fin_cases a; fin_cases b
    simp [adjX, val_cons]
  · rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simp [adjX, ← h]
  · rw [Matrix.adjugate_fin_three]
    fin_cases a <;> fin_cases b <;> simp [adjX, ← h, val_cross] <;> ring

theorem val_adjX_inv (hL : L ≤ 3) (h : ∀ i j : Fin L, val x (m i j) = M i j) (hM : M.det ≠ 0)
    (a b : Fin L) : val x (adjX L m a b) = M.det * M⁻¹ a b := by
  rw [val_adjX hL h, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    mul_inv_cancel_left₀ hM]

/-! ### The form of the lines -/

namespace Sector

variable (S : Sector)

/-- The parameters of the scalar products are zero. -/
def Bare (x : ℕ → ℝ) : Prop := ∀ k < S.dots.length, x (S.lines.length + k) = 0

variable {S}

theorem val_formX (hx : S.Bare x) (i j : Fin (S.loops + 1)) :
    val x (S.formX i j) = Label.form S x i j := by
  rw [formX, val_range, Label.form, Finset.sum_eq_zero (s := Finset.range S.dots.length)
    fun k hk => by rw [hx k (Finset.mem_range.1 hk)]; ring, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [val_scale, val_one, row, row]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  push_cast
  ring

variable (hS : S.loops ≤ 3) (hx : S.Bare x)

include hS hx

theorem val_det : val x (detX S.loops S.formX) = (loopBlock (Label.form S x)).det :=
  val_detX hS fun i j => val_formX hx i.castSucc j.castSucc

variable (hd : (loopBlock (Label.form S x)).det ≠ 0)

include hd

theorem val_cov (a b : ℕ) (ha : a < S.loops) (hb : b < S.loops) :
    val x (adjX S.loops S.formX a b) =
      (loopBlock (Label.form S x)).det * covN (Label.form S x) a b := by
  rw [covN, dite_eq_left ⟨ha, hb⟩]
  have h := val_adjX_inv (M := loopBlock (Label.form S x)) hS
    (fun i j => val_formX hx i.castSucc j.castSucc) hd ⟨a, ha⟩ ⟨b, hb⟩
  rw [← covE_castSucc] at h
  exact h

variable {U : Sparse} (hU : val x U = (loopBlock (Label.form S x)).det)

omit hS hx hd in
/-- The entries of `meanE` from `covE` and the last column. -/
theorem meanN_eq (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) {a : ℕ} (ha : a < L) :
    meanN Q a = -∑ b : Fin L, covN Q a b * Q b.castSucc (Fin.last L) := by
  rw [meanN, dite_eq_left ha]
  change meanE Q (Fin.castSucc ⟨a, ha⟩) = _
  rw [meanE_castSucc, Matrix.mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← covE_castSucc, covE_eq]
  rfl

omit hS hx hd in
/-- The value of `schur` from `meanE` and the last column. -/
theorem schur_mean (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) :
    schur Q = Q (Fin.last L) (Fin.last L) +
      ∑ a : Fin L, Q a.castSucc (Fin.last L) * meanN Q a := by
  have e (a : Fin L) : meanN Q a = meanE Q a.castSucc := (meanE_eq a.castSucc).symm
  simp only [e, meanE_castSucc, mul_neg, Finset.sum_neg_distrib]
  rfl

include hU

theorem val_meanX (a : ℕ) : val x (S.meanX U a) =
    (loopBlock (Label.form S x)).det * meanN (Label.form S x) a := by
  unfold meanX
  split
  · next ha =>
    rw [val_range, meanN_eq _ ha, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib,
      Finset.sum_range]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [val_scale, val_mul, val_cov hS hx hd a b ha b.2]
    have := val_formX hx b.castSucc (Fin.last _)
    rw [Fin.val_castSucc, Fin.val_last] at this
    rw [this]
    simp only [List.map_nil, List.prod_nil]
    push_cast
    ring
  · next ha => rw [hU, meanN, dite_eq_right ha, mul_one]

/-- **The polynomials of the variables**, times the determinant. -/
theorem val_envX (d s : ℝ) {v : ℕ} (hv : v ≤ 8 ∨ v = 11) : val x (S.envX U v) =
    (loopBlock (Label.form S x)).det * env (Label.form S x) d s v := by
  have c (a b : ℕ) (h : ¬ (a < S.loops ∧ b < S.loops)) : covN (Label.form S x) a b = 0 :=
    dite_eq_right h
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 11 := by
    omega
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases h : 0 < S.loops
    · exact val_cov hS hx hd 0 0 h h
    · have h0 : S.loops = 0 := by omega
      simp only [envX, env, c 0 0 (by omega), mul_zero, h0, adjX, val_nil]
  · simp only [envX, env]
    split
    · next h => exact val_cov hS hx hd 0 1 (by omega) h
    · next h => rw [c 0 1 (by omega), mul_zero, val_nil]
  · simp only [envX, env]
    split
    · next h => exact val_cov hS hx hd 0 2 (by omega) h
    · next h => rw [c 0 2 (by omega), mul_zero, val_nil]
  · simp only [envX, env]
    split
    · next h => exact val_cov hS hx hd 1 1 (by omega) h
    · next h => rw [c 1 1 (by omega), mul_zero, val_nil]
  · simp only [envX, env]
    split
    · next h => exact val_cov hS hx hd 1 2 (by omega) h
    · next h => rw [c 1 2 (by omega), mul_zero, val_nil]
  · simp only [envX, env]
    split
    · next h => exact val_cov hS hx hd 2 2 (by omega) h
    · next h => rw [c 2 2 (by omega), mul_zero, val_nil]
  · exact val_meanX hS hx hd hU 0
  · exact val_meanX hS hx hd hU 1
  · exact val_meanX hS hx hd hU 2
  · simp only [envX, env]
    rw [val_append, val_mul, val_range, schur_mean, mul_add, Finset.mul_sum, hU,
      Finset.sum_range]
    have h1 := val_formX hx (Fin.last _) (Fin.last _)
    rw [Fin.val_last] at h1
    rw [h1, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have := val_formX hx a.castSucc (Fin.last _)
    rw [Fin.val_castSucc, Fin.val_last] at this
    rw [val_mul, val_meanX hS hx hd hU, this]
    ring

end Sector

/-! ### The variables as functions of the covariances and of the parameters of the lines -/

namespace WordData

variable {W : WordData} {e : ℕ → ℝ}

theorem val_formR (h : ∀ i < W.loop.lines.length, e (12 + i) = x i) (a b : ℕ) :
    val e (W.formR a b) = val x (W.loop.formX a b) := by
  have h1 : val e (W.formR a b) = val (fun i => e (12 + i)) (W.loop.formX a b) := by
    rw [formR, val, val, List.map_map]
    simp only [Function.comp_def, List.map_map]
  rw [h1]
  refine val_congr fun m hm i hi => h i ?_
  simp only [Sector.formX, total, List.mem_flatMap, List.mem_range] at hm
  obtain ⟨k, hk, hm⟩ := hm
  unfold scale at hm
  split at hm
  · simp at hm
  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm
    subst hm
    simp only [List.append_nil, List.mem_singleton] at hi
    exact hi ▸ hk

/-- **The variables `env` from the covariances and the parameters of the lines.** -/
theorem val_envR (hS : W.loop.loops ≤ 3) (hx : W.loop.Bare x) (d : ℝ)
    (h1 : ∀ i ≤ 5, e i = env (Label.form W.loop x) d 0 i) (h2 : e 10 = d)
    (h3 : ∀ i < W.loop.lines.length, e (12 + i) = x i) (h4 : e 9 = 0) {v : ℕ} (hv : v ≤ 11) :
    val e (W.envR v) = env (Label.form W.loop x) d 0 v := by
  have hQ := Label.form_symm W.loop x
  have hc (a b : ℕ) : val e (covV W.loop.loops a b) = covN (Label.form W.loop x) a b := by
    rw [← val_covV hS hQ (d := d) (s := 0)]
    refine val_congr fun m hm i hi => h1 i ?_
    unfold covV at hm
    split at hm
    · simp only [List.mem_singleton] at hm
      subst hm
      simp only [List.mem_singleton] at hi
      subst hi
      unfold covIx
      next h =>
      have h5 : a < 3 ∧ b < 3 := by omega
      obtain ⟨h5, h6⟩ := h5
      interval_cases a <;> interval_cases b <;> simp
    · simp at hm
  have hf (a : Fin (W.loop.loops + 1)) (b : Fin (W.loop.loops + 1)) :
      val e (W.formR a b) = Label.form W.loop x a b := by
    rw [val_formR h3, Sector.val_formX hx]
  have hm (a : ℕ) : val e (W.meanR a) = meanN (Label.form W.loop x) a := by
    unfold meanR
    split
    · next ha =>
      rw [val_range, Sector.meanN_eq _ ha, ← Finset.sum_neg_distrib, Finset.sum_range]
      refine Finset.sum_congr rfl fun b _ => ?_
      have := hf b.castSucc (Fin.last _)
      rw [Fin.val_castSucc, Fin.val_last] at this
      rw [val_scale, val_mul, hc, this]
      simp
    · next ha => rw [meanN, dite_eq_right ha, val_one]
  interval_cases v
  iterate 6 · simpa [envR, val_cons] using h1 _ (by norm_num)
  · exact hm 0
  · exact hm 1
  · exact hm 2
  · simpa [envR, val_cons, env] using h4
  · simpa [envR, val_cons, env] using h2
  · simp only [envR, env]
    rw [val_append, val_range, Sector.schur_mean, Finset.sum_range]
    have h5 := hf (Fin.last _) (Fin.last _)
    rw [Fin.val_last] at h5
    rw [h5]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have := hf a.castSucc (Fin.last _)
    rw [Fin.val_castSucc, Fin.val_last] at this
    rw [val_mul, hm, this]

end WordData

end

end Num

end QED.FourLoop.QuenchedLoop
end
