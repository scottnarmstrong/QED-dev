/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPL4Infinity
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# First-order expansion of the words at `y = 1`

With `u = 1 - y` and `L = -log u = H(1; y)`, every word in five letters satisfies
`hpl4 w y = p(L) + q(L) u + O(u ^ (3 / 2))` at `y = 1`, with polynomials `p`, `q`. The derivatives
of `p` at `0` are the regularized values of the words obtained from `w` by removing leading letters
`1`. The derivatives of `q` at `0` are explicit rational combinations of regularized values, the
lists `coefOne w`. They are needed for a double pole at `y = 1`.

## Main results

* `QED.Polylog.HPL4.hpl4_expansion_one`: the expansion with the values of all derivatives at `0`.
-/

@[expose] public section

open Real Set Filter Topology Polynomial
open QED.Polylog.HPL

namespace QED.Polylog.HPL4

open Letter4

/-! ### Data -/

/-- The value `∑ c · hpl4Reg w` of a rational combination of words. -/
noncomputable def regEval (L : List (ℚ × List Letter4)) : ℝ :=
  (L.map fun r => (r.1 : ℝ) * hpl4Reg r.2).sum

@[simp] theorem regEval_nil : regEval [] = 0 := rfl

@[simp] theorem regEval_cons (r : ℚ × List Letter4) (L : List (ℚ × List Letter4)) :
    regEval (r :: L) = r.1 * hpl4Reg r.2 + regEval L := by simp [regEval]

theorem regEval_append (L M : List (ℚ × List Letter4)) :
    regEval (L ++ M) = regEval L + regEval M := by simp [regEval]

/-- The multiple of a combination. -/
def smulQ (c : ℚ) (L : List (ℚ × List Letter4)) : List (ℚ × List Letter4) :=
  L.map fun r => (c * r.1, r.2)

theorem regEval_smulQ (c : ℚ) (L : List (ℚ × List Letter4)) :
    regEval (smulQ c L) = c * regEval L := by
  induction L with
  | nil => simp [smulQ]
  | cons r L ih =>
    simp only [smulQ, List.map_cons, regEval_cons] at ih ⊢
    rw [ih]
    push_cast
    ring

/-- The regularized value of `w` without its first `j` letters if these are all `1`, else `0`. -/
noncomputable def leadReg : ℕ → List Letter4 → ℝ
  | 0, w => hpl4Reg w
  | j + 1, one :: w => leadReg j w
  | _ + 1, _ => 0

/-- The words obtained by removing leading letters `1`, one after the other. -/
def strips : List Letter4 → List (List Letter4)
  | one :: w => (one :: w) :: strips w
  | w => [w]

/-- The value at `y = 1` of the kernel of a letter other than `1`. -/
def kapOne : Letter4 → ℚ
  | zero => 1
  | one => 0
  | negOne => 1 / 2
  | qa => 1 / 2
  | qb => 1 / 2

/-- The list of the values `Q⁽ʲ⁾(0)` for the polynomial `Q` with `Q' - Q = r`, from the list of
the values `r⁽ʲ⁾(0)`. -/
def solveList : List (List (ℚ × List Letter4)) → List (List (ℚ × List Letter4))
  | [] => []
  | a :: t => (smulQ (-1) a ++ (solveList t).headD []) :: solveList t

/-- The derivatives at `L = 0` of the coefficient of `1 - y` in the expansion of a word. -/
def coefOne : List Letter4 → List (List (ℚ × List Letter4))
  | [] => []
  | one :: w => solveList (coefOne w)
  | d :: w => solveList ((strips w).map fun v => [(kapOne d, v)])

/-! ### Polynomials -/

theorem poly_eq_zero_of_derivs {r : ℝ[X]} (h : ∀ j, (derivative^[j] r).eval 0 = 0) : r = 0 := by
  ext n
  have h1 := h n
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 n.factorial_ne_zero)

theorem exists_solve (r : ℝ[X]) : ∃ Q : ℝ[X], derivative Q - Q = r := by
  refine ⟨-∑ i ∈ Finset.range (r.natDegree + 1), derivative^[i] r, ?_⟩
  have h := Finset.sum_range_sub (fun i => derivative^[i] r) (r.natDegree + 1)
  rw [iterate_derivative_eq_zero (Nat.lt_succ_self _), Finset.sum_sub_distrib] at h
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id] at h
  rw [derivative_neg, derivative_sum]
  linear_combination -h

theorem eq_zero_of_derivative_eq {Q : ℝ[X]} (h : derivative Q = Q) : Q = 0 := by
  have h1 : ∀ n, derivative^[n] Q = Q := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, h]
  rw [← h1 (Q.natDegree + 1), iterate_derivative_eq_zero (Nat.lt_succ_self _)]

theorem solveList_spec : ∀ (N : List (List (ℚ × List Letter4))) {r Q : ℝ[X]},
    derivative Q - Q = r → (∀ j, (derivative^[j] r).eval 0 = regEval (N.getD j [])) →
    ∀ j, (derivative^[j] Q).eval 0 = regEval ((solveList N).getD j [])
  | [], r, Q, hQ, hr, j => by
    have h0 : r = 0 := poly_eq_zero_of_derivs fun j => by simpa using hr j
    have h1 : Q = 0 := eq_zero_of_derivative_eq (by rw [← sub_eq_zero, hQ, h0])
    simp [h1, solveList]
  | a :: t, r, Q, hQ, hr, j => by
    have ih := solveList_spec t (r := derivative r) (Q := derivative Q)
      (by rw [← hQ, derivative_sub]) fun j => by simpa using hr (j + 1)
    cases j with
    | zero =>
      have h0 := hr 0
      have h1 := ih 0
      simp only [Function.iterate_zero, id, List.getD_cons_zero] at h0 h1 ⊢
      have h2 := congrArg (eval 0) hQ
      rw [eval_sub] at h2
      have h3 : (solveList t).headD [] = (solveList t).getD 0 [] := by cases solveList t <;> rfl
      rw [solveList, List.getD_cons_zero, regEval_append, regEval_smulQ, h3, ← h1, ← h0]
      push_cast
      linarith
    | succ j => simpa [solveList] using ih j

theorem regEval_strips (c : ℚ) : ∀ (w : List Letter4) (j : ℕ),
    regEval (((strips w).map fun v => [(c, v)]).getD j []) = c * leadReg j w
  | [], 0 => by simp [strips, leadReg]
  | [], j + 1 => by simp [strips, leadReg]
  | one :: w, 0 => by simp [strips, leadReg]
  | one :: w, j + 1 => by simpa [strips, leadReg] using regEval_strips c w j
  | zero :: w, 0 => by simp [strips, leadReg]
  | zero :: w, j + 1 => by simp [strips, leadReg]
  | negOne :: w, 0 => by simp [strips, leadReg]
  | negOne :: w, j + 1 => by simp [strips, leadReg]
  | qa :: w, 0 => by simp [strips, leadReg]
  | qa :: w, j + 1 => by simp [strips, leadReg]
  | qb :: w, 0 => by simp [strips, leadReg]
  | qb :: w, j + 1 => by simp [strips, leadReg]

/-! ### Analysis at `1` -/

/-- A function with derivative `O(u ^ (1 / 2))` is a constant up to `O(u ^ (3 / 2))`. -/
theorem exists_const_of_deriv_le {R r : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt R (r y) y)
    (hr : ∀ y ∈ Ico (1 / 2 : ℝ) 1, |r y| ≤ C * (1 - y) ^ (1 / 2 : ℝ)) :
    ∃ c, ∀ y ∈ Ico (1 / 2 : ℝ) 1, |R y - c| ≤ C * (1 - y) ^ (3 / 2 : ℝ) := by
  set B : ℝ → ℝ := fun y => C * (1 - y) ^ (3 / 2 : ℝ) with hB
  have hB0 (y : ℝ) (hy : y ∈ Ico (1 / 2 : ℝ) 1) : 0 ≤ B y :=
    mul_nonneg hC (rpow_nonneg (sub_pos.2 hy.2).le _)
  have hBd (y : ℝ) (hy : y ∈ Ico (1 / 2 : ℝ) 1) :
      HasDerivAt B (-(3 / 2) * (C * (1 - y) ^ (1 / 2 : ℝ))) y := by
    have h := ((((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)).rpow_const
      (p := 3 / 2) (.inl (sub_pos.2 hy.2).ne')).const_mul C)
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply]
    norm_num
    ring
  have hsub (y : ℝ) (hy : y ∈ Ico (1 / 2 : ℝ) 1) : y ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hy.1], hy.2⟩
  have hin : interior (Ico (1 / 2 : ℝ) 1) ⊆ Ico (1 / 2) 1 := interior_subset
  have hM : MonotoneOn (fun y => R y - B y) (Ico (1 / 2) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico _ _) (fun y hy =>
      ((hR y (hsub y hy)).sub (hBd y hy)).continuousAt.continuousWithinAt)
      (fun y hy => ((hR y (hsub y (hin hy))).sub (hBd y (hin hy))).hasDerivWithinAt) fun y hy => ?_
    have h1 := (abs_le.1 (hr y (hin hy))).1
    have h2 : 0 ≤ C * (1 - y) ^ (1 / 2 : ℝ) := (abs_nonneg _).trans (hr y (hin hy))
    linarith
  have hN : AntitoneOn (fun y => R y + B y) (Ico (1 / 2) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico _ _) (fun y hy =>
      ((hR y (hsub y hy)).add (hBd y hy)).continuousAt.continuousWithinAt)
      (fun y hy => ((hR y (hsub y (hin hy))).add (hBd y (hin hy))).hasDerivWithinAt) fun y hy => ?_
    have h1 := (abs_le.1 (hr y (hin hy))).2
    have h2 : 0 ≤ C * (1 - y) ^ (1 / 2 : ℝ) := (abs_nonneg _).trans (hr y (hin hy))
    linarith
  have key : ∀ y ∈ Ico (1 / 2 : ℝ) 1, ∀ z ∈ Ico (1 / 2 : ℝ) 1, R y - B y ≤ R z + B z := by
    intro y hy z hz
    have hm : max y z ∈ Ico (1 / 2 : ℝ) 1 := ⟨hy.1.trans (le_max_left _ _), max_lt hy.2 hz.2⟩
    have h1 := hM hy hm (le_max_left _ _)
    have h2 := hN hz hm (le_max_right _ _)
    have h3 := hB0 _ hm
    simp only at h1 h2
    linarith
  have hne : (1 / 2 : ℝ) ∈ Ico (1 / 2 : ℝ) 1 := by norm_num
  refine ⟨sSup ((fun y => R y - B y) '' Ico (1 / 2) 1), fun y hy => ?_⟩
  have h1 : R y - B y ≤ sSup ((fun y => R y - B y) '' Ico (1 / 2) 1) :=
    le_csSup ⟨R y + B y, by rintro _ ⟨z, hz, rfl⟩; exact key z hz y hy⟩ ⟨y, hy, rfl⟩
  have h2 : sSup ((fun y => R y - B y) '' Ico (1 / 2) 1) ≤ R y + B y :=
    csSup_le ⟨_, _, hne, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact key z hz y hy)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem poly_log_le (p : ℝ[X]) : ∃ D, 0 ≤ D ∧ ∀ y ∈ Ico (1 / 2 : ℝ) 1,
    |p.eval (-log (1 - y))| ≤ D * (1 - y) ^ (-(1 / 2) : ℝ) := by
  obtain ⟨D, hD, h⟩ := exists_poly_le_exp p (η := 1 / 2) (by norm_num)
  refine ⟨D, hD, fun y hy => (h _).trans (le_of_eq ?_)⟩
  have h1 : 0 < 1 - y := sub_pos.2 hy.2
  rw [abs_neg, abs_of_nonpos (log_nonpos h1.le (by linarith [hy.1])), rpow_def_of_pos h1]
  ring_nf

theorem hasDerivAt_poly_log (p : ℝ[X]) {y : ℝ} (hy : y < 1) :
    HasDerivAt (fun y => p.eval (-log (1 - y)))
      ((derivative p).eval (-log (1 - y)) / (1 - y)) y := by
  have h1 : 1 - y ≠ 0 := (sub_pos.2 hy).ne'
  have h2 : HasDerivAt (fun y => -log (1 - y)) (1 - y)⁻¹ y := by
    have h := (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)).log h1).neg
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  exact HasDerivAt.comp (h₂ := fun x => p.eval x) (h := fun y => -log (1 - y)) y
    (p.hasDerivAt _) h2

/-- The kernels other than that of `1` near `y = 1`. -/
theorem abs_kernel_sub_kapOne_le {d : Letter4} (hd : d ≠ one) {y : ℝ} (hy : y ∈ Ico (1 / 2 : ℝ) 1) :
    |d.kernel y - kapOne d| ≤ 2 * (1 - y) := by
  have h0 : 0 < y := by linarith [hy.1]
  have h1 : 0 < 1 - y := sub_pos.2 hy.2
  cases d
  · rw [kernel_zero, kapOne, show y⁻¹ - ((1 : ℚ) : ℝ) = (1 - y) / y by push_cast; field_simp,
      abs_of_pos (by positivity), div_le_iff₀ h0]
    nlinarith [hy.1]
  · exact absurd rfl hd
  · rw [kernel_negOne, kapOne, show (1 + y)⁻¹ - ((1 / 2 : ℚ) : ℝ) = (1 - y) / (2 * (1 + y)) by
      push_cast; field_simp; ring, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    nlinarith
  · rw [kernel_qa, kapOne, show (1 + y ^ 2)⁻¹ - ((1 / 2 : ℚ) : ℝ) =
      (1 - y) * (1 + y) / (2 * (1 + y ^ 2)) by push_cast; field_simp; ring,
      abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [mul_pos h1 h0, mul_nonneg h1.le (sq_nonneg y)]
  · rw [kernel_qb, kapOne, show y * (1 + y ^ 2)⁻¹ - ((1 / 2 : ℚ) : ℝ) =
      -((1 - y) * (1 - y) / (2 * (1 + y ^ 2))) by push_cast; field_simp; ring, abs_neg,
      abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [mul_pos h1 h0, mul_nonneg h1.le (sq_nonneg y)]

/-- The expansion of a word at `1` with error `O(u ^ (3 / 2))`. -/
def ExpOne (F : ℝ → ℝ) (p q : ℝ[X]) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ y ∈ Ico (1 / 2 : ℝ) 1,
    |F y - (p.eval (-log (1 - y)) + q.eval (-log (1 - y)) * (1 - y))| ≤ C * (1 - y) ^ (3 / 2 : ℝ)

theorem ExpOne.of_deriv {F f : ℝ → ℝ} {P Q : ℝ[X]} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f y) y)
    (h : ∀ y ∈ Ico (1 / 2 : ℝ) 1, |f y - ((derivative P).eval (-log (1 - y)) / (1 - y) +
      (derivative Q - Q).eval (-log (1 - y)))| ≤ C * (1 - y) ^ (1 / 2 : ℝ)) :
    ∃ c, ExpOne F (Polynomial.C c + P) Q := by
  obtain ⟨c, hc⟩ := exists_const_of_deriv_le (R := fun y => F y -
      (P.eval (-log (1 - y)) + Q.eval (-log (1 - y)) * (1 - y)))
    (r := fun y => f y - ((derivative P).eval (-log (1 - y)) / (1 - y) +
      (derivative Q - Q).eval (-log (1 - y)))) hC (fun y hy => by
      have h1 : 1 - y ≠ 0 := (sub_pos.2 hy.2).ne'
      have h2 := (hF y hy).sub ((hasDerivAt_poly_log P hy.2).add ((hasDerivAt_poly_log Q hy.2).mul
        ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y))))
      refine h2.congr_deriv ?_
      simp only [Pi.sub_apply, eval_sub]
      field_simp
      ring) h
  refine ⟨c, C, hC, fun y hy => ?_⟩
  have := hc y hy
  rw [eval_add, eval_C]
  convert this using 2
  ring

theorem mwordReg_poly_log_one_add (r : ℝ[X]) :
    MwordReg atTop (fun g => r.eval (log (1 + g))) (r.eval 0) := by
  induction r using Polynomial.induction_on' with
  | add r s hr hs => simpa using hr.add hs
  | monomial n a => simpa using (mwordReg_log_one_add.pow n).const_mul a

/-- The constant term of the first polynomial is the regularized value. -/
theorem ExpOne.coeff_zero {w : List Letter4} {p q : ℝ[X]} (h : ExpOne (hpl4 w) p q) :
    p.eval 0 = hpl4Reg w := by
  obtain ⟨C, hC, h⟩ := h
  have hu : MwordReg atTop (fun g : ℝ => (1 + g)⁻¹) 0 := by
    refine ⟨0, Polynomial.coeff_zero 0, fun n => ?_⟩
    simp only [eval_zero, sub_zero]
    refine mword_remainder_atTop (A := 1) (δ := 1) one_pos ?_ n
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [abs_of_pos (by positivity), rpow_neg_one, one_mul]
    exact inv_anti₀ hx (by linarith)
  have he : MwordReg atTop (fun g => hpl4 w (gy g) - (p.eval (log (1 + g)) +
      q.eval (log (1 + g)) * (1 + g)⁻¹)) 0 := by
    refine ⟨0, Polynomial.coeff_zero 0, fun n => ?_⟩
    simp only [eval_zero, sub_zero]
    refine mword_remainder_atTop (A := C) (δ := 3 / 2) (by norm_num) ?_ n
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    have h1 := h (gy x) ⟨by rw [gy, div_le_div_iff₀ two_pos (by positivity)]; linarith,
      (gy_mem hx0).2⟩
    rw [one_sub_gy hx0, log_inv, neg_neg] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [inv_rpow (by positivity), ← rpow_neg (by positivity)]
    exact rpow_le_rpow_of_nonpos hx0 (by linarith) (by norm_num)
  have h1 := he.add ((mwordReg_poly_log_one_add p).add ((mwordReg_poly_log_one_add q).mul hu))
  simp only [zero_add, mul_zero, add_zero, sub_add_cancel] at h1
  exact h1.unique_atTop (hpl4Reg_spec w)

/-- **First-order expansion at `1`.** -/
theorem hpl4_expansion_one : ∀ w : List Letter4, ∃ p q : ℝ[X], ExpOne (hpl4 w) p q ∧
    (∀ j, (derivative^[j] p).eval 0 = leadReg j w) ∧
    ∀ j, (derivative^[j] q).eval 0 = regEval ((coefOne w).getD j [])
  | [] => by
    refine ⟨1, 0, ⟨0, le_rfl, fun y _ => by simp⟩, fun j => ?_, fun j => ?_⟩
    · cases j with
      | zero => simp [leadReg]
      | succ j => simp [leadReg]
    · simp [coefOne]
  | d :: w => by
    obtain ⟨p, q, ⟨C, hC, h⟩, hp, hq⟩ := hpl4_expansion_one w
    by_cases hd : d = one
    · subst hd
      obtain ⟨Q, hQ⟩ := exists_solve q
      obtain ⟨c, hc⟩ := ExpOne.of_deriv (P := mwordPrim p) (Q := Q) hC
        (fun y hy => hpl4_hasDerivAt one w hy) fun y hy => by
          have h1 : 0 < 1 - y := sub_pos.2 hy.2
          rw [hQ, mwordPrim_derivative, kernel_one,
            show (1 - y)⁻¹ * hpl4 w y - (p.eval (-log (1 - y)) / (1 - y) +
              q.eval (-log (1 - y))) = (hpl4 w y - (p.eval (-log (1 - y)) +
              q.eval (-log (1 - y)) * (1 - y))) * (1 - y)⁻¹ by field_simp,
            abs_mul, abs_of_pos (inv_pos.2 h1)]
          calc _ ≤ C * (1 - y) ^ (3 / 2 : ℝ) * (1 - y)⁻¹ :=
                mul_le_mul_of_nonneg_right (h y hy) (inv_pos.2 h1).le
            _ = C * (1 - y) ^ (1 / 2 : ℝ) := by
              rw [mul_assoc, ← rpow_neg_one (1 - y), ← rpow_add h1]
              norm_num
      refine ⟨_, Q, hc, fun j => ?_, solveList_spec _ hQ hq⟩
      cases j with
      | zero => exact hc.coeff_zero
      | succ j =>
        rw [Function.iterate_succ_apply, derivative_add, derivative_C, zero_add,
          mwordPrim_derivative, hp j, leadReg]
    · obtain ⟨Q, hQ⟩ := exists_solve (Polynomial.C (kapOne d : ℝ) * p)
      obtain ⟨D, hD, h2⟩ := poly_log_le p
      obtain ⟨D', hD', h3⟩ := poly_log_le q
      obtain ⟨c, hc⟩ := ExpOne.of_deriv (P := 0) (Q := Q) (C := 2 * (D' + C) + 2 * D)
        (by positivity) (fun y hy => hpl4_hasDerivAt d w hy) fun y hy => by
          have h1 : 0 < 1 - y := sub_pos.2 hy.2
          have e1 : (1 - y) ^ (-(1 / 2) : ℝ) * (1 - y) = (1 - y) ^ (1 / 2 : ℝ) := by
            nth_rewrite 2 [← rpow_one (1 - y)]
            rw [← rpow_add h1]
            norm_num
          have e2 : (1 - y) ^ (3 / 2 : ℝ) ≤ (1 - y) ^ (1 / 2 : ℝ) :=
            rpow_le_rpow_of_exponent_ge h1 (by linarith [hy.1]) (by norm_num)
          have h4 : |hpl4 w y - p.eval (-log (1 - y))| ≤ (D' + C) * (1 - y) ^ (1 / 2 : ℝ) := by
            have h5 := abs_add_le (hpl4 w y - (p.eval (-log (1 - y)) +
              q.eval (-log (1 - y)) * (1 - y))) (q.eval (-log (1 - y)) * (1 - y))
            rw [show hpl4 w y - (p.eval (-log (1 - y)) + q.eval (-log (1 - y)) * (1 - y)) +
              q.eval (-log (1 - y)) * (1 - y) = hpl4 w y - p.eval (-log (1 - y)) by ring,
              abs_mul, abs_of_pos h1] at h5
            have h6 := mul_le_mul_of_nonneg_right (h3 y hy) h1.le
            rw [mul_assoc, e1] at h6
            have h7 := (h y hy).trans (mul_le_mul_of_nonneg_left e2 hC)
            linarith
          rw [hQ, derivative_zero, eval_zero, zero_div, zero_add, eval_mul, eval_C,
            show d.kernel y * hpl4 w y - kapOne d * p.eval (-log (1 - y)) =
              d.kernel y * (hpl4 w y - p.eval (-log (1 - y))) +
              (d.kernel y - kapOne d) * p.eval (-log (1 - y)) by ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, add_mul]
          refine add_le_add ?_ ?_
          · rw [mul_assoc]
            exact mul_le_mul (abs_kernel_le_two hd hy) h4 (abs_nonneg _) two_pos.le
          · calc _ ≤ (2 * (1 - y)) * (D * (1 - y) ^ (-(1 / 2) : ℝ)) :=
                  mul_le_mul (abs_kernel_sub_kapOne_le hd hy) (h2 y hy) (abs_nonneg _)
                    (by positivity)
              _ = 2 * D * ((1 - y) ^ (-(1 / 2) : ℝ) * (1 - y)) := by ring
              _ = _ := by rw [e1]
      refine ⟨_, Q, hc, fun j => ?_, fun j => ?_⟩
      · cases j with
        | zero => exact hc.coeff_zero
        | succ j =>
          rw [Function.iterate_succ_apply]
          cases d <;> first | exact absurd rfl hd | simp [leadReg]
      · have h5 := solveList_spec ((strips w).map fun v => [(kapOne d, v)]) hQ (fun j => by
          rw [regEval_strips, iterate_derivative_C_mul, eval_mul, eval_C, hp j]) j
        cases d <;> first | exact absurd rfl hd | exact h5

end QED.Polylog.HPL4

end
