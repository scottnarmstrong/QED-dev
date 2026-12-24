/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.FinitePartCutOuter
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Topology.Algebra.Polynomial

/-!
# The coefficients of a member of the class along `Y → ∞` are in the class

`WexpMem.coef_mem`: if `f X Y - ∑ k < K, Y ^ k * A k X → 0` for every `X`, then every `A k` is in
the one-variable class.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology Polynomial

namespace QED.Polylog

variable {f g : ℝ → ℝ → ℝ} {M : Set ℝ}

/-- `f` is, for `Y → ∞` at fixed `X`, a polynomial in `Y` with coefficients in the class. -/
def ClassPoly (f : ℝ → ℝ → ℝ) : Prop := ∃ P : ℝ → ℝ[X], (∀ j, WexpE fun X => (P X).coeff j) ∧
  ∀ X, Tendsto (fun Y => f X Y - (P X).eval Y) atTop (𝓝 0)

theorem ClassPoly.of_ray {m : ℝ} {h : ℝ → ℝ} (hh : WexpE h) (k : ℕ) :
    ClassPoly fun X Y => Y ^ k * h (X + m * Y) := by
  rcases eq_or_ne m 0 with rfl | hm
  · refine ⟨fun x => C (h x) * X ^ k, fun j => ?_, fun X => ?_⟩
    · simp only [coeff_C_mul]
      exact hh.mul (.const _)
    · refine tendsto_const_nhds.congr fun Y => ?_
      simp only [zero_mul, add_zero, eval_mul, eval_C, eval_pow, eval_X]
      ring
  · obtain ⟨Q, hQ⟩ : ∃ Q : ℝ[X], ∀ x,
      Tendsto (fun Y => Y ^ k * (h (x + m * Y) - Q.eval (x + m * Y)))
        atTop (𝓝 0) := by
      obtain ⟨P, Q, hP, hQ⟩ := hh.expansion
      have key {ς : ℝ} (R : ℝ[X]) (hR : WexpRate ς 0 fun X _ => h X - R.eval X) (hς : ς * m < 0)
          (x : ℝ) : Tendsto (fun Y => Y ^ k * (h (x + m * Y) - R.eval (x + m * Y)))
            atTop (𝓝 0) := by
        obtain ⟨e, he, h1⟩ := hR
        obtain ⟨A, hA, h1⟩ := h1 _ (half_pos he) (half_lt_self he)
        have hb : 0 < -(ς * m) * (e / 2) := mul_pos (by linarith) (half_pos he)
        have h3 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k _ hb).const_mul
          (A * exp (ς * (e / 2) * x))
        simp only [mul_zero, rpow_natCast] at h3
        refine squeeze_zero_norm' ?_ h3
        filter_upwards [eventually_ge_atTop 0] with Y hY
        rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hY]
        refine (mul_le_mul_of_nonneg_left (h1 (x + m * Y) 0 le_rfl) (by positivity)).trans
          (le_of_eq ?_)
        rw [show ς * (e / 2) * (x + m * Y) + 0 * 0 =
          ς * (e / 2) * x + -(-(ς * m) * (e / 2)) * Y by ring, exp_add]
        ring
      rcases lt_or_gt_of_ne hm with h | h
      · exact ⟨P, key P hP (by linarith)⟩
      · exact ⟨Q, key Q hQ (by linarith)⟩
    refine ⟨fun x => X ^ k * (taylor x Q).comp (C m * X), fun j => ?_, fun x => ?_⟩
    · simp only [coeff_X_pow_mul', comp_C_mul_X_coeff, taylor_coeff]
      split_ifs
      · exact (WexpE.poly _).mul (.const _)
      · exact .const 0
    · refine (hQ x).congr fun Y => ?_
      simp only [eval_mul, eval_pow, eval_X, eval_comp, eval_C, taylor_eval]
      rw [add_comm (m * Y) x]
      ring

theorem WexpMem.classPoly (hf : WexpMem M f) : ClassPoly f := by
  induction hf with
  | ray k hm hh => exact .of_ray hh k
  | small ha hs =>
    refine ⟨fun _ => 0, fun _ => by simpa using WexpE.const 0, fun X => ?_⟩
    simpa using hs.along ha X 0
  | add _ _ h1 h2 =>
    obtain ⟨P, h1, h3⟩ := h1
    obtain ⟨Q, h2, h4⟩ := h2
    refine ⟨fun x => P x + Q x, fun j => ?_, fun X => ?_⟩
    · simp only [coeff_add]
      exact (h1 j).add (h2 j)
    · have := (h3 X).add (h4 X)
      rw [add_zero] at this
      exact this.congr fun p => by rw [eval_add]; ring
  | congr _ h1 h2 =>
    obtain ⟨P, h2, h3⟩ := h2
    refine ⟨P, h2, fun X => (h3 X).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 0] with Y hY
    rw [h1 _ _ hY]

/-- **The coefficients are in the class.** -/
theorem WexpMem.coef_mem (hf : WexpMem M f) {K : ℕ} {A : ℕ → ℝ → ℝ}
    (hA : ∀ X, Tendsto (fun Y => f X Y - ∑ k ∈ Finset.range K, Y ^ k * A k X) atTop (𝓝 0))
    {k : ℕ} (hk : k < K) : WexpE (A k) := by
  obtain ⟨P, h1, h2⟩ := hf.classPoly
  have h3 (x : ℝ) : (P x).coeff k = A k x := by
    have h4 : P x - ∑ k ∈ Finset.range K, C (A k x) * X ^ k = 0 := by
      refine poly_eq_zero_of_tendsto ?_
      have := (hA x).sub (h2 x)
      rw [sub_zero] at this
      refine this.congr fun Y => ?_
      simp only [eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      rw [Finset.sum_congr rfl fun k _ => mul_comm (A k x) (Y ^ k)]
      ring
    rw [sub_eq_zero.1 h4, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hk)]
  simpa only [h3] using h1 k

end QED.Polylog

end
