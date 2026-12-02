/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Polynomial.Basic
import QED.Polylog.ExtraIntegrals

/-!
# Uniqueness of logarithmic finite parts

A polynomial evaluated at a diverging real logarithm can have a finite
limit only if the polynomial is constant. This gives a uniqueness
principle for two primitives with matching constants in their logarithmic
asymptotics.
-/

public section

open Set Filter Topology Polynomial

namespace QED.ThreeLoopD

private theorem i5C2_real_eval_atBot {p : Polynomial ℝ} {c : ℝ}
    (h : Tendsto p.eval atBot (𝓝 c)) : p.eval 0 = c := by
  have hd : p.degree ≤ 0 := by
    by_contra hn
    exact not_tendsto_atTop_of_tendsto_nhds h.abs (p.abs_tendsto_atBot (lt_of_not_ge hn))
  have he : p = C (p.coeff 0) := eq_C_of_degree_le_zero hd
  have heval (x : ℝ) : p.eval x = p.coeff 0 := by
    calc
      _ = (C (p.coeff 0)).eval x := congrArg (eval x) he
      _ = _ := eval_C
  rw [heval]
  exact tendsto_nhds_unique tendsto_const_nhds (h.congr' (.of_forall heval))

private theorem i5C2_poly_proj_eval (p : Polynomial ℂ) (l : ℂ →ₗ[ℝ] ℝ) (x : ℝ) :
    let q := ∑ i ∈ Finset.range (p.natDegree + 1), monomial i (l (p.coeff i))
    q.eval x = l (p.eval (x : ℂ)) := by
  intro q
  unfold q
  rw [eval_eq_sum_range (p := p), eval_finsetSum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [eval_monomial, ← Complex.ofReal_pow, mul_comm (p.coeff k), ← Complex.real_smul, map_smul]
  exact mul_comm _ _

private theorem i5C2_poly_eval_atBot {p : Polynomial ℂ} {c : ℂ}
    (h : Tendsto (fun x : ℝ => p.eval (x : ℂ)) atBot (𝓝 c)) : p.eval 0 = c := by
  apply Complex.ext
  · have hh := (Complex.continuous_re.tendsto c).comp h
    let l := Complex.reCLM.toLinearMap
    let q : Polynomial ℝ := ∑ i ∈ Finset.range (p.natDegree + 1), monomial i (l (p.coeff i))
    have he (x : ℝ) : q.eval x = (p.eval (x : ℂ)).re := i5C2_poly_proj_eval p l x
    have hl : Tendsto q.eval atBot (𝓝 c.re) := hh.congr' (.of_forall fun x => (he x).symm)
    have hq := i5C2_real_eval_atBot hl
    rwa [he, Complex.ofReal_zero] at hq
  · have hh := (Complex.continuous_im.tendsto c).comp h
    let l := Complex.imCLM.toLinearMap
    let q : Polynomial ℝ := ∑ i ∈ Finset.range (p.natDegree + 1), monomial i (l (p.coeff i))
    have he (x : ℝ) : q.eval x = (p.eval (x : ℂ)).im := i5C2_poly_proj_eval p l x
    have hl : Tendsto q.eval atBot (𝓝 c.im) := hh.congr' (.of_forall fun x => (he x).symm)
    have hq := i5C2_real_eval_atBot hl
    rwa [he, Complex.ofReal_zero] at hq

theorem i5C2_polynomial_eval_log_limit {p : Polynomial ℂ} {c : ℂ}
    (h : Tendsto (fun x : ℝ => p.eval (Real.log x : ℂ)) (𝓝[>] 0) (𝓝 c)) :
    p.eval 0 = c := by
  have hh := h.comp Real.tendsto_exp_atBot_nhdsGT
  exact i5C2_poly_eval_atBot (by simpa only [Function.comp_def, Real.log_exp] using hh)

theorem i5C2_polynomial_eval_log_one_sub_limit {p : Polynomial ℂ} {c : ℂ}
    (h : Tendsto (fun x : ℝ => p.eval (Real.log (1 - x) : ℂ)) (𝓝[<] 1) (𝓝 c)) :
    p.eval 0 = c := by
  have hh := h.comp QED.Polylog.tendsto_one_sub_nhdsGT_zero
  exact i5C2_polynomial_eval_log_limit (by simpa only [Function.comp_def, sub_sub_cancel] using hh)

theorem i5C2_eq_of_deriv_eq_of_finitePart {F G : ℝ → ℂ} {P Q : Polynomial ℂ}
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ d : ℂ, HasDerivAt F d s ∧ HasDerivAt G d s)
    (hF : Tendsto (fun s => F s - P.eval (Real.log s : ℂ)) (𝓝[>] 0) (𝓝 0))
    (hG : Tendsto (fun s => G s - Q.eval (Real.log s : ℂ)) (𝓝[>] 0) (𝓝 0))
    (hPQ : P.eval 0 = Q.eval 0) : EqOn F G (Ioo 0 1) := by
  intro x hx
  let c := F x - G x
  have hC : ∀ y ∈ Ioo (0 : ℝ) 1, F y - G y = c := fun y hy =>
    isOpen_Ioo.is_const_of_deriv_eq_zero (f := fun z => F z - G z) isPreconnected_Ioo
      (fun z hz => by
        obtain ⟨_, h1, h2⟩ := hd z hz
        exact (h1.fun_sub h2).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        obtain ⟨_, h1, h2⟩ := hd z hz
        simpa only [sub_self, Pi.zero_apply] using (h1.fun_sub h2).deriv) hy hx
  have hlim : Tendsto (fun y => (P - Q).eval (Real.log y : ℂ)) (𝓝[>] 0) (𝓝 c) := by
    have h := (hF.sub hG).const_sub c
    rw [sub_self, sub_zero] at h
    apply h.congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
    rw [eval_sub, ← hC y hy]
    ring
  have he := i5C2_polynomial_eval_log_limit hlim
  rw [eval_sub, hPQ, sub_self] at he
  exact sub_eq_zero.mp he.symm

end QED.ThreeLoopD
