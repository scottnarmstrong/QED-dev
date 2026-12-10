/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Set (e), master I₄: finite parts of logarithmic endpoint expansions

The expansions form an algebra because the remainder tends to zero
even after multiplication by any fixed logarithmic power. When the
function has a finite limit, the polynomial is constant.
-/

@[expose] public section

open Filter Topology Polynomial Real

namespace QED.ThreeLoopE

/-- A logarithmic expansion with a remainder negligible against every logarithmic power. -/
def I4OuterLogExpansion (l : Filter ℝ) (F : ℝ → ℝ) (P : Polynomial ℝ) : Prop :=
  ∀ n : ℕ, Tendsto (fun x => (F x - P.eval (log x)) * log x ^ n) l (𝓝 0)

theorem i4_outer_log_expansion_congr {F G : ℝ → ℝ} {l : Filter ℝ} {P : Polynomial ℝ}
    (hF : I4OuterLogExpansion l F P) (h : F =ᶠ[l] G) : I4OuterLogExpansion l G P := by
  intro n
  exact (hF n).congr' (h.mono fun x hx => by rw [hx])

theorem i4_outer_log_expansion_const (l : Filter ℝ) (a : ℝ) :
    I4OuterLogExpansion l (fun _ => a) (C a) := by
  intro n
  simpa only [eval_C, sub_self, zero_mul] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) l (𝓝 0))

theorem i4_outer_log_expansion_log (l : Filter ℝ) :
    I4OuterLogExpansion l log X := by
  intro n
  simpa only [eval_X, sub_self, zero_mul] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) l (𝓝 0))

theorem i4_outer_log_expansion_add {F G : ℝ → ℝ} {l : Filter ℝ} {P Q : Polynomial ℝ}
    (hF : I4OuterLogExpansion l F P) (hG : I4OuterLogExpansion l G Q) :
    I4OuterLogExpansion l (fun x => F x + G x) (P + Q) := by
  intro n
  refine (by simpa only [add_zero] using (hF n).add (hG n) :
    Tendsto (fun x => (F x - P.eval (log x)) * log x ^ n +
      (G x - Q.eval (log x)) * log x ^ n) l (𝓝 0)).congr ?_
  intro x
  simp only [eval_add]
  ring

theorem i4_outer_log_expansion_sub {F G : ℝ → ℝ} {l : Filter ℝ} {P Q : Polynomial ℝ}
    (hF : I4OuterLogExpansion l F P) (hG : I4OuterLogExpansion l G Q) :
    I4OuterLogExpansion l (fun x => F x - G x) (P - Q) := by
  intro n
  refine (by simpa only [sub_zero] using (hF n).sub (hG n) :
    Tendsto (fun x => (F x - P.eval (log x)) * log x ^ n -
      (G x - Q.eval (log x)) * log x ^ n) l (𝓝 0)).congr ?_
  intro x
  simp only [eval_sub]
  ring

private theorem i4_outer_remainder_mul_eval {F : ℝ → ℝ} {l : Filter ℝ}
    (h : ∀ n : ℕ, Tendsto (fun x => F x * log x ^ n) l (𝓝 0)) (P : Polynomial ℝ) (n : ℕ) :
    Tendsto (fun x => F x * P.eval (log x) * log x ^ n) l (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    refine (by simpa only [add_zero] using hp.add hq :
      Tendsto (fun x => F x * P.eval (log x) * log x ^ n +
        F x * Q.eval (log x) * log x ^ n) l (𝓝 0)).congr ?_
    intro x
    simp only [eval_add]
    ring
  | monomial m a =>
    refine (by simpa only [mul_zero] using (h (m + n)).const_mul a :
      Tendsto (fun x => a * (F x * log x ^ (m + n))) l (𝓝 0)).congr ?_
    intro x
    simp only [eval_monomial, pow_add]
    ring

theorem i4_outer_log_expansion_mul {F G : ℝ → ℝ} {l : Filter ℝ} {P Q : Polynomial ℝ}
    (hF : I4OuterLogExpansion l F P) (hG : I4OuterLogExpansion l G Q) :
    I4OuterLogExpansion l (fun x => F x * G x) (P * Q) := by
  intro n
  let f := fun x => F x - P.eval (log x)
  let g := fun x => G x - Q.eval (log x)
  have f₀ : Tendsto f l (𝓝 0) := by simpa only [f, pow_zero, mul_one] using hF 0
  have ha := (hG n).mul f₀
  have hb := i4_outer_remainder_mul_eval hF Q n
  have hc := i4_outer_remainder_mul_eval hG P n
  have h : Tendsto (fun x => g x * log x ^ n * f x + f x * Q.eval (log x) * log x ^ n +
      g x * P.eval (log x) * log x ^ n) l (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (ha.add hb).add hc
  refine h.congr ?_
  intro x
  simp only [f, g, eval_mul]
  ring

theorem i4_outer_finite_part_eq {F : ℝ → ℝ} {a : ℝ} {l : Filter ℝ} [l.NeBot]
    {P : Polynomial ℝ} (hlog : Tendsto log l atBot)
    (hF : Tendsto F l (𝓝 a)) (hP : I4OuterLogExpansion l F P) :
    a = P.coeff 0 := by
  have h₀ : Tendsto (fun x => F x - P.eval (log x)) l (𝓝 0) := by
    simpa only [pow_zero, mul_one] using hP 0
  have h : Tendsto (fun x => P.eval (log x)) l (𝓝 a) := by
    simpa only [sub_sub_cancel, sub_zero] using hF.sub h₀
  have hp : P.degree ≤ 0 := by
    by_contra! hpos
    have hu := (Polynomial.abs_tendsto_atBot P hpos).comp hlog
    exact (not_tendsto_atTop_of_tendsto_nhds h.abs) hu
  rw [P.eq_C_of_degree_le_zero hp] at h ⊢
  have hh : Tendsto (fun _ : ℝ => P.coeff 0) l (𝓝 a) := by simpa only [eval_C] using h
  simpa only [coeff_C_zero] using tendsto_nhds_unique hh tendsto_const_nhds

end QED.ThreeLoopE

end
