/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H8Dilog
public import QED.ThreeLoopE.SetEI1H8Pv
public import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteAnalytic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Glued words have the same logarithms on both sides of a root

`H8Sym b f`: the expansions of `f (b + ε)` and `f (b - ε)` in powers of `log ε` have the same
polynomial, not only the same constant term (`MwordMatch`).

* `h8_poly_deriv`: the polynomial of a function with derivative `δ / ε` is a primitive of that
  of `δ`.
* `h8_glues_sym`: glued words are symmetric at every root.
* `H8Sym.jump`: then `f (b e^ε) - f (b e^(-ε))` tends to `0`, which is the hypothesis of `h8_pv`.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog Polynomial

namespace QED.ThreeLoopE

variable {F f g δ : ℝ → ℝ} {P Q : ℝ[X]} {b : ℝ}

theorem h8_antideriv (P : ℝ[X]) : ∃ Q : ℝ[X], derivative Q = P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨P', rfl⟩ := hP
    obtain ⟨Q', rfl⟩ := hQ
    exact ⟨P' + Q', derivative_add⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / (n + 1)), ?_⟩
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [derivative_monomial]
    simp [this]

/-- A polynomial whose increments tend to `0` at `-∞` is constant. -/
theorem h8_poly_const (h : Tendsto (fun T => P.eval (T + 1) - P.eval T) atBot (𝓝 0)) :
    derivative P = 0 := by
  have h1 : Tendsto (fun T => ((P.comp (X + 1) - P).comp (-X)).eval T) atTop (𝓝 0) := by
    refine (h.comp tendsto_neg_atTop_atBot).congr fun T => ?_
    simp [eval_comp]
  have h2 := (Polynomial.tendsto_nhds_iff _).1 h1
  have h3 : (P.comp (X + 1) - P).comp (-X) = 0 := leadingCoeff_eq_zero.1 h2.1
  have h4 (T : ℝ) : P.eval (T + 1) = P.eval T := by
    have := congrArg (eval (-T)) h3
    simp only [eval_comp, eval_sub, eval_add, eval_X, eval_one, eval_neg, neg_neg, eval_zero]
      at this
    linarith
  have h5 (n : ℕ) : P.eval (n : ℝ) = P.eval 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, h4, ih]
  have h6 : P = C (P.eval 0) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_)
    rintro _ ⟨n, rfl⟩
    simpa using h5 n
  rw [h6, derivative_C]

/-- **The polynomial of a primitive.** -/
theorem h8_poly_deriv (hF : I4OuterLogExpansion (𝓝[>] 0) F P)
    (hδ : I4OuterLogExpansion (𝓝[>] 0) δ Q)
    (hd : ∀ᶠ ε in 𝓝[>] 0, HasDerivAt F (δ ε / ε) ε) : derivative P = Q := by
  obtain ⟨Q', rfl⟩ := h8_antideriv Q
  rw [← sub_eq_zero, ← derivative_sub]
  refine h8_poly_const ?_
  set K : ℝ → ℝ := fun T => F (exp T) - Q'.eval T with hK
  set η : ℝ → ℝ := fun T => δ (exp T) - (derivative Q').eval T with hη
  have he := tendsto_exp_atBot_nhdsGT
  have hη0 : Tendsto η atBot (𝓝 0) := by
    simpa [hη, Function.comp_def] using (hδ 0).comp he
  have hK0 : Tendsto (fun T => K T - (P - Q').eval T) atBot (𝓝 0) := by
    refine ((hF 0).comp he).congr fun T => ?_
    simp [hK]
  have hKd : ∀ᶠ T in atBot, HasDerivAt K (η T) T := by
    filter_upwards [he.eventually hd] with T h
    refine ((h.comp T (Real.hasDerivAt_exp T)).sub (Q'.hasDerivAt T)).congr_deriv ?_
    rw [div_mul_cancel₀ _ (exp_ne_zero T)]
  have hinc : Tendsto (fun T => K (T + 1) - K T) atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro e he0
    obtain ⟨M, hM⟩ := eventually_atBot.1 (hKd.and (Metric.tendsto_nhds.1 hη0 e he0))
    filter_upwards [eventually_le_atBot (M - 1)] with T hT
    obtain ⟨ξ, hξ, h1⟩ := exists_hasDerivAt_eq_slope K η (lt_add_one T)
      (fun x hx => (hM x (by linarith [hx.2])).1.continuousAt.continuousWithinAt)
      (fun x hx => (hM x (by linarith [hx.2])).1)
    rw [add_sub_cancel_left, div_one] at h1
    rw [← h1]
    exact (hM ξ (by linarith [hξ.2])).2
  have h := (hinc.sub (hK0.comp (tendsto_atBot_add_const_right _ 1 tendsto_id))).add hK0
  simp only [sub_zero, add_zero] at h
  refine h.congr fun T => ?_
  simp only [Function.comp_apply, id]
  ring

/-- The same logarithms on both sides of `b`. -/
def H8Sym (b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ P : ℝ[X], I4OuterLogExpansion (𝓝[>] 0) (fun ε => f (b + ε)) P ∧
    I4OuterLogExpansion (𝓝[>] 0) (fun ε => f (b - ε)) P

theorem h8Sym_const (b a : ℝ) : H8Sym b fun _ => a :=
  ⟨C a, i4_outer_log_expansion_const _ a, i4_outer_log_expansion_const _ a⟩

theorem H8Sym.add (hf : H8Sym b f) (hg : H8Sym b g) : H8Sym b fun u => f u + g u := by
  obtain ⟨_, h1, h2⟩ := hf
  obtain ⟨_, h3, h4⟩ := hg
  exact ⟨_, i4_outer_log_expansion_add h1 h3, i4_outer_log_expansion_add h2 h4⟩

theorem H8Sym.mul (hf : H8Sym b f) (hg : H8Sym b g) : H8Sym b fun u => f u * g u := by
  obtain ⟨_, h1, h2⟩ := hf
  obtain ⟨_, h3, h4⟩ := hg
  exact ⟨_, i4_outer_log_expansion_mul h1 h3, i4_outer_log_expansion_mul h2 h4⟩

theorem h8Sym_sum {β : Type*} (L : List β) {F : β → ℝ → ℝ} (h : ∀ q ∈ L, H8Sym b (F q)) :
    H8Sym b fun u => (L.map fun q => F q u).sum := by
  induction L with
  | nil => simpa using h8Sym_const b 0
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h q List.mem_cons_self).add (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem h8Sym_diff (h : DifferentiableAt ℝ f b) : H8Sym b f := by
  have key (σ : ℝ) : I4OuterLogExpansion (𝓝[>] 0) (fun ε => f (b + σ * ε)) (C (f b)) := by
    simpa using i4_outer_log_expansion_of_differentiable (F := fun ε => f (b + σ * ε))
      (DifferentiableAt.comp (g := f) (f := fun ε : ℝ => b + σ * ε) 0 (by simpa using h)
        (by fun_prop))
  exact ⟨_, by simpa using key 1, by simpa [← sub_eq_add_neg] using key (-1)⟩

/-- **Glued words are symmetric at every root.** -/
theorem h8_glues_sym {L w : List ℝ} (hL : (0 :: L).Pairwise (· < ·)) (hw : ∀ a ∈ w, H8Let L a)
    (hb : b ∈ L) : H8Sym b (mwordGlues 0 L w) := by
  induction w with
  | nil => exact (funext (h8_glues_nil hL) : mwordGlues 0 L [] = fun _ => 1) ▸ h8Sym_const b 1
  | cons c w ih =>
    obtain ⟨P, h1, h2⟩ := ih fun a ha => hw a (List.mem_cons_of_mem _ ha)
    obtain ⟨A, ⟨P₁, c1, e1⟩, ⟨P₂, c2, e2⟩⟩ := h8_glues_match hL hw b hb
    have hb0 : 0 < b := List.rel_of_pairwise_cons hL hb
    have hfin : ∀ᶠ y in 𝓝[≠] b, y ∉ L := by
      have h : ({y | y ∈ L} \ {b}).Finite := L.finite_toSet.sdiff
      filter_upwards [nhdsWithin_le_nhds (h.isClosed.isOpen_compl.mem_nhds (by simp)),
        self_mem_nhdsWithin] with y h1 h2 h3
      exact h1 ⟨h3, h2⟩
    -- one side, `σ = 1` or `σ = -1`
    have key {σ : ℝ} {R : ℝ[X]} (hσ : σ * σ = 1)
        (hP : I4OuterLogExpansion (𝓝[>] 0) (fun ε => mwordGlues 0 L w (b + σ * ε)) P)
        (hR : I4OuterLogExpansion (𝓝[>] 0) (fun ε => mwordGlues 0 L (c :: w) (b + σ * ε)) R) :
        derivative R = C (if c = -b then 1 else 0) * P := by
      have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
      have hq : I4OuterLogExpansion (𝓝[>] 0) (fun ε => σ * ε * (b + σ * ε + c)⁻¹)
          (C (if c = -b then 1 else 0)) := by
        by_cases hc : c = -b
        · rw [ite_eq_left hc]
          refine i4_outer_log_expansion_congr (i4_outer_log_expansion_const _ 1) ?_
          filter_upwards [self_mem_nhdsWithin] with ε hε
          rw [hc, add_neg_cancel_comm, mul_inv_cancel₀ (mul_ne_zero hσ0 (ne_of_gt hε))]
        · rw [ite_eq_right hc]
          have hbc : b + c ≠ 0 := fun h => hc (by linarith)
          simpa using i4_outer_log_expansion_of_differentiable
            (F := fun ε => σ * ε * (b + σ * ε + c)⁻¹) (by
              refine DifferentiableAt.mul (by fun_prop) (DifferentiableAt.inv (by fun_prop) ?_)
              simpa using hbc)
      refine h8_poly_deriv hR (i4_outer_log_expansion_mul hq hP) ?_
      have ht : Tendsto (fun ε => b + σ * ε) (𝓝[>] 0) (𝓝[≠] b) := by
        refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun ε => b + σ * ε).tendsto' 0 b
          (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with ε hε h
        exact mul_ne_zero hσ0 (ne_of_gt hε) (by simpa using h)
      filter_upwards [ht.eventually hfin, ht.eventually (nhdsWithin_le_nhds (lt_mem_nhds hb0)),
        self_mem_nhdsWithin] with ε h3 h4 h5
      have h6 : HasDerivAt (fun ε => b + σ * ε) σ ε := by
        simpa using ((hasDerivAt_id ε).const_mul σ).const_add b
      refine ((h8_glues_deriv hL hw h4 h3).comp ε h6).congr_deriv ?_
      have : ε ≠ 0 := ne_of_gt h5
      field_simp
    have k1 := key (σ := 1) (R := P₁) (by simp) (by simpa using h1) (by simpa using e1)
    have k2 := key (σ := -1) (R := P₂) (by simp) (by simpa [← sub_eq_add_neg] using h2)
      (by simpa [← sub_eq_add_neg] using e2)
    have e : P₁ = P₂ := by
      have h3 : derivative (P₁ - P₂) = 0 := by rw [derivative_sub, k1, k2, sub_self]
      have h4 := eq_C_of_derivative_eq_zero h3
      rw [coeff_sub, c1, c2, sub_self, C_0] at h4
      exact sub_eq_zero.1 h4
    exact ⟨P₁, e1, e ▸ e2⟩

/-- **The jump of a symmetric function vanishes.** -/
theorem H8Sym.jump (h : H8Sym b f) (hb : 0 < b) :
    Tendsto (fun ε => f (b * exp ε) - f (b * exp (-ε))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨P, h1, h2⟩ := h
  -- both distances to `b` have the logarithm `log ε + log b` up to a small error
  have dist {s : ℝ} (hs : s * s = 1) :
      Tendsto (fun ε => s * (b * exp (s * ε) - b)) (𝓝[>] 0) (𝓝[>] 0) ∧
        I4OuterLogExpansion (𝓝[>] 0) (fun ε => P.eval (log (s * (b * exp (s * ε) - b))))
          (P.comp (X + C (log b))) := by
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    have hpos {ε : ℝ} (hε : 0 < ε) : 0 < s * (exp (s * ε) - 1) := by
      rcases mul_self_eq_one_iff.1 hs with rfl | rfl
      · simpa using hε
      · simpa using hε
    set q : ℝ → ℝ := dslope (fun ε => s * exp (s * ε)) 0 with hq
    have hd : HasDerivAt (fun ε => s * exp (s * ε)) 1 0 := by
      have h6 : HasDerivAt (fun ε => s * ε) s 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul s
      exact ((h6.exp).const_mul s).congr_deriv (by simp [hs])
    have hqd : DifferentiableAt ℝ q 0 := by
      have : AnalyticAt ℝ (fun ε => s * exp (s * ε)) 0 := by fun_prop
      obtain ⟨p, hp⟩ := this
      exact (hp.has_fpower_series_dslope_fslope).analyticAt.differentiableAt
    have hq0 : q 0 = 1 := by rw [hq, dslope_same, hd.deriv]
    have hqε {ε : ℝ} (hε : 0 < ε) : s * (b * exp (s * ε) - b) = b * (ε * q ε) := by
      rw [hq, dslope_of_ne _ hε.ne', slope_def_field]
      have : ε ≠ 0 := hε.ne'
      simp only [mul_zero, exp_zero, mul_one, sub_zero]
      field_simp
    refine ⟨tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun ε =>
      s * (b * exp (s * ε) - b)).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [mem_Ioi, show s * (b * exp (s * ε) - b) = b * (s * (exp (s * ε) - 1)) by ring]
      exact mul_pos hb (hpos hε)
    have hl : I4OuterLogExpansion (𝓝[>] 0) (fun ε => log (s * (b * exp (s * ε) - b)))
        (X + C (log b)) := by
      have h3 := i4_outer_log_expansion_of_differentiable (F := fun ε => log (q ε))
        (hqd.log (by rw [hq0]; exact one_ne_zero))
      have h4 := i4_outer_log_expansion_add (i4_outer_log_expansion_add
        (i4_outer_log_expansion_log (𝓝[>] 0)) (i4_outer_log_expansion_const _ (log b))) h3
      rw [hq0, log_one, C_0, add_zero] at h4
      refine i4_outer_log_expansion_congr h4 ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε : 0 < ε := hε
      have h5 : 0 < ε * q ε := by
        have h6 := mul_pos hb (hpos hε)
        rw [show b * (s * (exp (s * ε) - 1)) = s * (b * exp (s * ε) - b) by ring, hqε hε] at h6
        exact (mul_pos_iff_of_pos_left hb).1 h6
      rw [hqε hε, log_mul hb.ne' h5.ne', log_mul hε.ne' ((mul_pos_iff_of_pos_left hε).1 h5).ne']
      ring
    clear h1 h2
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simpa only [eval_add, add_comp] using i4_outer_log_expansion_add hP hQ
    | monomial n a =>
      simpa [monomial_comp] using i4_outer_log_expansion_mul_const
        (i4_outer_log_expansion_pow hl n) a
  obtain ⟨t1, p1⟩ := dist (s := 1) (by simp)
  obtain ⟨t2, p2⟩ := dist (s := -1) (by simp)
  have h3 := (((h1 0).comp t1).add (p1 0)).sub (((h2 0).comp t2).add (p2 0))
  simp only [add_zero, sub_zero, pow_zero, mul_one, Function.comp_def, one_mul] at h3
  refine h3.congr fun ε => ?_
  rw [show b + (b * exp ε - b) = b * exp ε by ring,
    show b - -1 * (b * exp (-1 * ε) - b) = b * exp (-ε) by rw [neg_one_mul ε]; ring]
  ring

end QED.ThreeLoopE

end
