/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Ring

/-!
# Finite part of an integrable radial primitive

If a combined primitive has a finite limit, the negative powers and the
nonconstant logarithms at power zero cancel. Its finite limit is then
the constant term of its power-log expansion.
-/

public section

open Real Polynomial Set Filter Topology
open scoped BigOperators

namespace QED.ThreeLoopE

/-- A positive real power dominates any polynomial in the endpoint logarithm. -/
theorem tendsto_i1RadialPowLog_zero {n : ℝ} (hn : 0 < n) (P : ℝ[X]) :
    Tendsto (fun t : ℝ => t^n * P.eval (log t)) (𝓝[>] 0) (𝓝 0) := by
  let c := n
  let Q : ℝ[X] := P.comp (C (-c⁻¹)*X)
  have hc : 0 < c := hn
  have H := (Q.tendsto_div_exp_atTop).comp
    (tendsto_log_nhdsGT_zero.atBot_mul_neg (neg_lt_zero.mpr hc)
      (tendsto_const_nhds (x := -c)))
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hQ : Q.eval (-c * log t) = P.eval (log t) := by
    simp only [Q, eval_comp, eval_mul, eval_C, eval_X]
    congr 1
    field_simp [hc.ne']
  have hE : exp (-c * log t) = (t^n)⁻¹ := by
    rw [show -c * log t = -(n * log t) by unfold c; ring, exp_neg,
      ← Real.log_rpow ht', exp_log (Real.rpow_pos_of_pos ht' _)]
  simp only [Function.comp_apply, hQ, hE, div_inv_eq_mul, mul_comm]

private theorem i1RadialPolynomial_positive_power_zero {n : ℤ} (hn : 0 < n) (P : ℝ[X]) :
    Tendsto (fun t : ℝ => t^n * P.eval (log t)) (𝓝[>] 0) (𝓝 0) := by
  have H := tendsto_i1RadialPowLog_zero (n := (n : ℝ)) (by exact_mod_cast hn) P
  simpa only [Real.rpow_intCast] using H

private theorem i1RadialPolynomial_log_constant {P : ℝ[X]} {A : ℝ}
    (h : Tendsto (fun t : ℝ => P.eval (log t)) (𝓝[>] 0) (𝓝 A)) :
    P = C A := by
  have hd : P.degree ≤ 0 := by
    by_contra! hdeg
    have H := (P.abs_tendsto_atBot hdeg).comp tendsto_log_nhdsGT_zero
    exact not_tendsto_nhds_of_tendsto_atTop H _ h.abs
  have he : P = C (P.coeff 0) := eq_C_of_degree_le_zero hd
  have hval : Tendsto (fun _ : ℝ => P.coeff 0) (𝓝[>] 0) (𝓝 A) := by
    apply h.congr
    intro t
    calc
      P.eval (log t) = (C (P.coeff 0)).eval (log t) := congrArg (eval (log t)) he
      _ = _ := eval_C
  exact he.trans (congrArg C (tendsto_nhds_unique tendsto_const_nhds hval))

private theorem i1RadialTendsto_finset_sum_zero (T : Finset ℤ) (f : ℤ → ℝ → ℝ)
    (h : ∀ i ∈ T, Tendsto (f i) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => ∑ i ∈ T, f i t) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum T h

private theorem i1RadialLaurentLog_no_negative (S : Finset ℤ) (P : ℤ → ℝ[X]) {A : ℝ}
    (h : Tendsto (fun t : ℝ => ∑ n ∈ S, t^n * (P n).eval (log t)) (𝓝[>] 0) (𝓝 A)) :
    ∀ n ∈ S, n < 0 → P n = 0 := by
  classical
  by_contra! hbad
  obtain ⟨r, hr, hneg, hp⟩ := hbad
  let V := S.filter fun r => r < 0 ∧ P r ≠ 0
  have hV : V.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr,hneg,hp⟩⟩
  let j := V.min' hV
  have hj : j ∈ V := Finset.min'_mem _ _
  obtain ⟨hjs,hjn,hjP⟩ := Finset.mem_filter.mp hj
  have hz : Tendsto (fun t : ℝ => t^(-j)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [eval_one, mul_one] using
      i1RadialPolynomial_positive_power_zero (neg_pos.mpr hjn) 1
  have hsum : Tendsto (fun t : ℝ => ∑ n ∈ S, t^(n-j) * (P n).eval (log t))
      (𝓝[>] 0) (𝓝 0) := by
    have H := (hz.mul h)
    rw [zero_mul] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← mul_assoc, ← zpow_add₀ ht'.ne', neg_add_eq_sub]
  have hrest : Tendsto (fun t : ℝ => ∑ n ∈ S.erase j, t^(n-j) * (P n).eval (log t))
      (𝓝[>] 0) (𝓝 0) := by
    apply i1RadialTendsto_finset_sum_zero
    intro n hn
    obtain ⟨hnj,hnS⟩ := Finset.mem_erase.mp hn
    rcases lt_or_gt_of_ne hnj with hlt | hgt
    · have hp0 : P n = 0 := by
        by_contra hnP
        have hnV : n ∈ V := Finset.mem_filter.mpr ⟨hnS, hlt.trans hjn, hnP⟩
        exact (not_lt_of_ge (Finset.min'_le V n hnV)) hlt
      simp only [hp0, eval_zero, mul_zero, tendsto_const_nhds]
    · exact i1RadialPolynomial_positive_power_zero (sub_pos.mpr hgt) _
  have H := hsum.sub hrest
  rw [sub_zero] at H
  have H' : Tendsto (fun t : ℝ => (P j).eval (log t)) (𝓝[>] 0) (𝓝 0) := by
    apply H.congr
    intro t
    rw [← Finset.sum_erase_add _ _ hjs, sub_self, zpow_zero, one_mul, add_sub_cancel_left]
  exact hjP (by simpa only [map_zero] using i1RadialPolynomial_log_constant H')

/-- The finite limit of a power-log expansion is its coefficient at zero power and log degree. -/
theorem i1RadialLaurentLog_limit (S : Finset ℤ) (P : ℤ → ℝ[X]) (A : ℝ)
    (h : Tendsto (fun t : ℝ => ∑ n ∈ S, t^n * (P n).eval (log t)) (𝓝[>] 0) (𝓝 A)) :
    (∀ n ∈ S, n < 0 → P n = 0) ∧ (0 ∈ S → P 0 = C A) ∧ (0 ∉ S → A = 0) := by
  classical
  have hneg := i1RadialLaurentLog_no_negative S P h
  have hrest : Tendsto (fun t : ℝ => ∑ n ∈ S.erase 0, t^n * (P n).eval (log t))
      (𝓝[>] 0) (𝓝 0) := by
    apply i1RadialTendsto_finset_sum_zero
    intro n hn
    obtain ⟨hn0,hnS⟩ := Finset.mem_erase.mp hn
    rcases lt_or_gt_of_ne hn0 with hlt | hgt
    · simp only [hneg n hnS hlt, eval_zero, mul_zero, tendsto_const_nhds]
    · exact i1RadialPolynomial_positive_power_zero hgt _
  refine ⟨hneg, fun h0 => ?_, fun h0 => ?_⟩
  · apply i1RadialPolynomial_log_constant
    have H := h.sub hrest
    rw [sub_zero] at H
    apply H.congr
    intro t
    rw [← Finset.sum_erase_add _ _ h0, zpow_zero, one_mul, add_sub_cancel_left]
  · have H := hrest
    rw [Finset.erase_eq_of_notMem h0] at H
    exact tendsto_nhds_unique h H

end QED.ThreeLoopE
