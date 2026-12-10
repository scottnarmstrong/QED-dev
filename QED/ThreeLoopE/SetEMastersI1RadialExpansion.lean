/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1RadialHyperlog
public import QED.ThreeLoopE.SetEMastersI1RadialFinitePart
public import QED.ThreeLoopE.SetEMastersI1RadialLogPolynomial
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import QED.ThreeLoopE.SetEMastersI1RadialRemainder

/-!
# Power-log expansions at a finite radial endpoint

The expansion of an iterated logarithm is built by induction on its word.
A zero letter decrements every exponent in the derivative. Other letters
use a finite geometric expansion. Integrating the controlled remainder
supplies a finite constant of integration.
-/

public section

open Set Real Filter Topology Polynomial Asymptotics
open scoped BigOperators

namespace QED.ThreeLoopE

/-- A finite list of terms, each a nonnegative power times a log polynomial. -/
@[expose] noncomputable def i1RadialLogSum (P : List (ℕ × ℝ[X])) (t : ℝ) : ℝ :=
  (P.map (fun p => t^p.1 * p.2.eval (log t))).sum

private noncomputable def i1RadialLogSumPrim (P : List (ℕ × ℝ[X])) :
    List (ℕ × ℝ[X]) :=
  P.map (fun p => (p.1, i1RadialLogPrimitiveCoeff (p.1 : ℤ) p.2))

private theorem hasDerivAt_i1RadialLogSumPrim (P : List (ℕ × ℝ[X])) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (i1RadialLogSum (i1RadialLogSumPrim P)) (x⁻¹*i1RadialLogSum P x) x := by
  induction P with
  | nil =>
    change HasDerivAt (fun _ : ℝ => (0 : ℝ)) (x⁻¹*0) x
    rw [mul_zero]
    exact hasDerivAt_const x 0
  | cons p P ih =>
    obtain ⟨n,Q⟩ := p
    have H := hasDerivAt_i1RadialLogPrimitive (n : ℤ) Q hx
    have Hd : HasDerivAt (fun t => t^n * (i1RadialLogPrimitiveCoeff (n : ℤ) Q).eval (log t))
        (x⁻¹*(x^n * Q.eval (log x))) x := by
      convert H using 1
      · funext t
        rw [zpow_natCast]
      · rw [zpow_sub₀ hx.ne', zpow_natCast, zpow_one, div_eq_mul_inv]
        ring
    have he (t : ℝ) : i1RadialLogSum (i1RadialLogSumPrim ((n,Q)::P)) t =
        t^n*(i1RadialLogPrimitiveCoeff (n : ℤ) Q).eval (log t) +
          i1RadialLogSum (i1RadialLogSumPrim P) t := rfl
    rw [show i1RadialLogSum (i1RadialLogSumPrim ((n,Q)::P)) = _ from funext he]
    have h := Hd.add ih
    refine h.congr_deriv ?_
    simp only [i1RadialLogSum, List.map_cons, List.sum_cons, mul_add]

private theorem tendsto_i1RadialLogSum_weighted (P : List (ℕ × ℝ[X])) :
    Tendsto (fun t : ℝ => t^(1/2 : ℝ)*i1RadialLogSum P t) (𝓝[>] 0) (𝓝 0) := by
  induction P with
  | nil =>
    simp [i1RadialLogSum]
  | cons p P ih =>
    have hp : (0 : ℝ) < 1/2+(p.1 : ℝ) := by positivity
    have H := (tendsto_i1RadialPowLog_zero hp p.2).add ih
    rw [zero_add] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [Real.rpow_add ht', Real.rpow_natCast]
    simp only [i1RadialLogSum, List.map_cons, List.sum_cons]
    ring

private theorem i1RadialLogSum_bigO (P : List (ℕ × ℝ[X])) :
    i1RadialLogSum P =O[𝓝[>] 0] (fun t : ℝ => t^(-(1/2) : ℝ)) := by
  have H := tendsto_i1RadialLogSum_weighted P
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (tendsto_order.mp H.norm).2 1 (by norm_num)] with t ht hu
  have ht' : 0 < t := ht
  simp only [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht'.le _),
    one_mul] at hu ⊢
  rw [Real.rpow_neg ht'.le]
  simpa only [mul_one] using ((lt_inv_mul_iff₀ (Real.rpow_pos_of_pos ht' _)).mpr hu).le

private theorem i1RadialRpow_bigO {r p : ℝ} (h : r ≤ p) :
    (fun t : ℝ => t^p) =O[𝓝[>] 0] (fun t : ℝ => t^r) := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le h

private theorem i1RadialBigO_mul {f g : ℝ → ℝ} {a b : ℝ}
    (hf : f =O[𝓝[>] 0] (fun t : ℝ => t^a))
    (hg : g =O[𝓝[>] 0] (fun t : ℝ => t^b)) :
    (fun t => f t*g t) =O[𝓝[>] 0] (fun t : ℝ => t^(a+b)) := by
  refine (hf.mul hg).congr' Filter.EventuallyEq.rfl ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (Real.rpow_add (show 0 < t from ht) a b).symm

private theorem exists_i1RadialIntegratedBigO {f f' : ℝ → ℝ} {p a : ℝ} (ha : 0 < a) (hp : 0 < p)
    (h : ∀ t ∈ Ioo (0 : ℝ) a, HasDerivAt f (f' t) t)
    (h' : f' =O[𝓝[>] 0] (fun t : ℝ => t^(p-1))) :
    ∃ C : ℝ, (fun t => f t-C) =O[𝓝[>] 0] (fun t : ℝ => t^p) := by
  obtain ⟨K,hK,hB⟩ := h'.exists_pos
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset ha |>.mp hB.bound
  have hr (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) b) : |f' t| ≤ K*t^(p-1) := by
    have H := hb' ht
    change ‖f' t‖ ≤ K * ‖t^(p-1)‖ at H
    simpa only [Real.norm_eq_abs, norm_of_nonneg (Real.rpow_nonneg ht.1.le _)] using H
  obtain ⟨C,_,hC⟩ := exists_i1RadialRemainder_limit hb.1 hp hK.le
    (fun t ht => h t ⟨ht.1,ht.2.trans_le hb.2⟩) hr
  refine ⟨C,isBigO_iff.mpr ⟨K/p, ?_⟩⟩
  filter_upwards [Ioo_mem_nhdsGT hb.1] with t ht
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.1.le _)] using hC t ht


private noncomputable def i1RadialKernelTaylor (a : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, (-1/a^(j+1))*t^j

private theorem i1RadialKernelTaylor_exact {a t : ℝ} (ha : a ≠ 0) (hta : t ≠ a) (N : ℕ) :
    (t-a)⁻¹ - i1RadialKernelTaylor a N t = (1/a^N)*t^N*(t-a)⁻¹ := by
  induction N with
  | zero => simp [i1RadialKernelTaylor]
  | succ N ih =>
    rw [i1RadialKernelTaylor, Finset.sum_range_succ, ← i1RadialKernelTaylor, sub_add_eq_sub_sub,
      ih, pow_succ a, pow_succ t]
    field_simp [ha, sub_ne_zero.mpr hta]
    ring

private theorem i1RadialKernel_bigO_zero_power {a : ℝ} (ha : a ≠ 0) :
    (fun t : ℝ => (t-a)⁻¹) =O[𝓝[>] 0] (fun t : ℝ => t^(0 : ℝ)) := by
  have H : ContinuousAt (fun t : ℝ => (t-a)⁻¹) 0 :=
    (continuous_id.sub continuous_const).continuousAt.inv₀ (by simpa using ha)
  simpa only [Real.rpow_zero] using
    (H.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).isBigO_one ℝ

private theorem i1RadialKernelTaylor_bigO {a : ℝ} (ha : a ≠ 0) (N : ℕ) :
    (fun t => (t-a)⁻¹ - i1RadialKernelTaylor a N t) =O[𝓝[>] 0]
      (fun t : ℝ => t^(N : ℝ)) := by
  have hP : (fun t : ℝ => (1/a^N)*t^N) =O[𝓝[>] 0] (fun t : ℝ => t^(N : ℝ)) := by
    simpa only [Real.rpow_natCast] using
      (isBigO_refl (fun t : ℝ => t^N) (𝓝[>] (0 : ℝ))).const_mul_left (1/a^N)
  have H := i1RadialBigO_mul hP (i1RadialKernel_bigO_zero_power ha)
  simp only [add_zero] at H
  refine H.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr ha)] with t ht
  have hta : t ≠ a := by
    intro h
    rw [h, abs_of_pos (h ▸ ht.1)] at ht
    exact (lt_irrefl _ ht.2)
  exact (i1RadialKernelTaylor_exact ha hta N).symm

private noncomputable def i1RadialKernelTerms (a : ℝ) (N : ℕ) (P : List (ℕ × ℝ[X])) :
    List (ℕ × ℝ[X]) :=
  (List.range N).flatMap fun j =>
    P.map (fun p => (p.1+j+1, C (-1/a^(j+1))*p.2))

private theorem i1RadialLogSum_append (P Q : List (ℕ × ℝ[X])) (t : ℝ) :
    i1RadialLogSum (P++Q) t = i1RadialLogSum P t + i1RadialLogSum Q t := by
  simp [i1RadialLogSum]

private theorem i1RadialKernelTerms_eval (a : ℝ) (N : ℕ) (P : List (ℕ × ℝ[X])) (t : ℝ) :
    i1RadialLogSum (i1RadialKernelTerms a N P) t =
      t*i1RadialKernelTaylor a N t*i1RadialLogSum P t := by
  have hshift (j : ℕ) :
      i1RadialLogSum (P.map (fun p => (p.1+j+1, C (-1/a^(j+1))*p.2))) t =
        ((-1/a^(j+1))*t^(j+1))*i1RadialLogSum P t := by
    induction P with
    | nil => simp [i1RadialLogSum]
    | cons p P ih =>
      have hh : i1RadialLogSum (P.map (fun p => (p.1+j+1, C (-1/a^(j+1))*p.2))) t =
          ((-1/a^(j+1))*t^(j+1))*i1RadialLogSum P t := ih
      change t^(p.1+j+1) * (C (-1/a^(j+1))*p.2).eval (log t) +
        i1RadialLogSum (P.map (fun p => (p.1+j+1, C (-1/a^(j+1))*p.2))) t = _
      rw [hh]
      simp only [i1RadialLogSum, List.map_cons, List.sum_cons, eval_mul, eval_C,
        Nat.add_assoc, pow_add]
      ring
  induction N with
  | zero => simp [i1RadialKernelTerms, i1RadialKernelTaylor, i1RadialLogSum]
  | succ N ih =>
    rw [i1RadialKernelTerms, List.range_succ, List.flatMap_append, i1RadialLogSum_append,
      ← i1RadialKernelTerms, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hshift, show i1RadialKernelTaylor a (N+1) t =
        i1RadialKernelTaylor a N t + (-1/a^(N+1))*t^N by
      exact Finset.sum_range_succ _ _]
    rw [pow_succ t]
    ring

/-- At scale zero a pole-free word has a finite power-log expansion to any prescribed order. -/
theorem exists_i1RadialHyperlog_powerLog {a b : ℝ} (hb : b ∈ Ioo (0 : ℝ) a)
    (w : List ℝ) (hw : ∀ r ∈ w, r ∉ Ioo (0 : ℝ) a) (N : ℕ) :
    ∃ P : List (ℕ × ℝ[X]),
      (fun t => i1RadialHyperlog b w t - i1RadialLogSum P t) =O[𝓝[>] 0]
        (fun t : ℝ => t^((N : ℝ)+1/2)) := by
  induction w with
  | nil =>
    use [(0,1)]
    simp only [i1RadialHyperlog, i1RadialLogSum, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, pow_zero, eval_one, mul_one, add_zero, sub_self]
    exact isBigO_zero _ _
  | cons r w ih =>
    have hr := hw r (List.mem_cons_self ..)
    have htail : ∀ c ∈ w, c ∉ Ioo (0 : ℝ) a := fun c hc => hw c (List.mem_cons_of_mem _ hc)
    obtain ⟨P,hP⟩ := ih htail
    let p : ℝ := (N : ℝ)+1/2
    have hp : 0 < p := by dsimp [p]; positivity
    let B := if r = 0 then P else i1RadialKernelTerms r N P
    let J (t : ℝ) := i1RadialHyperlog b (r::w) t - i1RadialLogSum (i1RadialLogSumPrim B) t
    let J' (t : ℝ) := (t-r)⁻¹*i1RadialHyperlog b w t - t⁻¹*i1RadialLogSum B t
    have hJ (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) a) : HasDerivAt J (J' t) t :=
      (hasDerivAt_i1RadialHyperlog hb ht w hw).sub (hasDerivAt_i1RadialLogSumPrim B ht.1)
    have hJ' : J' =O[𝓝[>] 0] (fun t : ℝ => t^(p-1)) := by
      by_cases h : r = 0
      · have hk : (fun t : ℝ => t⁻¹) =O[𝓝[>] 0] (fun t : ℝ => t^(-1 : ℝ)) := by
          refine (isBigO_refl (fun t : ℝ => t⁻¹) (𝓝[>] (0 : ℝ))).congr'
            Filter.EventuallyEq.rfl ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          rw [Real.rpow_neg (show 0 < t from ht).le, Real.rpow_one]
        have H := i1RadialBigO_mul hk hP
        rw [show (-1 : ℝ)+((N : ℝ)+1/2)=p-1 by unfold p; ring] at H
        simpa only [B, ite_eq_left h, J', h, sub_zero, mul_sub, ← sub_eq_add_neg]
          using H
      · have H0 := i1RadialBigO_mul (i1RadialKernel_bigO_zero_power h) hP
        simp only [zero_add] at H0
        have H1 := i1RadialBigO_mul (i1RadialKernelTaylor_bigO h N) (i1RadialLogSum_bigO P)
        have H2 : (fun t : ℝ => t^p) =O[𝓝[>] 0] (fun t : ℝ => t^(p-1)) :=
          i1RadialRpow_bigO (by linarith)
        rw [show (N : ℝ) + -(1/2)=p-1 by unfold p; ring] at H1
        refine ((H0.trans H2).add H1).congr' ?_ Filter.EventuallyEq.rfl
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : 0 < t := ht
        simp only [J', B, ite_eq_right h, i1RadialKernelTerms_eval]
        rw [mul_assoc t, ← mul_assoc t⁻¹ t, inv_mul_cancel₀ ht'.ne', one_mul]
        ring
    obtain ⟨C,hC⟩ := exists_i1RadialIntegratedBigO (hb.1.trans hb.2) hp hJ hJ'
    refine ⟨(0, Polynomial.C C)::i1RadialLogSumPrim B, hC.congr_left fun t => ?_⟩
    simp only [J, i1RadialLogSum, List.map_cons, List.sum_cons, pow_zero, eval_C, one_mul]
    ring

end QED.ThreeLoopE
