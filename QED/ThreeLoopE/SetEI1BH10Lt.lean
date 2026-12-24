/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BJoinLt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import QED.Polylog.FinitePartReparMaps
import QED.ThreeLoopE.SetEI1TabWA
import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteAnalytic

/-!
# The half `p < q` of `H10`

`i1BH10Lt_of_limits` is `I1BH10Lt`, **under four hypotheses that are not proved in this file**: the
row pair is in the class, and `I1BLtLimH`, `I1BLtLimPhi`, `I1BLtLimC`.
-/

@[expose] public section

open MeasureTheory Real Set QED.Polylog Filter Topology Polynomial

namespace QED.ThreeLoopE

/-- The expansion at `0` of a function of the class. -/
theorem expansion_zero_of_wexpE {h : ℝ → ℝ} (hh : WexpE fun T => h (exp T)) :
    ∃ P, I4OuterLogExpansion (𝓝[>] 0) h P := by
  obtain ⟨P, _, ⟨e, he, h1⟩, _⟩ := hh.expansion
  obtain ⟨A, _, h1⟩ := h1 _ (half_pos he) (half_lt_self he)
  refine ⟨P, fun n => ?_⟩
  have h2 := expansion_zero_of_bound (f := fun x => h x - P.eval (log x)) (A := A) (half_pos he)
    (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have h3 := h1 (log x) 0 le_rfl
      beta_reduce at h3
      rw [exp_log hx] at h3
      rw [rpow_def_of_pos hx]
      exact h3.trans_eq (by ring_nf)) n
  simpa using h2

/-- From the outer variable `w` to `g`, without a shift: the function tends to `0` for `w → 0`. -/
theorem i1BLt_faceE (k : ℕ) : HasFP (fun w => i1BLtH k w * log (1 + w) ^ (k + 1) / (k + 1))
    (FP fun g => i1CorrELt k g * log ((1 + g) ^ 2 / g ^ 2) ^ (k + 1) / (k + 1)) := by
  set f : ℝ → ℝ := fun w => i1BLtH k w * log (1 + w) ^ (k + 1) / (k + 1) with hf
  have hE : WexpE fun T => f (exp T) := by
    have h1 : WexpE fun T => softL T ^ (k + 1) := by
      generalize k + 1 = n
      induction n with
      | zero => simpa using WexpE.const 1
      | succ n ih => simpa only [pow_succ] using ih.mul wexpE_softL
    convert ((i1BLtH_reg k).1.mul h1).mul (.const ((k : ℝ) + 1)⁻¹) using 2 with T
    simp only [hf, softL]
    ring
  obtain ⟨_, P, Q, hi, _⟩ := (hE.classE.congr (g := f) fun w hw => by rw [exp_log hw]).fpable
  have hP : P = 0 := by
    refine poly_eq_of_integrable hi ?_
    obtain ⟨R, hR⟩ := expansion_zero_of_wexpE (i1BLtH_reg k).1
    have h1 : I4OuterLogExpansion (𝓝[>] 0) (fun w => log (1 + w)) 0 := by
      have := i4_outer_log_expansion_of_differentiable (F := fun w => log (1 + w))
        (((differentiableAt_const 1).add differentiableAt_id).log (by norm_num))
      simpa using this
    have h2 := i4_outer_log_expansion_mul (i4_outer_log_expansion_mul hR
      (i4_outer_log_expansion_pow h1 (k + 1))) (i4_outer_log_expansion_const _ ((k : ℝ) + 1)⁻¹)
    rw [zero_pow (Nat.succ_ne_zero k), mul_zero, zero_mul] at h2
    exact expansion_lim h2
  subst hP
  have h1 := (hasFP_comp_quad hi).comp_inv
  simp only [eval_zero, intervalIntegral.integral_zero, sub_zero] at h1
  have h2 : HasFP (fun g => i1CorrELt k g * log ((1 + g) ^ 2 / g ^ 2) ^ (k + 1) / (k + 1))
      (∫ x, (f x - logTail 0 Q x) ∂dlogMeasure) := by
    refine h1.congr fun g hg => ?_
    have e1 : g⁻¹ * (2 + g⁻¹) = (2 * g + 1) / g ^ 2 := by field_simp
    have e2 : 1 + (2 * g + 1) / g ^ 2 = (1 + g) ^ 2 / g ^ 2 := by field_simp; ring
    simp only [hf, e1, i1BLtH, i1BG_unique hg, e2]
    field_simp
  rw [h2.fp_eq]
  exact ⟨0, Q, hi, rfl⟩

/-- The coefficients at the corners are in the class: they are limits of the density. -/
theorem i1BLt_face_mem {a : ℕ → ℝ → ℝ} {k : ℕ} (hk : WexpE fun T => a k (exp T)) :
    FPable fun v => a k v * (-log (1 + v)) ^ (k + 1) / (k + 1) := by
  have h1 : WexpE fun T => (-softL T) ^ (k + 1) := by
    generalize k + 1 = n
    induction n with
    | zero => simpa using WexpE.const 1
    | succ n ih =>
      convert ih.mul ((WexpE.const (-1)).mul wexpE_softL) using 2 with T
      ring
  refine (((hk.mul h1).mul (.const ((k : ℝ) + 1)⁻¹)).classE.congr fun v hv => ?_).fpable
  simp only [softL, exp_log hv]
  ring

theorem i1BLt_sum_four {F : ℕ → ℝ → ℝ} (h2 : ∀ k, F (k + 2) = fun _ => 0) (l : ℝ → ℝ) :
    (∑ k ∈ Finset.range 4, FP fun v => F k v * l v ^ (k + 1) / (k + 1)) =
      ∑ k ∈ Finset.range 2, FP fun v => F k v * l v ^ (k + 1) / (k + 1) := by
  rw [show 4 = 2 + 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_succ (n := 2)]
  simp only [show F 2 = fun _ => 0 from h2 0, show F (2 + 1) = fun _ => 0 from h2 1, zero_mul,
    zero_div, (hasFP_const 0).fp_eq, add_zero]

/-- The shift from the change of the outer variable. -/
theorem i1BLt_shift : ∫ x in (0)..log 2, ∑ k ∈ Finset.range 4,
    x ^ k * (FP (i1CorrHLt k) + ∫ u in (-x)..0, (i1BLtTail k).eval u) = i1CorrShiftLt := by
  have e0 (x : ℝ) : ∫ u in (-x)..0, (i1BLtTail 0).eval u = -(π ^ 2 / 6) * x ^ 2 - x ^ 4 / 16 := by
    have : ∀ u, (i1BLtTail 0).eval u = 2 * (π ^ 2 / 6) * u ^ 1 + 1 / 4 * u ^ 3 := fun u => by
      simp [i1BLtTail]
    simp only [this]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      integral_pow]
    norm_num
    ring
  have e1 (x : ℝ) : ∫ u in (-x)..0, (i1BLtTail 1).eval u = x ^ 3 / 12 := by
    have : ∀ u, (i1BLtTail 1).eval u = 1 / 4 * u ^ 2 := fun u => by simp [i1BLtTail]
    simp only [this]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  have e2 (k : ℕ) (x : ℝ) : FP (i1CorrHLt (k + 2)) +
      ∫ u in (-x)..0, (i1BLtTail (k + 2)).eval u = 0 := by
    have : i1CorrHLt (k + 2) = fun _ => 0 := by funext x; simp [i1CorrHLt]
    simp [this, i1BLtTail, (hasFP_const 0).fp_eq]
  have e (x : ℝ) : ∑ k ∈ Finset.range 4,
      x ^ k * (FP (i1CorrHLt k) + ∫ u in (-x)..0, (i1BLtTail k).eval u) =
      FP (i1CorrHLt 0) * x ^ 0 + FP (i1CorrHLt 1) * x ^ 1 +
        (-(π ^ 2 / 6) * x ^ 2 + 1 / 48 * x ^ 4) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, e0, e1]
    have h2 := e2 0 x
    have h3 := e2 1 x
    norm_num at h2 h3 ⊢
    rw [h2, h3]
    ring
  simp only [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  rw [i1CorrShiftLt]
  norm_num
  ring

/-- **The half `p < q` of `H10`**, from the row pair in the class and three limits. -/
theorem i1BH10Lt_of_limits (hA : WexpMem {0, 1} (i1BLtRho i1BLtA)) (hH : I1BLtLimH)
    (hP : I1BLtLimPhi) (hC : I1BLtLimC) : I1BH10Lt := by
  intro hF a ha
  have hD := i1BLt_mem hA
  have hb := i1BLt_cutLtBase hD hF hH hP hC
  have hc := hb.cutLt
  have h1 : HasIterFP (fun s g => i1BLt s (g⁻¹ * (2 + g⁻¹)) * ((2 + 2 * g⁻¹) / (2 + g⁻¹))) a := by
    obtain ⟨G, h1, h2⟩ := ha
    refine ⟨G, ?_, h2⟩
    filter_upwards [h1, ae_dlog_pos] with g hg hg0
    refine hg.congr fun s hs => ?_
    rw [i1BLt_eq hs hg0]
    have e1 : g⁻¹ * (2 + g⁻¹) = (2 * g + 1) / g ^ 2 := by field_simp
    have e2 : (2 + 2 * g⁻¹) / (2 + g⁻¹) = 2 * (g + 1) / (2 * g + 1) := by field_simp
    rw [e1, e2]
  have h2 := HasIterFP.of_outer_quad hD (fun s hs => i1BLt_tendsto_zero hD hF hs) hH
    (t := i1BLtTail) (fun k _ => i1BLtTail_lim k) (fun w hw => hc.fpable hw) h1
  rw [i1BLt_shift] at h2
  -- the coefficients at the corners are in the class
  have mH (k : ℕ) (hk : k < 4) : WexpE fun T => i1CorrHLt k (exp T) := by
    have h3 := hb.w_zero.coef_mem (K := 4) (A := fun k X => (-1) ^ k * i1CorrHLt k (exp X))
      (fun X => by
        have h4 := (hH _ (exp_pos X)).comp (tendsto_nhdsWithin_iff.2
          ⟨tendsto_exp_neg_atTop_nhds_zero, .of_forall fun Y => exp_pos (-Y)⟩)
        refine h4.congr fun Y => ?_
        simp only [Function.comp_apply, cutPoly_eval, log_exp, ← exp_add, ← sub_eq_add_neg]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by rw [neg_pow Y]; ring) hk
    convert (WexpE.const ((-1) ^ k)).mul h3 using 2 with T
    rw [← mul_assoc, ← mul_pow]
    simp
  have mP (k : ℕ) (hk : k < 4) : WexpE fun T => i1CorrPhiLt k (exp T) :=
    hb.w_top.coef_mem (K := 4) (A := fun k X => i1CorrPhiLt k (exp X)) (fun X => by
      refine ((hP _ (exp_pos X)).comp tendsto_exp_atTop).congr fun Y => ?_
      simp only [Function.comp_apply, cutPoly_eval, log_exp, ← exp_add]
      congr 1
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _) hk
  have f1 : HasFP (fun w => cutInt 4 (fun k => i1BLtH k w) (log (1 + w))) (-i1CorrE1) := by
    have h3 := hasFP_cutInt (K := 4) (a := i1BLtH) (l := fun w => log (1 + w)) fun k _ =>
      (i1BLt_faceE k).fpable
    convert h3 using 1
    rw [i1CorrE1, neg_neg]
    exact Finset.sum_congr rfl fun k _ => (i1BLt_faceE k).fp_eq.symm
  have f0 : HasFP (fun v => cutInt 4 (fun k => i1CorrHLt k v) (-log (1 + v))) (-i1CorrC6Lt) := by
    have h3 := hasFP_cutInt (K := 4) (a := i1CorrHLt) (l := fun w => -log (1 + w)) fun k hk =>
      i1BLt_face_mem (mH k hk)
    rwa [i1BLt_sum_four (fun k => by funext x; simp [i1CorrHLt]) fun w => -log (1 + w),
      ← neg_neg (∑ k ∈ Finset.range 2, _), ← i1CorrC6Lt] at h3
  have f2 : HasFP (fun v => cutInt 4 (fun k => i1CorrPhiLt k v) (-log (1 + v))) i1CorrC4 := by
    have h3 := hasFP_cutInt (K := 4) (a := i1CorrPhiLt) (l := fun w => -log (1 + w)) fun k hk =>
      i1BLt_face_mem (mP k hk)
    rwa [i1BLt_sum_four (fun k => by funext x; simp [i1CorrPhiLt]) fun w => -log (1 + w),
      ← i1CorrC4] at h3
  have h3 := hc.hasIterFP (B := fun p q => if p < q then i1TabWB2 p q else 0)
    (fun q _ p hp => ite_eq_right hp.not_gt) (fun q hq V hV => ?_) h2 f1 f0 f2
  · convert h3 using 1
    ring
  · have hlt : q * V / (1 + q + V) < q := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hq hq]
    have h4 := i1TabWB2_eq_lt (s := q * V / (1 + V)) (w := q / (1 + V)) (by positivity)
      (by positivity)
    have e1 : q * V / (1 + V) / (1 + q / (1 + V)) = q * V / (1 + q + V) := by
      field_simp
      ring
    have e2 : q * V / (1 + V) + q / (1 + V) = q := by field_simp; ring
    have e3 : 1 + q * V / (1 + V) + q / (1 + V) = 1 + q := by rw [add_assoc, e2]
    rw [e1, e2, e3] at h4
    simp only [hlt, ite_true, h4]
    field_simp
    ring

/-- The same with the four regularized values at `s = ∞` in the place of the row pair. -/
theorem i1BH10Lt_of_inf (h0 : I1BLtInfZero i1BLtA) (h1 : I1BLtInfZero i1BLtE0)
    (h2 : I1BLtInfZero i1BLtE1) (h3 : I1BLtInfZero i1BLtE00) (hH : I1BLtLimH)
    (hP : I1BLtLimPhi) (hC : I1BLtLimC) : I1BH10Lt :=
  i1BH10Lt_of_limits (i1BLtA_mem_of_inf h0 h1 h2 h3) hH hP hC

end QED.ThreeLoopE

end
