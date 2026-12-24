/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BVanishGt
public import QED.ThreeLoopE.SetEI1BH10Lt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import QED.ThreeLoopE.SetEI1TabWA
import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteAnalytic

/-!
# The half `q < p` of `H10`

`i1BH10Gt_of_limits` is `I1BH10Gt`, **under two hypotheses that are not proved in this file**: the
limits `I1BGtLimH` at the origin and `I1BGtLimPhi` at `w = ∞`.
-/

@[expose] public section

open MeasureTheory Real Set QED.Polylog Filter Topology Polynomial

namespace QED.ThreeLoopE

/-- The coefficients at the origin tend to `0` for `v → 0`. -/
theorem i1CorrHGt_zero (k : ℕ) : Tendsto (i1CorrHGt k) (𝓝[>] 0) (𝓝 0) := by
  have d (F : ℝ → ℝ) (hF : DifferentiableAt ℝ F 0) := i4_outer_log_expansion_of_differentiable hF
  have p1 := d (fun _ => 1 / 2) (by fun_prop)
  have p2 := d (fun x => x / (2 * x + 2)) (.div (by fun_prop) (by fun_prop) (by norm_num))
  have p3 := d (fun x => x ^ 2 / (2 * x + 2)) (.div (by fun_prop) (by fun_prop) (by norm_num))
  have key {T1 T2 T3 : List I1TabTerm} (h : ∀ T ∈ [T1, T2, T3], ∀ c ∈ T.map i1BFlip,
      c.2.2.2.1.length < 6) := i4_outer_log_expansion_add (i4_outer_log_expansion_add
    (i4_outer_log_expansion_mul p1 (i1CorrSum_expansion (K := 6) T1 (h _ (by simp))))
    (i4_outer_log_expansion_mul p2 (i1CorrSum_expansion (K := 6) T2 (h _ (by simp)))))
    (i4_outer_log_expansion_mul p3 (i1CorrSum_expansion (K := 6) T3 (h _ (by simp))))
  have nil {T : List I1TabTerm} (h : (T.map i1BFlip).all (fun c => i1BPow c.2.2.2.1 = none) = true)
      (j : ℕ) : i1BTail j (T.map i1BFlip) = [] := by
    rw [i1BTail, List.filterMap_eq_nil_iff]
    intro c hc
    have := List.all_eq_true.1 h c hc
    simp only [decide_eq_true_eq] at this
    simp [this]
  match k with
  | 0 =>
    have h := expansion_lim (key (T1 := i1CorrHGtT0_1) (T2 := i1CorrHGtT0_2) (T3 := i1CorrHGtT0_3)
      (by decide +kernel))
    have t := nil (T := i1CorrHGtT0_1) (by decide +kernel)
    refine h.congr fun v => ?_
    simp only [i1CorrHGt, cutPoly, Finset.sum_range_succ, Finset.sum_range_zero, t]
    simp [i1TabSum]
  | 1 =>
    have h := expansion_lim (key (T1 := i1CorrHGtT1_1) (T2 := i1CorrHGtT1_2) (T3 := i1CorrHGtT1_3)
      (by decide +kernel))
    have t := nil (T := i1CorrHGtT1_1) (by decide +kernel)
    refine h.congr fun v => ?_
    simp only [i1CorrHGt, cutPoly, Finset.sum_range_succ, Finset.sum_range_zero, t]
    simp [i1TabSum]
  | k + 2 => exact tendsto_const_nhds.congr fun v => by simp [i1CorrHGt]

/-- The data of the density for the change of the cut. -/
theorem i1BGt_cutGt (hF : I1BFpable) (hH : I1BGtLimH) (hP : I1BGtLimPhi) :
    CutGt i1BGt 2 i1CorrHGt i1CorrPhiGt where
  w_zero := i1BGt_w_zero
  w_top := i1BGt_w_top
  vanish := i1BGt_vanish' hF
  lim_H := hH
  lim_φ := hP

/-- The shift from the change of the outer variable. -/
theorem i1BGt_shift : ∫ x in (0)..log 2, ∑ k ∈ Finset.range 2,
    x ^ k * (FP (i1CorrHGt k) + ∫ u in (-x)..0, (0 : ℝ[X]).eval u) = i1CorrShiftGt := by
  have e (x : ℝ) : ∑ k ∈ Finset.range 2, x ^ k * (FP (i1CorrHGt k) +
      ∫ u in (-x)..0, (0 : ℝ[X]).eval u) = FP (i1CorrHGt 0) * x ^ 0 + FP (i1CorrHGt 1) * x ^ 1 := by
    simp [Finset.sum_range_succ, mul_comm]
  simp only [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  rw [i1CorrShiftGt]
  norm_num
  ring

/-- **The half `q < p` of `H10`**, from the two limits at the corners. -/
theorem i1BH10Gt_of_limits (hH : I1BGtLimH) (hP : I1BGtLimPhi) : I1BH10Gt := by
  intro hF a ha
  have hc := i1BGt_cutGt hF hH hP
  have h1 : HasIterFP (fun s g => i1BGt s (g⁻¹ * (2 + g⁻¹)) * ((2 + 2 * g⁻¹) / (2 + g⁻¹))) a := by
    obtain ⟨G, h1, h2⟩ := ha
    refine ⟨G, ?_, h2⟩
    filter_upwards [h1, ae_dlog_pos] with g hg hg0
    refine hg.congr fun s hs => ?_
    have e1 : g⁻¹ * (2 + g⁻¹) = (2 * g + 1) / g ^ 2 := by field_simp
    have hw : 0 < (2 * g + 1) / g ^ 2 := by positivity
    have e3 : s + (1 + s) * ((2 * g + 1) / g ^ 2) = i1fGtP s g := by
      rw [i1fGtP]; field_simp; ring
    have hp : 0 < i1fGtP s g := by rw [← e3]; positivity
    rw [e1, ← i1BGt_eq hs hw, e3, i1fKGt]
    field_simp
    ring
  have h2 := HasIterFP.of_outer_quad hc.w_zero hc.vanish hH (t := fun _ => 0)
    (fun k _ => by simpa using i1CorrHGt_zero k) (fun w hw => hc.fpable hw) h1
  rw [i1BGt_shift] at h2
  have mP (k : ℕ) (hk : k < 2) : WexpE fun T => i1CorrPhiGt k (exp T) :=
    hc.w_top.coef_mem (K := 2) (A := fun k X => i1CorrPhiGt k (exp X)) (fun X => by
      refine ((hP _ (exp_pos X)).comp tendsto_exp_atTop).congr fun Y => ?_
      simp only [Function.comp_apply, cutPoly_eval, log_exp]
      congr 1
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _) hk
  have f1 : HasFP (fun s => cutInt 2 (fun k => i1CorrPhiGt k s) (-log (1 + s))) i1CorrC3 :=
    hasFP_cutInt (K := 2) (a := i1CorrPhiGt) (l := fun s => -log (1 + s)) fun k hk =>
      i1BLt_face_mem (mP k hk)
  have h3 := hc.hasIterFP (B := fun p q => if q < p then i1TabWB2 p q else 0)
    (fun s _ p _ hp => ite_eq_right hp.not_gt) (fun s hs w hw => ?_) h2 f1
  · convert h3 using 1
    rw [i1CorrC6Gt]
    ring
  · have hlt : s < s + (1 + s) * w := by linarith [mul_pos (by linarith : 0 < 1 + s) hw]
    simp only [hlt, ite_true, i1BGt_eq hs hw]

end QED.ThreeLoopE

end
