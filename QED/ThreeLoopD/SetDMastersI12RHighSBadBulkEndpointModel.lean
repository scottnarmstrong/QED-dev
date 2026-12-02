/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadHplSeriesRight
public import QED.ThreeLoopD.SetDMastersI12RHighSBadHplRegTerms
import QED.Polylog.ExtraIntegrals

/-!
# Set (d), master I₁₂: endpoint models of the bulk primitive

A term with a pole of order p uses the HPL expansion through power p.
After division by that power, the remainder still vanishes at the
endpoint. Terms with regular rational factors use their constant-order
endpoint polynomials.
-/

public section

open Set Real Filter Asymptotics QED.Polylog QED.Polylog.HPL
open scoped Topology

namespace QED.ThreeLoopD

/-- Shift the exponents of a finite power-log series by an integer. -/
@[expose] noncomputable def i12HSBadPowerLogEval_zShift (s : ℤ)
    (ms : List I12HSBadPowerLogTerm) (t : ℝ) : ℝ :=
  (ms.map fun m => m.coeff * (t ^ (s + (m.power : ℤ)) * log t ^ m.logPower)).sum

theorem i12HSBadPowerLogEval_zShift_eq (s : ℤ) (ms : List I12HSBadPowerLogTerm) {t : ℝ}
    (ht : 0 < t) :
    i12HSBadPowerLogEval_zShift s ms t = t ^ s * i12HSBadPowerLogEval ms t := by
  induction ms with
  | nil => simp [i12HSBadPowerLogEval_zShift, i12HSBadPowerLogEval]
  | cons m ms ih =>
    simp only [i12HSBadPowerLogEval_zShift, i12HSBadPowerLogEval,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, zpow_add₀ ht.ne', zpow_natCast]
    simp only [I12HSBadPowerLogTerm.eval]
    ring

private theorem i12HSBad_powerLog_pole_error (s : ℤ) (hs : s ≤ 0)
    (c : ℝ) (ms : List I12HSBadPowerLogTerm) (f : ℝ → ℝ)
    (hf : (fun t => f t - i12HSBadPowerLogEval ms t)
      =O[𝓝[>] 0] (fun t => t ^ ((s.natAbs : ℝ) + 1 / 2))) :
    Tendsto (fun t => c * (t ^ s * f t) - c * i12HSBadPowerLogEval_zShift s ms t)
      (𝓝[>] 0) (𝓝 0) := by
  have hS : (fun t : ℝ => t ^ s) =O[𝓝[>] 0] (fun t : ℝ => t ^ (s : ℝ)) := by
    simp only [Real.rpow_intCast]
    exact isBigO_refl _ _
  have H := (i12HSBad_isBigO_mul_rpow hS hf).const_mul_left c
  have he : (s : ℝ) + ((s.natAbs : ℝ) + 1 / 2) = 1 / 2 := by
    rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hs, Int.cast_neg]
    ring
  rw [he] at H
  refine (i12HSBad_tendsto_zero_of_isBigO_rpow (by norm_num) H).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  rw [i12HSBadPowerLogEval_zShift_eq _ _ ht]
  ring

/-- Left endpoint model of a rational HPL term in partial fractions. -/
@[expose] noncomputable def I12HSBadHplTerm.bulkLeftPoly (m : I12HSBadHplTerm) (t : ℝ) : ℝ :=
  if 0 ≤ m.xPower then m.leftPoly t else
    m.constant * i12HSBadPowerLogEval_zShift m.xPower
      (i12HSBadHplLeftSeries m.xPower.natAbs m.word) t

/-- Right endpoint model of a rational HPL term, in the distance from one. -/
@[expose] noncomputable def I12HSBadHplTerm.bulkRightPoly (m : I12HSBadHplTerm) (t : ℝ) : ℝ :=
  if 0 ≤ m.oneSubPower then m.rightPoly (1 - t) else
    m.constant * i12HSBadPowerLogEval_zShift m.oneSubPower
      (i12HSBadHplRightSeries m.oneSubPower.natAbs m.word) t

private theorem I12HSBadHplTerm.tendsto_bulkLeftPoly (m : I12HSBadHplTerm)
    (hp : 0 ≤ m.xPower ∨ m.oneSubPower = 0 ∧ m.oneAddPower = 0) :
    Tendsto (fun t => m.eval t - m.bulkLeftPoly t) (𝓝[>] 0) (𝓝 0) := by
  by_cases hs : 0 ≤ m.xPower
  · simpa only [bulkLeftPoly, hs, ite_true] using m.tendsto_leftPoly hs
  obtain ⟨hl, hr⟩ := hp.resolve_left hs
  have H := i12HSBad_powerLog_pole_error m.xPower (le_of_not_ge hs) m.constant
    (i12HSBadHplLeftSeries m.xPower.natAbs m.word) (hpl m.word)
    (i12HSBad_hpl_left_series_error _ _ (by norm_num) (by norm_num))
  refine H.congr fun t => ?_
  simp only [bulkLeftPoly, hs, ite_false, eval, hl, hr, zpow_zero, mul_one]
  ring

private theorem I12HSBadHplTerm.tendsto_bulkRightPoly (m : I12HSBadHplTerm)
    (hp : 0 ≤ m.oneSubPower ∨ m.xPower = 0 ∧ m.oneAddPower = 0) :
    Tendsto (fun t => m.eval (1 - t) - m.bulkRightPoly t) (𝓝[>] 0) (𝓝 0) := by
  by_cases hs : 0 ≤ m.oneSubPower
  · simpa only [bulkRightPoly, hs, ite_true, Function.comp_def] using
      (m.tendsto_rightPoly hs).comp tendsto_one_sub_nhdsGT_zero
  obtain ⟨hl, hr⟩ := hp.resolve_left hs
  have H := i12HSBad_powerLog_pole_error m.oneSubPower (le_of_not_ge hs) m.constant
    (i12HSBadHplRightSeries m.oneSubPower.natAbs m.word) (fun t => hpl m.word (1 - t))
    (i12HSBad_hpl_right_series_error _ _ (by norm_num) (by norm_num))
  refine H.congr fun t => ?_
  simp only [bulkRightPoly, hs, ite_false, eval, hl, hr, zpow_zero, mul_one,
    one_mul, sub_sub_cancel]
  ring

/-- Sum of the left endpoint models of the partial fractions. -/
@[expose] noncomputable def i12HSBadBulkLeftModel (ms : List I12HSBadHplTerm) (t : ℝ) : ℝ :=
  (ms.map (·.bulkLeftPoly t)).sum

/-- Sum of the right endpoint models of the partial fractions. -/
@[expose] noncomputable def i12HSBadBulkRightModel (ms : List I12HSBadHplTerm) (t : ℝ) : ℝ :=
  (ms.map (·.bulkRightPoly t)).sum

theorem i12HSBadBulkLeftModel_append (ms ns : List I12HSBadHplTerm) (t : ℝ) :
    i12HSBadBulkLeftModel (ms ++ ns) t =
      i12HSBadBulkLeftModel ms t + i12HSBadBulkLeftModel ns t := by
  simp [i12HSBadBulkLeftModel]

theorem i12HSBadBulkRightModel_append (ms ns : List I12HSBadHplTerm) (t : ℝ) :
    i12HSBadBulkRightModel (ms ++ ns) t =
      i12HSBadBulkRightModel ms t + i12HSBadBulkRightModel ns t := by
  simp [i12HSBadBulkRightModel]

private theorem i12HSBad_sum_endpoint_error (ms : List I12HSBadHplTerm) (x : ℝ → ℝ)
    (P : I12HSBadHplTerm → ℝ → ℝ)
    (h : ∀ m ∈ ms, Tendsto (fun t => m.eval (x t) - P m t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => i12HSBadHplEval ms (x t) - (ms.map (P · t)).sum) (𝓝[>] 0) (𝓝 0) := by
  induction ms with
  | nil =>
    change Tendsto (fun _ : ℝ => (0 : ℝ) - 0) (𝓝[>] 0) (𝓝 0)
    simp
  | cons m ms ih =>
    have H := (h m List.mem_cons_self).add (ih fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [add_zero] at H
    exact H.congr fun t => by
      simp only [i12HSBadHplEval, List.map_cons, List.sum_cons]
      ring

/-- The left model determines the finite limit after exact cancellation. -/
theorem tendsto_i12HSBadHplEval_of_bulkLeftModel (ms : List I12HSBadHplTerm) (c : ℝ)
    (hp : ∀ m ∈ ms, 0 ≤ m.xPower ∨ m.oneSubPower = 0 ∧ m.oneAddPower = 0)
    (he : ∀ t ∈ Ioo (0 : ℝ) 1, i12HSBadBulkLeftModel ms t = c) :
    Tendsto (i12HSBadHplEval ms) (𝓝[>] 0) (𝓝 c) := by
  have H := (i12HSBad_sum_endpoint_error ms id I12HSBadHplTerm.bulkLeftPoly
    (fun m hm => m.tendsto_bulkLeftPoly (hp m hm))).add_const c
  rw [zero_add] at H
  refine H.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  change _ - i12HSBadBulkLeftModel ms t + c = _
  rw [he t ht, sub_add_cancel]
  rfl

/-- The right model determines the finite limit after exact cancellation. -/
theorem tendsto_i12HSBadHplEval_of_bulkRightModel (ms : List I12HSBadHplTerm) (c : ℝ)
    (hp : ∀ m ∈ ms, 0 ≤ m.oneSubPower ∨ m.xPower = 0 ∧ m.oneAddPower = 0)
    (he : ∀ t ∈ Ioo (0 : ℝ) 1, i12HSBadBulkRightModel ms t = c) :
    Tendsto (i12HSBadHplEval ms) (𝓝[<] 1) (𝓝 c) := by
  have H := (i12HSBad_sum_endpoint_error ms (fun t => 1 - t) I12HSBadHplTerm.bulkRightPoly
    (fun m hm => m.tendsto_bulkRightPoly (hp m hm))).add_const c
  rw [zero_add] at H
  have K : Tendsto (fun t => i12HSBadHplEval ms (1 - t)) (𝓝[>] 0) (𝓝 c) := by
    refine H.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    change _ - i12HSBadBulkRightModel ms t + c = _
    rw [he t ht, sub_add_cancel]
  exact (K.comp tendsto_one_sub_nhdsLT_one).congr fun t => by
    simp only [Function.comp_apply, sub_sub_cancel]

end QED.ThreeLoopD
