/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3LogCombinations

/-!
# Affine logarithm forms of the electron endpoint functions

The endpoint logarithms and their normalized ratios are linear
combinations in the seven-letter alphabet.
-/

public section

open Real Set QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- The log of the unscaled second endpoint. -/
@[expose] noncomputable def i3eElectronEndExpr (x e : ℝ) :
    I3eElectronFactor → I3eElectronLogExpr
  | .a => ⟨0, [(1, .mass)]⟩
  | .b => ⟨log (x * (1 - x) + e), [(1, .plusQ)]⟩
  | .c => ⟨0, [(1, .left), (1, .right)]⟩
  | .d => ⟨log (x * (1 - x) + e), [(1, .plusQ), (1, .plusE)]⟩

/-- The log of the second endpoint divided by the intercept. -/
@[expose] noncomputable def i3eElectronRatioExpr (x e : ℝ) :
    I3eElectronFactor → I3eElectronLogExpr
  | .a => ⟨log e - log (x * (1 - x) + e), [(1, .mass), (-1, .plusQ)]⟩
  | .b => ⟨log e - log (x * (1 - x) + e), []⟩
  | .c => ⟨log e - log (x * (1 - x) + e), [(1, .left), (1, .right), (-1, .plusQ)]⟩
  | .d => ⟨log e - log (x * (1 - x) + e + e ^ 2), [(1, .plusE)]⟩

/-- The affine form of the boundary logarithm. -/
@[expose] noncomputable def i3eElectronBoundaryLogExpr : I3eElectronLogExpr :=
  ⟨0, [(1, .mass), (1, .plusE), (-1, .left), (-1, .right)]⟩

/-- The affine form of the boundary logarithm coefficient. -/
@[expose] noncomputable def i3eElectronBoundaryFactorExpr (x e : ℝ) : I3eElectronLogExpr :=
  ⟨log (x * (1 - x) + e), [(2, .mass), (-2, .left), (-2, .right), (1, .plusQ), (-1, .plusE)]⟩

private theorem i3e_delta_log_factor {c e f : ℝ} (hc : 0 < c) (he : 0 < e) (hf : 0 < f) :
    log (i3VDel c e f) = log (c + e) + log (f + c * e / (c + e)) := by
  rw [i3e_delta_factor (add_pos hc he).ne', log_mul (add_pos hc he).ne' (by positivity)]

private theorem i3e_electron_quadratic_log {x f : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hf : 0 < f) :
    log (x * (1 - x) + f + f ^ 2) = log (f + x) + log (f + (1 - x)) := by
  rw [← log_mul (add_pos hf hx.1).ne' (add_pos hf (sub_pos.mpr hx.2)).ne']
  congr 1
  ring

/-- Value of each affine second-endpoint log expression. -/
theorem i3eElectronEndExpr_value {x e f : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (he : 0 < e) (hf : 0 < f) (k : I3eElectronFactor) :
    (i3eElectronEndExpr x e k).value x e f = log (i3eElectronEnd (x * (1 - x)) e f k) := by
  let c := x * (1 - x)
  have hc : 0 < c := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hδ : 0 < i3VDel c e f := by unfold i3VDel; positivity
  have hd := i3e_delta_log_factor hc he hf
  have hC := i3e_electron_quadratic_log hx hf
  cases k <;> simp only [i3eElectronEndExpr, I3eElectronLogExpr.value, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, i3eElectronOffset, one_mul, add_zero, zero_add,
    i3eElectronEnd]
  · rw [add_comm]
  · exact hd.symm
  · exact hC.symm
  · rw [log_mul (by positivity : 1 + e + f ≠ 0) hδ.ne', hd]
    dsimp only [c]
    ring_nf

/-- Value of each log ratio as an affine logarithm expression. -/
theorem i3eElectronRatioExpr_value {x e f : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (he : 0 < e) (hf : 0 < f) (k : I3eElectronFactor) :
    (i3eElectronRatioExpr x e k).value x e f = i3eElectronLogRatio (x * (1 - x)) e f k := by
  let c := x * (1 - x)
  have hc : 0 < c := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hδ : 0 < i3VDel c e f := by unfold i3VDel; positivity
  have hI := i3eElectronIntercept_pos hc he hf k
  have hJ := i3eElectronEnd_pos hc he hf k
  have heq : i3eElectronEnd c e f k / i3eElectronIntercept c e f k =
      1 + i3eElectronSlope c e f k := by
    rw [← i3eElectronEnd_eq hc he hf k, mul_div_cancel_left₀ _ hI.ne']
  unfold i3eElectronLogRatio
  rw [← heq, log_div hJ.ne' hI.ne', ← i3eElectronEndExpr_value hx he hf k]
  have hd := i3e_delta_log_factor hc he hf
  have ha : 0 < c + e + e ^ 2 := by positivity
  cases k <;> simp only [i3eElectronRatioExpr, i3eElectronEndExpr, I3eElectronLogExpr.value,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, i3eElectronOffset, one_mul,
    i3eElectronIntercept, i3eInterceptFactor, add_zero, zero_add,
    log_mul (add_pos hc he).ne' (div_pos hδ he).ne',
    log_mul ha.ne' (div_pos hδ he).ne', log_div hδ.ne' he.ne', hd] <;> ring

/-- The boundary logarithm in the affine alphabet. -/
theorem i3eElectronBoundaryLogExpr_value {x e f : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hf : 0 < f) :
    i3eElectronBoundaryLogExpr.value x e f = i3eElectronBoundaryLog (x * (1 - x)) e f := by
  simp only [i3eElectronBoundaryLogExpr, I3eElectronLogExpr.value, i3eElectronOffset,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, i3eElectronBoundaryLog,
    i3e_electron_quadratic_log hx hf]
  ring_nf

/-- The boundary factor in the affine alphabet. -/
theorem i3eElectronBoundaryFactorExpr_value {x e f : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (he : 0 < e) (hf : 0 < f) :
    (i3eElectronBoundaryFactorExpr x e).value x e f =
      i3eElectronBoundaryFactor (x * (1 - x)) e f := by
  have hc : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  simp only [i3eElectronBoundaryFactorExpr, I3eElectronLogExpr.value, i3eElectronOffset,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, i3eElectronBoundaryFactor,
    i3e_electron_quadratic_log hx hf, i3e_delta_log_factor hc he hf]
  ring_nf

end QED.ThreeLoopE
