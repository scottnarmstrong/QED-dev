/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkGamma
public import QED.ThreeLoopD.SetDMastersI12RHighSBadKHpl
import QED.ThreeLoopD.SetDMastersI12RHighPt

/-!
# Set (d), master I₁₂: numerator of the central bulk moment

Clearing the factor (1-2ε) leaves a low-degree polynomial
in the regulator with three analytic components. The zeroth coefficient
vanishes, and the first coefficient cancels the noncentral moment.
-/

public section

open Set Real Complex QED.Polylog.HPL

namespace QED.ThreeLoopD

/-- Scalar polynomials in the bulk numerator. -/
@[expose] noncomputable def i12HSBadBulkP (x : ℝ) (i : ℕ) : ℝ :=
  let q := i12HSBadKUnit x
  let k := x ^ 2
  match i with
  | 0 => q * (1 + 3 * k) / 2
  | 1 => -2 * q * (1 + k)
  | 2 => x * (3 * k - 1) / 2
  | 3 => k * (7 * k - 3)
  | 4 => 3 * k * q
  | 5 => -6 * k * q
  | _ => 0

/-- The regulator slope of the inverse power of the unit factor. -/
@[expose] noncomputable def i12HSBadBulkUnitSlope (x : ℝ) : ℝ :=
  -3 * Real.log (i12HSBadKUnit x)

/-- Bulk numerator with its two HPL components and the elementary exponential. -/
@[expose] noncomputable def i12HSBadBulkN (x : ℝ) (e : ℂ) : ℂ :=
  let F := i12HSBadKFPoly 5 e x
  let S := i12HSBadKSPoly 5 e x
  let E := exp ((i12HSBadBulkUnitSlope x : ℂ) * e)
  let d := F - E
  let p := fun i => (i12HSBadBulkP x i : ℂ)
  p 0 * d + e * (p 1 * d + p 2 * S + p 3 * F + p 4 * E + e * (p 5 * E))

theorem i12HSBadKBracket_eq_bulkN {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {e : ℂ}
    (he : 1 - 2 * e ≠ 0) :
    i12HSBadKBracket e x (i12HSBadKFPoly 5 e x) (i12HSBadKSPoly 5 e x) =
      (1 - 2 * e)⁻¹ * i12HSBadBulkN x e := by
  have hq := i12HSBadKUnit_pos hx
  have hq' := ofReal_ne_zero.mpr hq.ne'
  have hb : (2 : ℂ) * (2 * e - 1) ≠ 0 := by
    rw [show (2 : ℂ) * (2 * e - 1) = -2 * (1 - 2 * e) by ring]
    exact mul_ne_zero (by norm_num) he
  unfold i12HSBadKBracket i12HSBadBulkN i12HSBadBulkUnitSlope i12HSBadBulkP
  dsimp only
  rw [← i12_cpow_neg_three_mul hq]
  push_cast
  generalize i12HSBadKFPoly 5 e x = F
  generalize i12HSBadKSPoly 5 e x = S
  generalize (i12HSBadKUnit x : ℂ) ^ (-3 * e) = E
  have hd : (2 : ℂ) * (2 * e - 1) = -2 * (1 - 2 * e) := by ring
  rw [hd]
  field_simp [hq', he]
  rw [i12HSBadKUnit]
  push_cast
  ring

private theorem analyticAt_i12HSBadBulkF (x : ℝ) :
    AnalyticAt ℂ (fun e => i12HSBadKFPoly 5 e x) 0 :=
  Finset.analyticAt_fun_sum _ fun _ _ => by fun_prop

private theorem analyticAt_i12HSBadBulkS (x : ℝ) :
    AnalyticAt ℂ (fun e => i12HSBadKSPoly 5 e x) 0 :=
  Finset.analyticAt_fun_sum _ fun _ _ => by fun_prop

theorem analyticAt_i12HSBadBulkN (x : ℝ) : AnalyticAt ℂ (i12HSBadBulkN x) 0 := by
  have hF := analyticAt_i12HSBadBulkF x
  have hS := analyticAt_i12HSBadBulkS x
  unfold i12HSBadBulkN
  dsimp only
  fun_prop

/-- Exponential coefficient of the unit factor. -/
@[expose] noncomputable def i12HSBadBulkECoeff (x : ℝ) (j : ℕ) : ℝ :=
  i12HSBadBulkUnitSlope x ^ j / j.factorial

/-- Exact numerator coefficients through order four. -/
@[expose] noncomputable def i12HSBadBulkNCoeff (x : ℝ) (j : ℕ) : ℝ :=
  let d := fun k => i12HSBadKFCoeff k x - i12HSBadBulkECoeff x k
  let p := i12HSBadBulkP x
  match j with
  | 0 => p 0 * d 0
  | n + 1 => p 0 * d (n + 1) + p 1 * d n + p 2 * i12HSBadKSCoeff n x +
      p 3 * i12HSBadKFCoeff n x + p 4 * i12HSBadBulkECoeff x n +
      if n = 0 then 0 else p 5 * i12HSBadBulkECoeff x (n - 1)

private theorem i12HSBadCoeff_bulkF (x : ℝ) {j : ℕ} (hj : j < 5) :
    i12HSBadCoeff (fun e => i12HSBadKFPoly 5 e x) j = (i12HSBadKFCoeff j x : ℂ) := by
  have he : (fun e => i12HSBadKFPoly 5 e x) =
      fun e => ∑ i ∈ Finset.range 5, (i12HSBadKFCoeff i x : ℂ) * e ^ i := by
    funext e
    simp only [i12HSBadKFPoly, mul_comm (e ^ _)]
  rw [he, i12HSBadCoeff_poly _ hj]

private theorem i12HSBadCoeff_bulkS (x : ℝ) {j : ℕ} (hj : j < 5) :
    i12HSBadCoeff (fun e => i12HSBadKSPoly 5 e x) j = (i12HSBadKSCoeff j x : ℂ) := by
  have he : (fun e => i12HSBadKSPoly 5 e x) =
      fun e => ∑ i ∈ Finset.range 5, (i12HSBadKSCoeff i x : ℂ) * e ^ i := by
    funext e
    simp only [i12HSBadKSPoly, mul_comm (e ^ _)]
  rw [he, i12HSBadCoeff_poly _ hj]

theorem i12HSBadCoeff_bulkN (x : ℝ) {j : ℕ} (hj : j < 5) :
    i12HSBadCoeff (i12HSBadBulkN x) j = (i12HSBadBulkNCoeff x j : ℂ) := by
  let F := fun e => i12HSBadKFPoly 5 e x
  let S := fun e => i12HSBadKSPoly 5 e x
  let E := fun e => exp ((i12HSBadBulkUnitSlope x : ℂ) * e)
  let d := fun e => F e - E e
  let p := fun i => (i12HSBadBulkP x i : ℂ)
  have hF := analyticAt_i12HSBadBulkF x
  have hS := analyticAt_i12HSBadBulkS x
  have hE : AnalyticAt ℂ E 0 := by unfold E; fun_prop
  have hd : AnalyticAt ℂ d 0 := hF.sub hE
  have hEd (n : ℕ) : i12HSBadCoeff E n = (i12HSBadBulkECoeff x n : ℂ) := by
    unfold E i12HSBadBulkECoeff
    rw [i12HSBadCoeff_exp]
    push_cast
    rfl
  have hdc (n : ℕ) (hn : n < 5) :
      i12HSBadCoeff d n = (i12HSBadKFCoeff n x - i12HSBadBulkECoeff x n : ℝ) := by
    unfold d
    rw [i12HSBadCoeff_sub (f := F) (g := E) hF hE, hEd, i12HSBadCoeff_bulkF x hn]
    push_cast
    rfl
  let A := fun e => p 0 * d e
  let B := fun e => p 1 * d e + p 2 * S e + p 3 * F e + p 4 * E e
  let C := fun e => p 5 * E e
  have hA : AnalyticAt ℂ A 0 := by unfold A; fun_prop
  have hB : AnalyticAt ℂ B 0 := by unfold B; fun_prop
  have hC : AnalyticAt ℂ C 0 := by unfold C; fun_prop
  have hBC : AnalyticAt ℂ (fun e => B e + e * C e) 0 := by fun_prop
  have hM : AnalyticAt ℂ (fun e => e * (B e + e * C e)) 0 := by fun_prop
  have hEC : AnalyticAt ℂ (fun e => e * C e) 0 := by fun_prop
  have hA' (n : ℕ) (hn : n < 5) :
      i12HSBadCoeff A n = p 0 * (i12HSBadKFCoeff n x - i12HSBadBulkECoeff x n : ℝ) := by
    change i12HSBadCoeff (fun e => p 0 * d e) n = _
    rw [i12HSBadCoeff_const_mul, hdc n hn]
  have hB' (n : ℕ) (hn : n < 5) : i12HSBadCoeff B n =
      p 1 * (i12HSBadKFCoeff n x - i12HSBadBulkECoeff x n : ℝ) + p 2 * i12HSBadKSCoeff n x +
        p 3 * i12HSBadKFCoeff n x + p 4 * i12HSBadBulkECoeff x n := by
    unfold B
    repeat first | rw [i12HSBadCoeff_add (by fun_prop) (by fun_prop)]
    simp only [i12HSBadCoeff_const_mul, hEd, hdc n hn, S, F,
      i12HSBadCoeff_bulkF x hn, i12HSBadCoeff_bulkS x hn]
  change i12HSBadCoeff (fun e => A e + e * (B e + e * C e)) j = _
  rw [i12HSBadCoeff_add hA hM, hA' j hj]
  cases j with
  | zero =>
    simp [i12HSBadCoeff_zero, i12HSBadBulkNCoeff, p]
  | succ n =>
    rw [i12HSBadCoeff_id_mul hBC, i12HSBadCoeff_add hB hEC, hB' n (by omega)]
    have hc : i12HSBadCoeff (fun e => e * C e) n =
        if n = 0 then 0 else p 5 * i12HSBadBulkECoeff x (n - 1) := by
      cases n with
      | zero => simp [i12HSBadCoeff_zero]
      | succ n =>
        rw [i12HSBadCoeff_id_mul hC]
        simp [C, i12HSBadCoeff_const_mul, hEd]
    rw [hc]
    simp only [i12HSBadBulkNCoeff]
    push_cast
    split <;> simp [p] <;> ring

end QED.ThreeLoopD
