/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.NumA.Row.EndInfDer
public import QED.FourLoop.LoopA.NumA.Row.EndZeroDer
public import QED.FourLoop.LoopA.NumA.Row.Ends
public import QED.FourLoop.LoopA.NumA.Row.Names
public import QED.FourLoop.LoopA.RowBounds
public import QED.FourLoop.LoopA.RowLimits
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# The value of the integral over the photon mass

The row between `0` and infinity gives the limit of the integral over the photon mass with 50
decimals, from the differential equations of the 57 functions and the equation of the target.

* `row_zero`, `row_infinity`: the limits of the row at both ends;
* `row_bounded`: the 58 functions have the bounds of the row;
* `abs_massInt_limit_sub_le`: **the limit of the integral, with 50 decimals**.
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg Set Filter Topology Matrix

noncomputable section

/-! ### The tests -/

theorem sys_ok : withCols 1 cs (fun S => sysTest S) = true := by
  decide +kernel

theorem sys_len : withCols 1 cs (fun S => Nat.ble 58 S.length) = true := by
  decide +kernel

theorem bounds_ok : solBoundTest stored = true := by
  decide +kernel

theorem zero_sizes : zeroSolTest zeroSize = true := by
  decide +kernel

theorem zero_rows : zeroRowTest zeroRows zeroRowSize = true := by
  decide +kernel

theorem zero_ne : (zeroRows.all fun X => nonzeroL X.1) = true := by
  decide +kernel

theorem inf_sizes : infSolTest infSize = true := by
  decide +kernel

theorem inf_rows : infRowTest infRows infRowSize = true := by
  decide +kernel

theorem inf_ne : (infRows.all fun X => nonzeroL X.1) = true := by
  decide +kernel

/-! ### The limits -/

/-- The coefficient of the constant function at `0`. -/
def valZero : ℚ :=
  5505674019518574829033567993747675470950804751925410852515725300015415657606696011 / 2 ^ 256

/-- The coefficient of the constant function at infinity. -/
def valInf : ℚ :=
  79005362622300906700532208566179786158054693002786723491620134147479000495658399 / 2 ^ 250

/-- **The value of the row** for the integral over the photon mass. -/
def value : ℚ := (valZero - valInf) / (16 * 405)

theorem zero_val : endFun ((leg0.zip zeroEnds).map fun B => B.1.finEnd B.2.den B.2.w B.2.coef)
    (fun l => cvFin 0 1 1 l 7) zeroRows zeroSize 0 (1 ^ 7) 56 = valZero := by
  decide +kernel

theorem inf_val : endFun (((legFar.map Prod.fst).zip infEnds).map
    fun B => B.1.1.farEnd B.2.den B.2.w B.2.coef) (fun l => cvFar 1 32 l 27) infRows infSize
      (0 + 27) (1 ^ 27) 56 = valInf := by
  decide +kernel

theorem inf_val_mass : endFun (((legFar.map Prod.fst).zip infEnds).map
    fun B => B.1.1.farEnd B.2.den B.2.w B.2.coef) (fun l => cvFar 1 32 l 27) infRows infSize
      (0 + 27) (1 ^ 27) 57 = 405 / 32 := by
  decide +kernel

theorem sysTest_sys : sysTest stored.sys = true := by
  have h := sys_ok
  rwa [withCols_eq] at h

theorem length_sys : 58 ≤ stored.sys.length := by
  have h := sys_len
  rw [withCols_eq] at h
  exact Nat.le_of_ble_eq_true h

section

variable (hF : FnEqns) (hH : TargetEqn)

include hF hH

/-- Each second further row at `0` is a derivative. -/
theorem zero_deriv : ∀ k < 16, (zeroRows.getD (2 * k + 1) ([], [])).fn sol =ᶠ[𝓝[>] 0]
    deriv ((zeroRows.getD (2 * k) ([], [])).fn sol) := by
  have key {X X' : Further} {c : List ℤ} {Y : List (ℕ × List ℤ)}
      (h : withCols 1 cs (fun S => derivTest S N X X' c Y) = true)
      (h1 : nonzeroL X.1 = true) (h2 : nonzeroL X'.1 = true) :
      X'.fn sol =ᶠ[𝓝[>] 0] deriv (X.fn sol) := by
    rw [withCols_eq] at h
    exact sol_deriv hF hH sysTest_sys incr_sys length_sys (openEnd_right 0) pos_zero h h1 h2
  intro k hk
  have h0 (e : ℕ) (he : e < zeroRows.length) : nonzeroL (zeroRows.getD e ([], [])).1 = true :=
    List.all_eq_true.1 zero_ne _ (getD_mem _ _ he)
  have h1 := h0 (2 * k) (by change 2 * k < 32; omega)
  have h2 := h0 (2 * k + 1) (by change 2 * k + 1 < 32; omega)
  interval_cases k
  · exact key zero_der1 h1 h2
  · exact key zero_der3 h1 h2
  · exact key zero_der5 h1 h2
  · exact key zero_der7 h1 h2
  · exact key zero_der9 h1 h2
  · exact key zero_der11 h1 h2
  · exact key zero_der13 h1 h2
  · exact key zero_der15 h1 h2
  · exact key zero_der17 h1 h2
  · exact key zero_der19 h1 h2
  · exact key zero_der21 h1 h2
  · exact key zero_der23 h1 h2
  · exact key zero_der25 h1 h2
  · exact key zero_der27 h1 h2
  · exact key zero_der29 h1 h2
  · exact key zero_der31 h1 h2

/-- The derivatives among the further rows at infinity. -/
theorem inf_deriv : ∀ e < 12, e ∈ [1, 2, 3, 4, 5, 6, 7, 9, 11] →
    (infRows.getD e ([], [])).fn sol =ᶠ[atTop] deriv ((infRows.getD (e - 1) ([], [])).fn sol) := by
  have key {X X' : Further} {c : List ℤ} {Y : List (ℕ × List ℤ)}
      (h : withCols 1 cs (fun S => derivTest S N X X' c Y) = true)
      (h1 : nonzeroL X.1 = true) (h2 : nonzeroL X'.1 = true) :
      X'.fn sol =ᶠ[atTop] deriv (X.fn sol) := by
    rw [withCols_eq] at h
    exact sol_deriv hF hH sysTest_sys incr_sys length_sys openEnd_top (eventually_gt_atTop 0)
      h h1 h2
  intro e he hm
  have h0 (e : ℕ) (he : e < infRows.length) : nonzeroL (infRows.getD e ([], [])).1 = true :=
    List.all_eq_true.1 inf_ne _ (getD_mem _ _ he)
  have h1 := h0 (e - 1) (by change e - 1 < 12; omega)
  have h2 := h0 e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [infRows, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero] at h1 h2 ⊢
  · exact key inf_der1 h1 h2
  · exact key inf_der2 h1 h2
  · exact key inf_der3 h1 h2
  · exact key inf_der4 h1 h2
  · exact key inf_der5 h1 h2
  · exact key inf_der6 h1 h2
  · exact key inf_der7 h1 h2
  · exact key inf_der9 h1 h2
  · exact key inf_der11 h1 h2

/-- **The limit of the row at `0`.** -/
theorem row_zero : Tendsto (fun T => W.lam 0 T ⬝ᵥ fun s => sol T s.1) (𝓝[>] W.p 0)
    (𝓝 (valZero * (1 / 16))) :=
  tendsto_sol_zero (D := stored) (Es := zeroEnds) (by decide) rfl rfl zero_ok zero_sizes rfl
    zero_rows rfl zero_ne (zero_deriv hF hH) zero_val

/-- **The limit of the row at infinity.** -/
theorem row_infinity {c : ℝ} (hc : Tendsto massInt atTop (𝓝 c)) :
    Tendsto (fun T => W.lam W.K T ⬝ᵥ fun s => sol T s.1) atTop
      (𝓝 (valInf * (1 / 16) + (405 / 32 : ℚ) * (32 * c))) :=
  tendsto_sol_inf (D := stored) (Es := infEnds) hH rfl inf_ok inf_sizes rfl rfl inf_rows
    rfl inf_ne (inf_deriv hF hH) inf_val inf_val_mass hc

omit hF hH in
/-- **The 58 functions have the bounds of the row.** -/
theorem row_bounded : W.Bounded fun T s => sol T s.1 := bounded_sol pts_ok bounds_ok

omit hF hH in
/-- **The sum of the errors.** -/
theorem row_total : totalLegs W ≤ 405 / (2 * 10 ^ 50) := by
  have h1 : (radius : ℝ) = 405 / (2 * 10 ^ 50) := by
    have h2 : radius = 405 / (2 * 10 ^ 50) := by decide +kernel
    rw [h2]
    push_cast
    rfl
  exact total_le.trans_eq h1

/-- **The limit of the integral over the photon mass, with 50 decimals.** -/
theorem abs_massInt_limit_sub_le {c : ℝ} (hc : Tendsto massInt atTop (𝓝 c)) :
    |c - value| ≤ 1 / (2 * 10 ^ 50) := by
  have h := (abs_sub_le_of_ends checked (solution_sol hF hH sysTest_sys) row_bounded
    (row_zero hF hH) (row_infinity hF hH hc)).trans row_total
  have h1 : (valZero * (1 / 16) - (valInf * (1 / 16) + (405 / 32 : ℚ) * (32 * c)) : ℝ) =
      405 * (value - c) := by
    rw [value]
    push_cast
    ring
  rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 405), abs_sub_comm] at h
  linarith

end

end

end QED.FourLoop.LoopA.NumA.Row
