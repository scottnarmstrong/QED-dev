/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndTableShell
public import QED.FourLoop.GroupV.OtherFive.EndTableEdge
public import QED.FourLoop.GroupV.OtherFive.EndTableFar
public import QED.FourLoop.GroupV.OtherFive.EndTadpole

/-!
# The functions of the other five sets at both ends

The functions are `fnT i t` for `i < 857`, at the external square `t - 1`.

* `tendsto_shell`: **the limit for `d → 4` on the mass shell**, for the functions with the mark
  `fnConv`; `tendsto_fn`: the limit for `t > 0`;
* `analyticOnNhd_fnT`: the functions are analytic for `t > 0`;
* `fnT_zero_bound`, `theta_fnT_zero_bound`, `theta_fnT_edge_bound`: the bounds at `t = 0`;
* `fnT_far_bound`: the bounds at infinity;
* `fnT_const`, `fnT_tadpole`: the six constant functions, and the value of the last one.

The bounds hold for all derivatives `t d/dt`, and they have no explicit constants.
-/

@[expose] public section

open Filter Topology Set QED.DimReg QED.DimReg.GaussCert QED.FourLoop.Ends
open QED.FourLoop.SetThree.Num (toFour)

namespace QED.FourLoop.GroupV.OtherFive

variable {i : ℕ}

/-! ### The limits -/

/-- Every function has a limit for `t > 0`. -/
theorem hasLim (hi : i < 857) : HasLim i := fun t ht => by
  cases hc : fnConv i
  · exact (edgeFn hi hc).lim t ht
  · exact (shellFn hi hc).lim t ht.le

/-- The limit for `d → 4` at a fixed `z = 1 - t`. -/
theorem tendsto_of_isLim {F : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : IsLim probAll 14 (fnKey i) F t) :
    Tendsto (fun d => probAll.packVal 14 d (1 - t) (fnKey i)) toFour (𝓝 ((F t : ℝ) : ℂ)) :=
  tendsto_fst_of_joint (f := fun d z => probAll.packVal 14 d z (fnKey i)) (sub_le_self 1 ht) h

/-- **The limit on the mass shell**, for the functions with the mark `fnConv`. -/
theorem tendsto_shell (hi : i < 857) (hc : fnConv i = true) : ∃ L : ℝ,
    Tendsto (fun d => probAll.packVal 14 d 1 (fnKey i)) toFour (𝓝 (L : ℂ)) :=
  ⟨_, by simpa using tendsto_of_isLim le_rfl ((shellFn hi hc).lim 0 le_rfl)⟩

/-- **The limit below the mass shell** for all functions. -/
theorem tendsto_fn (hi : i < 857) {t : ℝ} (ht : 0 < t) : ∃ L : ℝ,
    Tendsto (fun d => probAll.packVal 14 d (1 - t) (fnKey i)) toFour (𝓝 (L : ℂ)) :=
  ⟨_, tendsto_of_isLim ht.le (hasLim hi t ht)⟩

/-- **The functions are analytic** for `t > 0`. -/
theorem analyticOnNhd_fnT (hi : i < 857) : AnalyticOnNhd ℝ (fnT i) (Ioi 0) := by
  have h : AnalyticOnNhd ℝ (fnL i) (Ioi 0) := by
    cases hc : fnConv i
    · exact (edgeFn hi hc).analytic
    · exact (shellFn hi hc).analytic
  exact analyticOnNhd_const.mul h

/-! ### The bounds -/

/-- A constant factor commutes with the powers of `t d/dt`. -/
theorem theta_const_mul (c : ℝ) (F : ℝ → ℝ) (n : ℕ) :
    theta^[n] (fun t => c * F t) = fun t => c * theta^[n] F t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext t
    simp only [theta, deriv_const_mul_field]
    ring

/-- The derivatives of `fnT i` are those of `fnL i` times the factor `half i`. -/
theorem theta_fnT (i n : ℕ) (t : ℝ) : theta^[n] (fnT i) t = half i * theta^[n] (fnL i) t :=
  congrFun (theta_const_mul (half i) (fnL i) n) t

/-- A bound of `x` gives a bound of `half i * x`. -/
theorem abs_half_mul_le {x C y : ℝ} (h : |x| ≤ C * y) : |half i * x| ≤ |half i| * C * y := by
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- **The functions at the mass shell**, up to their values there. -/
theorem fnT_zero_bound (hi : i < 857) (hc : fnConv i = true) : ∃ C, ∀ t ∈ Ioo (0 : ℝ) 1,
    |fnT i t - fnT i 0| ≤ C * t ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC⟩ := (shellFn hi hc).zero
  refine ⟨|half i| * C, fun t ht => ?_⟩
  rw [fnT_eq_mul, fnT_eq_mul, ← mul_sub]
  exact abs_half_mul_le (hC t ht)

/-- **The derivatives at the mass shell**, for the functions that converge there. -/
theorem theta_fnT_zero_bound (hi : i < 857) (hc : fnConv i = true) {n : ℕ} (hn : n ≠ 0) :
    ∃ C, ∀ t ∈ Ioo (0 : ℝ) 1, |theta^[n] (fnT i) t| ≤ C * t ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC⟩ := (shellFn hi hc).theta n hn
  refine ⟨|half i| * C, fun t ht => ?_⟩
  rw [theta_fnT]
  exact abs_half_mul_le (hC t ht)

/-- **The functions that do not converge on the mass shell**, with all derivatives. -/
theorem theta_fnT_edge_bound (hi : i < 857) (hc : fnConv i = false) (n : ℕ) :
    ∃ C, ∀ t ∈ Ioo (0 : ℝ) 1, |theta^[n] (fnT i) t| ≤ C * t ^ (-(1 / 16) : ℝ) := by
  obtain ⟨C, hC⟩ := (edgeFn hi hc).theta n
  refine ⟨|half i| * C, fun t ht => ?_⟩
  rw [theta_fnT]
  exact abs_half_mul_le (hC t ht)

/-- **The functions at infinity**, with all derivatives; the constant functions are excluded. -/
theorem fnT_far_bound (hi : i < 857) (hc : fnCst i = false) (n : ℕ) :
    ∃ C, ∀ t : ℝ, 8 < t → |theta^[n] (fnT i) t| ≤ C * t ^ (-(fnRate i : ℝ) / 16) := by
  obtain ⟨C, hC⟩ := farFn hi hc (hasLim hi) n
  refine ⟨|half i| * C, fun t ht => ?_⟩
  rw [theta_fnT]
  exact abs_half_mul_le (hC t ht)

/-! ### The constant functions -/

/-- The numbers of the constant functions are below `857`. -/
theorem fnCst_lt (hc : fnCst i = true) : i < 857 := by
  by_contra h
  simp only [fnCst, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq] at hc
  omega

/-- **The six constant functions.** -/
theorem fnT_const (hc : fnCst i = true) {t : ℝ} (ht : 0 ≤ t) : fnT i t = fnT i 0 := by
  rw [fnT_eq_mul, fnT_eq_mul, fnL_const (fnCst_lt hc) hc ht]

/-- The derivatives of the constant functions are zero. -/
theorem theta_fnT_const (hc : fnCst i = true) {n : ℕ} (hn : n ≠ 0) {t : ℝ} (ht : 0 < t) :
    theta^[n] (fnT i) t = 0 := by
  have h : EqOn (fnT i) (fun _ => fnT i 0) (Ioi 0) := fun t ht => fnT_const hc (mem_Ioi.1 ht).le
  rw [theta_eqOn isOpen_Ioi h n ht]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h1 : theta (fun _ : ℝ => fnT i 0) = fun _ => 0 * (0 : ℝ) := by
    funext t
    simp [theta]
  rw [Function.iterate_succ_apply, h1, theta_const_mul 0 (fun _ => 0) m]
  exact zero_mul _

/-- **The product of four tadpoles.** -/
theorem fnT_tadpole {t : ℝ} (ht : 0 ≤ t) : fnT 0 t = 1 / 16 := by
  have h1 : fnKey 0 = 28823244582250086 := by decide +kernel
  have h2 : Nat.blt (fnKey 0 / 16 ^ 14) 17 = true := by decide +kernel
  have h := isLim_tadpole ht
  rw [← h1] at h
  rw [fnT_eq_mul, fnL_eq ht h, half, h2, Bool.cond_true, one_mul]

end QED.FourLoop.GroupV.OtherFive
