/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.Convergence
public import QED.FourLoop.LoopA.EquationData
public import QED.FourLoop.LoopA.MassPrimitive
public import QED.FourLoop.Passage.RowDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The system of the row for the squared mass

The row is written for 58 functions: the 57 functions of the squared mass `T`, and `T` times the
integral over the photon mass, which is bounded near `0`.

* `sol`: the 58 functions;
* `FnEqns`, `TargetEqn`: the equations of the 57 functions, and the equation of the target;
* `sysTest`: the test that a stored system consists of these equations;
* `solution_sol`: **the 58 functions solve every system that passes the test**.
-/

@[expose] public section

namespace QED.FourLoop.LoopA

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg Finset Set

noncomputable section

/-- The 57 functions, and `T` times the integral over the mass. -/
def sol (T : ℝ) : Fin 58 → ℝ := Fin.snoc (α := fun _ => ℝ) (fn T) (T * massInt T)

@[simp] theorem sol_castSucc (T : ℝ) (i : Fin 57) : sol T i.castSucc = fn T i :=
  Fin.snoc_castSucc (α := fun _ => ℝ) ..

@[simp] theorem sol_last (T : ℝ) : sol T (Fin.last 57) = T * massInt T :=
  Fin.snoc_last (α := fun _ => ℝ) ..

/-- The growth of the function `i` at infinity: the power of `T` in the 57 functions, and `1` for
the last function. -/
def solPow (i : ℕ) : ℕ := if h : i < 57 then pow ⟨i, h⟩ else 1

theorem solPow_eq (i : Fin 57) : solPow i = pow i := dite_eq_left i.2

/-- The differential equations of the 57 functions. -/
def FnEqns : Prop := ∀ T : ℝ, 0 < T → ∀ i : Fin 57,
  evp (eqLead eqs i) T * deriv (fun T => fn T i) T = ∑ j : Fin 57, evp (eqCoef eqs i j) T * fn T j

/-- The target is a combination of the 57 functions. -/
def TargetEqn : Prop := ∀ T : ℝ, 0 < T →
  tgtFactor * (T ^ 2 * (T - 2) * (T - 4)) * heavyLbl T = ∑ j, evp (tgtNum j) T * fn T j

/-- The first coefficient `108 T ^ 3 (T - 2) (T - 4)` of the equation of the last function. -/
def massLead : List ℤ := [0, 0, 0, 864, -648, 108]

/-- The coefficient `108 T ^ 2 (T - 2) (T - 6)` of the last function in its equation. -/
def massCoef : List ℤ := [0, 0, 1296, -864, 108]

/-- The stored system consists of the equations of the 57 functions and of the equation of the
last function. -/
def sysTest (S : List Col) : Bool :=
  (allBelow (fun i => (eqL (eqLead S i) (eqLead eqs i) && zeroL (eqCoef S i 57)) &&
    allBelow (fun j => eqL (eqCoef S i j) (eqCoef eqs i j)) 57) 57 &&
  allBelow (fun j => eqL (eqCoef S 57 j) (mulL [2, 1] (tgtNums.getD j []))) 57) &&
  (eqL (eqLead S 57) massLead && eqL (eqCoef S 57 57) massCoef)

theorem evp_eq_of_eqL {l l' : List ℤ} (h : eqL l l' = true) (x : ℝ) : evp l x = evp l' x := by
  rw [← aeval_polL, polL_eq h, aeval_polL]

theorem evp_eq_zero_of_zeroL {l : List ℤ} (h : zeroL l = true) (x : ℝ) : evp l x = 0 := by
  rw [← aeval_polL, polL_eq_zero h, map_zero]

theorem analyticAt_sol {T : ℝ} (hT : 0 < T) (i : Fin 58) : AnalyticAt ℝ (fun T => sol T i) T := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [sol_last]
    exact analyticAt_id.mul (massInt_spec.1 T hT)
  · simpa only [sol_castSucc] using (analyticAt_pi_iff.1 (analyticOnNhd_fn T hT)) i

/-- The equations of the 58 functions, one by one. -/
theorem sol_eqn (hF : FnEqns) (hH : TargetEqn) {S : List Col} (hS : sysTest S = true) {T : ℝ}
    (hT : 0 < T) (i : Fin 58) : evp (eqLead S i) T * deriv (fun T => sol T i) T =
      ∑ j : Fin 58, evp (eqCoef S i j) T * sol T j := by
  simp only [sysTest, Bool.and_eq_true] at hS
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hS
  rw [Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [sol_last, sol_castSucc, Fin.val_last, Fin.val_castSucc]
    rw [evp_eq_of_eqL h3, evp_eq_of_eqL h4]
    have h5 (j : Fin 57) : evp (eqCoef S 57 j) T * fn T j =
        (T + 2) * (evp (tgtNum j) T * fn T j) := by
      rw [evp_eq_of_eqL (allBelow_sound h2 j j.2), ← aeval_polL, polL_mulL, map_mul, aeval_polL,
        aeval_polL, tgtNum]
      simp only [evp_cons, evp_nil]
      push_cast
      ring
    have h6 : deriv (fun T => T * massInt T) T = massInt T + T * deriv massInt T := by
      rw [deriv_fun_mul differentiableAt_fun_id (massInt_spec.1 T hT).differentiableAt, deriv_id'',
        one_mul]
    have h7 := massInt_spec.2.1 T hT
    have h8 : (tgtFactor : ℝ) = 36 := by norm_num [tgtFactor]
    rw [sum_congr rfl fun j _ => h5 j, ← mul_sum, ← hH T hT, h6, h8]
    simp only [massLead, massCoef, evp_cons, evp_nil]
    push_cast
    linear_combination 36 * T ^ 2 * (T - 2) * h7
  · have h5 := allBelow_sound h1 i i.2
    simp only [Bool.and_eq_true] at h5
    obtain ⟨⟨h5, h6⟩, h7⟩ := h5
    simp only [sol_last, sol_castSucc, Fin.val_last, Fin.val_castSucc]
    rw [evp_eq_of_eqL h5, evp_eq_zero_of_zeroL h6, zero_mul, add_zero, hF T hT i]
    exact sum_congr rfl fun j _ => by rw [evp_eq_of_eqL (allBelow_sound h7 j j.2)]

/-- **The 58 functions solve the stored system.** -/
theorem solution_sol (hF : FnEqns) (hH : TargetEqn) {S : List Col} (hS : sysTest S = true) :
    Solution (ι := Ord fun _ : Fin 58 => 0) (eqE S) (eqM S) fun T s => sol T s.1 := by
  refine ⟨fun T hT => analyticAt_pi_iff.2 fun s => analyticAt_sol hT s.1, fun T hT s => ?_⟩
  have h1 : deriv (fun T (s : Ord fun _ : Fin 58 => 0) => sol T s.1) T s =
      deriv (fun T => sol T s.1) T :=
    congrFun (deriv_pi fun s => (analyticAt_sol hT s.1).differentiableAt) s
  rw [h1, Fintype.sum_sigma]
  exact (sol_eqn hF hH hS hT s.1).trans (sum_congr rfl fun j _ =>
    (Fin.sum_univ_one fun y : Fin 1 => eqM S s ⟨j, y⟩ T * sol T j).symm)

end

end QED.FourLoop.LoopA

end
