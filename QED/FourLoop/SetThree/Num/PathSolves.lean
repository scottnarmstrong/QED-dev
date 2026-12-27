/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CentreFour
public import QED.FourLoop.SetThree.Num.CentreRows
public import QED.FourLoop.SetThree.Num.LimitMeromorphic
public import QED.Quadrature.ComplexDisc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The continued solution solves the system on the discs

The discs have real centres and lie in the half plane `Re T > 0`. There a multiple of the continued
solution of the limit system solves `sysRows`, with and without the integral as the last function.
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num

namespace Final

/-- The disc has a real centre and is in the right half plane. -/
def rightTest (B : Panel) : Bool :=
  and (and (decide (B.α.im = 0)) (decide (B.η.im = 0)))
    (and (Nat.ble 1 B.m) (Nat.blt B.η.re.natAbs B.α.re.toNat))

theorem re_pos {B : Panel} (h : rightTest B = true) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 < (B.ptC z).re := by
  simp only [rightTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hm : (0 : ℝ) < B.m := by exact_mod_cast Nat.le_of_ble_eq_true h3
  have h5 : |(B.η.re : ℝ)| < B.α.re := by
    have h6 : B.η.re.natAbs < B.α.re.toNat := Nat.le_of_ble_eq_true h4
    have h7 : |B.η.re| < B.α.re := abs_lt.2 ⟨by omega, by omega⟩
    exact_mod_cast h7
  have h6 : |(B.η.re : ℝ) * z.re| ≤ |(B.η.re : ℝ)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_re_le_norm z).trans hz)
  have e : (B.ptC z).re = (B.α.re + B.η.re * z.re) / B.m := by
    rw [Panel.ptC, h1, h2, Complex.div_natCast_re]
    simp
  rw [e]
  have := neg_abs_le ((B.η.re : ℝ) * z.re)
  exact div_pos (by linarith) hm

/-- If the denominators of the first `50` rows are not zero, the one of the last row is not zero. -/
theorem den_last_ne {T : ℂ} (hT : 0 < T.re)
    (h : ∀ i < 50, pev (sysRows.getD i ⟨[], []⟩).den T ≠ 0) :
    pev (sysRows.getD 50 ⟨[], []⟩).den T ≠ 0 := by
  have h0 := h 0 (by norm_num)
  rw [den_free (by norm_num)] at h0
  have hp : poleAt 0 ≠ 0 := by decide +kernel
  have h4 : T - 4 ≠ 0 := fun e => h0 (by rw [e, zero_pow hp, zero_mul])
  have h1 : T ≠ 0 := fun e => by simp [e] at hT
  rw [sysRows_last]
  simp [pev, P2.cev_cons, P2.cev, h1]
  rwa [neg_add_eq_sub]

end Final

open Final

variable {S : SysData} {F : ℝ → Fin S.n → ℝ} {g : ℝ → ℝ} {W : ℕ → ℂ → ℂ}

/-- **The continued solution on a disc**, for `N = 51` and without the integral for `N = 50`. -/
theorem Continued.solvesOn (hS : IsFinal S) (hW : Continued S F g W) (t : ℝ) {B : Panel}
    (hB : rightTest B = true) {N : ℕ} (hN : N = 51 ∨ N = 50) (L : List Leg) :
    SolvesOn B sysRows N L fun i T => t * W i T := by
  intro z hz _ hd i hi
  have hT := re_pos hB hz
  have hi' : i < 51 := by omega
  have hd' : ∀ i < 51, pev (sysRows.getD i ⟨[], []⟩).den (B.ptC z) ≠ 0 := by
    intro j hj
    rcases hN with hN | hN
    · exact hd j (by omega)
    · by_cases h : j < 50
      · exact hd j (by omega)
      · rw [show j = 50 by omega]
        exact den_last_ne hT fun k hk => hd k (by omega)
  have h1 := hW.deriv (B.ptC z) hT (fun i hi => by
    have hi : i < 51 := by rw [hS.n] at hi; omega
    rw [den_sysRows hS hi]; exact hd' i hi) i (by rw [hS.n]; omega)
  rw [rhs_sysRows hS hi'] at h1
  rw [rhs_smul]
  exact h1.const_mul (t : ℂ)

end QED.FourLoop.SetThree.Num
end
