/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D4.Step
public import QED.FourLoop.SetThree.Num.Disc.D59.Step
public import QED.FourLoop.SetThree.Num.Disc.D16.Step
public import QED.FourLoop.SetThree.Num.Disc.D63.Step
public import QED.FourLoop.SetThree.Num.Disc.Join59
public import QED.FourLoop.SetThree.Num.Disc.Join16
public import QED.FourLoop.SetThree.Num.Disc.Join63
public import QED.FourLoop.SetThree.Num.Disc.Point9

/-!
# The path upwards
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

open Finset

theorem stepErrs4 : stepErrs 2 31637803 1048576 26 (disc4.map ComplexPanel.Column.dn)
    errUp0 errUp4 = true := by decide +kernel

theorem stepErrs59 : stepErrs 1 156457458 1048576 26 (disc59.map ComplexPanel.Column.dn)
    errUp59 errUp9 = true := by decide +kernel

theorem stepErrs16 : stepErrs 3 5033846669590237 1048576 26 (disc16.map ComplexPanel.Column.dn)
    errUp16 errUp23 = true := by decide +kernel

theorem stepErrs63 : stepErrs 1 676667094 1048576 26 (disc63.map ComplexPanel.Column.dn)
    errUp63 errUp = true := by decide +kernel

theorem atUp : base59.ptC (pnt ⟨1, 0⟩ 1) = 9 := by
  rw [pnt_int, base59, Panel.ptC]
  push_cast
  norm_num

/-- **The columns on the path from `T = 4 + 7 / 16` to `T = 40`.** -/
theorem up {Z : ℕ → ℂ → ℂ} {x : ℕ → ℝ}
    (h : NearCols base4 51 disc4 Z x (pnt ⟨1, 0⟩ 4) errUp0)
    (h4 : SolvesOn base4 sysRows 51 path4 Z)
    (h59 : SolvesOn base59 sysRows 51 path59 Z)
    (h16 : SolvesOn base16 sysRows 51 path16 Z)
    (h63 : SolvesOn base63 sysRows 51 path63 Z)
    (r0 : ∀ M : ℝ, (∀ i < 51, ‖Z i 9‖ ≤ (end9.u.getD i 0 : ℝ) * M) →
      ‖∑ i ∈ range 51, (((row16.m.getD i 0 : ℤ) / 2 ^ row16.r : ℝ) : ℂ) * Z i 9‖ ≤
        row16.ε / 2 ^ row16.r * M) :
    NearCols base4 51 disc4 Z x (pnt ⟨1, 0⟩ 1) errUp4 ∧
    |∑ c ∈ range 26, x c * (row16.M.getD c 0 : ℤ) - 2 ^ row16.r / 2 ^ row16.h * 0| ≤
      2 ^ row16.r / 2 ^ row16.h * 0 + ∑ c ∈ range 26, |x c| * (row16.δ.getD c 0 : ℕ) ∧
    NearCols base63 51 disc63 Z x (pnt ⟨1, 0⟩ 1) errUp := by
  have a0 := discStep4 errUp4 h h4 stepErrs4
  have a1 := discStep59 errUp9 (join59 a0 (by simp [rel59])) h59 stepErrs59
  have e0 : |∑ c ∈ range 26, x c * (row16.M.getD c 0 : ℤ) - 2 ^ row16.r / 2 ^ row16.h * 0| ≤
      2 ^ row16.r / 2 ^ row16.h * 0 + ∑ c ∈ range 26, |x c| * (row16.δ.getD c 0 : ℕ) :=
    a1.relation end9_passed rfl row16_test atUp r0
  have b2 := join16 a1 (fun R hR => by
    simp only [rel16, List.mem_cons, List.not_mem_nil, or_false] at hR
    subst hR
    simpa only [mul_zero, sub_zero, zero_add] using e0)
  have a2 := discStep16 errUp23 b2 h16 stepErrs16
  have a3 := discStep63 errUp (join63 a2 (by simp [rel63])) h63 stepErrs63
  exact ⟨a0, e0, a3⟩

end QED.FourLoop.SetThree.Num.Final
