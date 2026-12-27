/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D4Down.Step
public import QED.FourLoop.SetThree.Num.Disc.D31.Step
public import QED.FourLoop.SetThree.Num.Disc.D1.Step
public import QED.FourLoop.SetThree.Num.Disc.Join31
public import QED.FourLoop.SetThree.Num.Disc.Join1
public import QED.FourLoop.SetThree.Num.Disc.Point13

/-!
# The path downwards
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

open Finset

theorem stepErrs4Down : stepErrs 2 82649757 1048576 26 dn4Down
    errDown0 errDown4 = true := by decide +kernel

theorem stepErrs31 : stepErrs 1 5606270 1048576 26 (disc31.map ComplexPanel.Column.dn)
    errDown31 errDown13 = true := by decide +kernel

theorem stepErrs1 : stepErrs 3 312023896198 1048576 26 (disc1.map ComplexPanel.Column.dn)
    errDown1 errDown = true := by decide +kernel

theorem atDown : base31.ptC (pnt ⟨-1, 0⟩ 1) = (13 / 8) := by
  rw [pnt_int, base31, Panel.ptC]
  push_cast
  norm_num

/-- **The columns on the path from `T = 4 - 7 / 16` to `T = 3 / 8`.** -/
theorem down {Z : ℕ → ℂ → ℂ} {x : ℕ → ℝ}
    (h : NearCols base4Down 50 disc4 Z x (pnt ⟨-1, 0⟩ 4) errDown0)
    (h4Down : SolvesOn base4Down sysRows 50 path4Down Z)
    (h31 : SolvesOn base31 sysRows 50 path31 Z)
    (h1 : SolvesOn base1 sysRows 50 path1 Z)
    (r0 : ∀ M : ℝ, (∀ i < 50, ‖Z i (13 / 8)‖ ≤ (end13.u.getD i 0 : ℝ) * M) →
      ‖∑ i ∈ range 50, (((row1a.m.getD i 0 : ℤ) / 2 ^ row1a.r : ℝ) : ℂ) * Z i (13 / 8)‖ ≤
        row1a.ε / 2 ^ row1a.r * M)
    (r1 : ∀ M : ℝ, (∀ i < 50, ‖Z i (13 / 8)‖ ≤ (end13.u.getD i 0 : ℝ) * M) →
      ‖∑ i ∈ range 50, (((row1b.m.getD i 0 : ℤ) / 2 ^ row1b.r : ℝ) : ℂ) * Z i (13 / 8)‖ ≤
        row1b.ε / 2 ^ row1b.r * M) :
    |∑ c ∈ range 26, x c * (row1a.M.getD c 0 : ℤ) - 2 ^ row1a.r / 2 ^ row1a.h * 0| ≤
      2 ^ row1a.r / 2 ^ row1a.h * 0 + ∑ c ∈ range 26, |x c| * (row1a.δ.getD c 0 : ℕ) ∧
    |∑ c ∈ range 26, x c * (row1b.M.getD c 0 : ℤ) - 2 ^ row1b.r / 2 ^ row1b.h * 0| ≤
      2 ^ row1b.r / 2 ^ row1b.h * 0 + ∑ c ∈ range 26, |x c| * (row1b.δ.getD c 0 : ℕ) ∧
    NearCols base1 50 disc1 Z x (pnt ⟨-1, 0⟩ 1) errDown := by
  have a0 := discStep4Down errDown4 h h4Down stepErrs4Down
  have a1 := discStep31 errDown13 (join31 a0 (by simp [rel31])) h31 stepErrs31
  have e0 : |∑ c ∈ range 26, x c * (row1a.M.getD c 0 : ℤ) - 2 ^ row1a.r / 2 ^ row1a.h * 0| ≤
      2 ^ row1a.r / 2 ^ row1a.h * 0 + ∑ c ∈ range 26, |x c| * (row1a.δ.getD c 0 : ℕ) :=
    a1.relation end13_passed rfl row1a_test atDown r0
  have e1 : |∑ c ∈ range 26, x c * (row1b.M.getD c 0 : ℤ) - 2 ^ row1b.r / 2 ^ row1b.h * 0| ≤
      2 ^ row1b.r / 2 ^ row1b.h * 0 + ∑ c ∈ range 26, |x c| * (row1b.δ.getD c 0 : ℕ) :=
    a1.relation end13_passed rfl row1b_test atDown r1
  have b2 := join1 a1 (fun R hR => by
    simp only [rel1, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · simpa only [mul_zero, sub_zero, zero_add] using e0
    · simpa only [mul_zero, sub_zero, zero_add] using e1
    )
  have a2 := discStep1 errDown b2 h1 stepErrs1
  exact ⟨e0, e1, a2⟩

end QED.FourLoop.SetThree.Num.Final
