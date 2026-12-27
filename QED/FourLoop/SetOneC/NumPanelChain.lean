/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumPanelStep
public import QED.FourLoop.SetOneC.NumPanelPrec
public import QED.FourLoop.SetOneC.NumPanelJoin
import Mathlib.Tactic.NormNum

/-!
# Group I(c), decimals: the five regular panels

The errors of the approximate solutions are followed from `x = 1 / 2` to `x = 63 / 64`, in units of
`2 ^ (-prec)` times the weights. The result is `regular_panels`.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.FourLoop.DressedLoop.Num.Panel

noncomputable section

/-- The error at `x = 1 / 2`, in units of `2 ^ (-prec)` times the weights. -/
abbrev firstErr : ℕ := 1024

/-- The error at `x = 63 / 64`, in units of `2 ^ (-prec)` times the weights. -/
abbrev finalErr : ℕ := 8000000000000

/-- The panel `[1 / 2, 3 / 4]`. -/
theorem step1 (h : ∀ i : Fin 20,
      |Path.secondFun (1 / 2) i - val width prec (Panel1.sol.getD i nil) (-1)| ≤
        (Panel1.wt.getD i 0 : ℝ) * (1024 / 2 ^ prec)) (i : Fin 20) :
    |Path.secondFun (3 / 4) i - val width prec (Panel1.sol.getD i nil) 1| ≤
      (Panel1.wt.getD i 0 : ℝ) * (500000 / 2 ^ prec) := by
  exact_mod_cast panel_step (l := 1 / 2) (r := 3 / 4) (q := prec) (k := 37)
    (U := 1024) (V := 500000) (by norm_num) (by norm_num) Panel1.side_test
    Panel1.residual_test Panel1.match_test Panel1.rate_test
    Panel1.size_test (by decide +kernel) (by exact_mod_cast h) i

/-- The passage at `x = 3 / 4`. -/
theorem next1 (h : ∀ i : Fin 20,
      |Path.secondFun (3 / 4) i - val width prec (Panel1.sol.getD i nil) 1| ≤
        (Panel1.wt.getD i 0 : ℝ) * (500000 / 2 ^ prec)) (i : Fin 20) :
    |Path.secondFun (3 / 4) i - val width prec (Panel2.sol.getD i nil) (-1)| ≤
      (Panel2.wt.getD i 0 : ℝ) * (750000 / 2 ^ prec) := by
  exact_mod_cast panel_next (V := 500000) (U := 750000) rfl (by norm_num)
    PanelJoin.join_test1 (by norm_num) (by exact_mod_cast h) i

/-- The panel `[3 / 4, 7 / 8]`. -/
theorem step2 (h : ∀ i : Fin 20,
      |Path.secondFun (3 / 4) i - val width prec (Panel2.sol.getD i nil) (-1)| ≤
        (Panel2.wt.getD i 0 : ℝ) * (750000 / 2 ^ prec)) (i : Fin 20) :
    |Path.secondFun (7 / 8) i - val width prec (Panel2.sol.getD i nil) 1| ≤
      (Panel2.wt.getD i 0 : ℝ) * (70000000 / 2 ^ prec) := by
  exact_mod_cast panel_step (l := 3 / 4) (r := 7 / 8) (q := prec) (k := 36)
    (U := 750000) (V := 70000000) (by norm_num) (by norm_num) Panel2.side_test
    Panel2.residual_test Panel2.match_test Panel2.rate_test
    Panel2.size_test (by decide +kernel) (by exact_mod_cast h) i

/-- The passage at `x = 7 / 8`. -/
theorem next2 (h : ∀ i : Fin 20,
      |Path.secondFun (7 / 8) i - val width prec (Panel2.sol.getD i nil) 1| ≤
        (Panel2.wt.getD i 0 : ℝ) * (70000000 / 2 ^ prec)) (i : Fin 20) :
    |Path.secondFun (7 / 8) i - val width prec (Panel3.sol.getD i nil) (-1)| ≤
      (Panel3.wt.getD i 0 : ℝ) * (100000000 / 2 ^ prec) := by
  exact_mod_cast panel_next (V := 70000000) (U := 100000000) rfl (by norm_num)
    PanelJoin.join_test2 (by norm_num) (by exact_mod_cast h) i

/-- The panel `[7 / 8, 15 / 16]`. -/
theorem step3 (h : ∀ i : Fin 20,
      |Path.secondFun (7 / 8) i - val width prec (Panel3.sol.getD i nil) (-1)| ≤
        (Panel3.wt.getD i 0 : ℝ) * (100000000 / 2 ^ prec)) (i : Fin 20) :
    |Path.secondFun (15 / 16) i - val width prec (Panel3.sol.getD i nil) 1| ≤
      (Panel3.wt.getD i 0 : ℝ) * (7200000000 / 2 ^ prec) := by
  exact_mod_cast panel_step (l := 7 / 8) (r := 15 / 16) (q := prec) (k := 34)
    (U := 100000000) (V := 7200000000) (by norm_num) (by norm_num) Panel3.side_test
    Panel3.residual_test Panel3.match_test Panel3.rate_test
    Panel3.size_test (by decide +kernel) (by exact_mod_cast h) i

/-- The passage at `x = 15 / 16`. -/
theorem next3 (h : ∀ i : Fin 20,
      |Path.secondFun (15 / 16) i - val width prec (Panel3.sol.getD i nil) 1| ≤
        (Panel3.wt.getD i 0 : ℝ) * (7200000000 / 2 ^ prec)) (i : Fin 20) :
    |Path.secondFun (15 / 16) i - val width prec (Panel4.sol.getD i nil) (-1)| ≤
      (Panel4.wt.getD i 0 : ℝ) * (9000000000 / 2 ^ prec) := by
  exact_mod_cast panel_next (V := 7200000000) (U := 9000000000) rfl (by norm_num)
    PanelJoin.join_test3 (by norm_num) (by exact_mod_cast h) i

/-- The panel `[15 / 16, 31 / 32]`. -/
theorem step4 (h : ∀ i : Fin 20,
      |Path.secondFun (15 / 16) i - val width prec (Panel4.sol.getD i nil) (-1)| ≤
        (Panel4.wt.getD i 0 : ℝ) * (9000000000 / 2 ^ prec)) (i : Fin 20) :
    |Path.secondFun (31 / 32) i - val width prec (Panel4.sol.getD i nil) 1| ≤
      (Panel4.wt.getD i 0 : ℝ) * (310000000000 / 2 ^ prec) := by
  exact_mod_cast panel_step (l := 15 / 16) (r := 31 / 32) (q := prec) (k := 28)
    (U := 9000000000) (V := 310000000000) (by norm_num) (by norm_num) Panel4.side_test
    Panel4.residual_test Panel4.match_test Panel4.rate_test
    Panel4.size_test (by decide +kernel) (by exact_mod_cast h) i

/-- The passage at `x = 31 / 32`. -/
theorem next4 (h : ∀ i : Fin 20,
      |Path.secondFun (31 / 32) i - val width prec (Panel4.sol.getD i nil) 1| ≤
        (Panel4.wt.getD i 0 : ℝ) * (310000000000 / 2 ^ prec)) (i : Fin 20) :
    |Path.secondFun (31 / 32) i - val width prec (Panel5.sol.getD i nil) (-1)| ≤
      (Panel5.wt.getD i 0 : ℝ) * (440000000000 / 2 ^ prec) := by
  exact_mod_cast panel_next (V := 310000000000) (U := 440000000000) rfl (by norm_num)
    PanelJoin.join_test4 (by norm_num) (by exact_mod_cast h) i

/-- The panel `[31 / 32, 63 / 64]`. -/
theorem step5 (h : ∀ i : Fin 20,
      |Path.secondFun (31 / 32) i - val width prec (Panel5.sol.getD i nil) (-1)| ≤
        (Panel5.wt.getD i 0 : ℝ) * (440000000000 / 2 ^ prec)) (i : Fin 20) :
    |Path.secondFun (63 / 64) i - val width prec (Panel5.sol.getD i nil) 1| ≤
      (Panel5.wt.getD i 0 : ℝ) * (8000000000000 / 2 ^ prec) := by
  exact_mod_cast panel_step (l := 31 / 32) (r := 63 / 64) (q := prec) (k := 23)
    (U := 440000000000) (V := 8000000000000) (by norm_num) (by norm_num) Panel5.side_test
    Panel5.residual_test Panel5.match_test Panel5.rate_test
    Panel5.size_test (by decide +kernel) (by exact_mod_cast h) i

/-- **The regular panels**, from `x = 1 / 2` to `x = 63 / 64`. -/
theorem regular_panels (h : ∀ i : Fin 20,
      |Path.secondFun (1 / 2) i - val width prec (Panel1.sol.getD i nil) (-1)| ≤
        (Panel1.wt.getD i 0 : ℝ) * (firstErr / 2 ^ prec)) (i : Fin 20) :
    |Path.secondFun (63 / 64) i - val width prec (Panel5.sol.getD i nil) 1| ≤
      (Panel5.wt.getD i 0 : ℝ) * (finalErr / 2 ^ prec) := by
  have h₁ := step5 (next4 (step4 (next3 (step3 (next2 (step2 (next1 (step1
    (by exact_mod_cast h)))))))))
  exact_mod_cast h₁ i

end

end QED.FourLoop.DressedLoop.Num.Panel

end
