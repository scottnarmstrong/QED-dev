/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.EndRowSound
public import QED.FourLoop.SetThree.Num.EndRows.AtInfinity.Data
import Mathlib.Tactic.IntervalCases

/-!
# The tests for the rows at infinity

All tests are proved by evaluation in the kernel.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.AtInfinity
open QED.Quadrature.EndRow

theorem side : cert.sideTest 16 = true := by decide +kernel

theorem rows : ∀ i < cert.n, cert.rowTest 16 i = true := by decide +kernel

theorem expand : cert.expandTest = true := by decide +kernel

theorem pow : cert.powTest = true := by decide +kernel

theorem test0 : cert.chainTest 0 = true := by decide +kernel

theorem test1 : cert.chainTest 1 = true := by decide +kernel

theorem test2 : cert.chainTest 2 = true := by decide +kernel

theorem test3 : cert.chainTest 3 = true := by decide +kernel

theorem test4 : cert.chainTest 4 = true := by decide +kernel

theorem test5 : cert.chainTest 5 = true := by decide +kernel

theorem test6 : cert.chainTest 6 = true := by decide +kernel

theorem test7 : cert.chainTest 7 = true := by decide +kernel

theorem test8 : cert.chainTest 8 = true := by decide +kernel

theorem test9 : cert.chainTest 9 = true := by decide +kernel

theorem test10 : cert.chainTest 10 = true := by decide +kernel

theorem test11 : cert.chainTest 11 = true := by decide +kernel

theorem test12 : cert.chainTest 12 = true := by decide +kernel

/-- All tests hold. -/
theorem passed : cert.Passed 16 where
  side := side
  rows := rows
  chain c hc := by
    have hc : c < 13 := hc
    interval_cases c
    · exact test0
    · exact test1
    · exact test2
    · exact test3
    · exact test4
    · exact test5
    · exact test6
    · exact test7
    · exact test8
    · exact test9
    · exact test10
    · exact test11
    · exact test12
  expand := expand
  pow := pow

/-- The errors of the rows that are conditions. -/
theorem errors : ∀ c < 4, cert.errorTest 15 82 c = true := by decide +kernel

end QED.FourLoop.SetThree.Num.AtInfinity
end
