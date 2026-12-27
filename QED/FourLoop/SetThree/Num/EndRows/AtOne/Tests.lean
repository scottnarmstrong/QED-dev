/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.EndRows.AtOne.Data
public import QED.FourLoop.SetThree.Num.EndRows.System
public import QED.FourLoop.SetThree.Num.CentreData

/-!
# The tests for the rows at `T = 1`

All tests are proved by evaluation in the kernel.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.AtOne
open QED.Quadrature.EndRow

theorem side : cert.sideTest 16 = true := by decide +kernel

theorem rows : ∀ i < cert.n, cert.rowTest 16 i = true := by decide +kernel

/-- The tests of the system hold. -/
theorem passed : cert.Passed 16 where
  side := side
  rows := rows
  chain c hc := absurd hc (Nat.not_lt_zero c)
  expand := by decide +kernel
  pow := by decide +kernel

/-- The matrix belongs to the limit system. -/
theorem link : cert.linkAll [8, 5] [8] EndRows.innerSys = true := by decide +kernel

/-- **The test of the row**, with the error `2 ^ (-279)`. -/
theorem rowA_test : cert.singleTest rowA 279 = true := by decide +kernel

/-- The row at `x = 0` is a combination of two rows of the residue. -/
theorem rowA_zero : ∀ i : Fin 49,
    73767298725 * QED.Quadrature.ComplexPanel.stairVal 0 (rowAQ.getD i []) =
      -227256846901584833098014275613892061151812387121137001504846354782103322162218784171672944014275435403673600 *
        Final.numer 1 31 i +
      1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512 *
        Final.numer 1 47 i := by decide +kernel

/-- **The test of the row**, with the error `2 ^ (-280)`. -/
theorem rowB_test : cert.singleTest rowB 280 = true := by decide +kernel

/-- The row at `x = 0` is a combination of two rows of the residue. -/
theorem rowB_zero : ∀ i : Fin 49,
    3 * QED.Quadrature.ComplexPanel.stairVal 0 (rowBQ.getD i []) =
      521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728256 *
        Final.numer 1 31 i +
      0 *
        Final.numer 1 47 i := by decide +kernel

end QED.FourLoop.SetThree.Num.AtOne
end
