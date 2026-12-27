/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D31.Data
public import QED.FourLoop.SetThree.Num.Disc.D31.Path
public import QED.FourLoop.SetThree.Num.Disc.D1.Data
public import QED.FourLoop.SetThree.Num.Disc.D1.Path
public import QED.FourLoop.SetThree.Num.Disc.Errors
public import QED.Quadrature.ColumnEnd
public import QED.FourLoop.SetThree.Num.Disc.Point13Data

/-!
# The change of the columns at `T = 13 / 8`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The relations at `T = 13 / 8`. -/
def rel1 : List (List ℤ × List ℕ) := [(row1a.M, row1a.δ), (row1b.M, row1b.δ)]

/-- The numbers of the change of the columns at `T = 13 / 8`. -/
def joinD1 : JoinD :=
  JoinD.ofRows rel1 26 119
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0x3531dec0d4c77b03531dec0d4c77b03532, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0]]
    [0x1f9892903bdc0dab4167e5e572e9d68c, 0x1ce55c8eac79007395723ab1e401ce56]
    [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0x10, 0x10, 0x1d, 9, 0x17, 0x1b, 0x1d, 0,
     0x18]
    1 1

theorem meet1 : meetAt base31 base1 (-1) 1 = true := by decide +kernel

theorem side1 : joinD1.sideTest 50 base31.wt base1.wt = true := by decide +kernel

theorem jumps1 : allN 26 (fun c => allN 50 (joinD1.jumpTest base1.wt (-1) 1
    (disc31.getD c .zero) (disc1.getD c .zero) (rel1.map fun R => R.1.getD c 0)
    (joinD1.ε.getD c 0))) = true := by decide +kernel

theorem errs1 : allN 26 (fun c => joinD1.errTest (errDown13.getD c 0) (errDown1.getD c 0) c) =
    true := by decide +kernel

/-- **The change to the columns of the disc around `T = 1`.** -/
theorem join1 {Z : ℕ → ℂ → ℂ} {x : ℕ → ℝ}
    (h : NearCols base31 50 disc31 Z x (pnt ⟨-1, 0⟩ 1) errDown13)
    (hR : ∀ R ∈ rel1, |∑ c ∈ Finset.range 26, x c * (R.1.getD c 0 : ℤ)| ≤
      ∑ c ∈ Finset.range 26, |x c| * (R.2.getD c 0 : ℕ)) :
    NearCols base1 50 disc1 Z x (pnt ⟨1, 0⟩ 1) errDown1 :=
  h.join_rows disc1 1 errDown1 hR meet1 rfl side1
    (fun c hc => allN_get jumps1 c hc) errs1

end QED.FourLoop.SetThree.Num.Final
