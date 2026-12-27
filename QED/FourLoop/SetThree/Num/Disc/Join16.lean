/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D59.Data
public import QED.FourLoop.SetThree.Num.Disc.D59.Path
public import QED.FourLoop.SetThree.Num.Disc.D16.Data
public import QED.FourLoop.SetThree.Num.Disc.D16.Path
public import QED.FourLoop.SetThree.Num.Disc.Errors
public import QED.Quadrature.ColumnEnd
public import QED.FourLoop.SetThree.Num.Disc.Point9Data

/-!
# The change of the columns at `T = 9`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The relations at `T = 9`. -/
def rel16 : List (List ℤ × List ℕ) := [(row16.M, row16.δ)]

/-- The numbers of the change of the columns at `T = 9`. -/
def joinD16 : JoinD :=
  JoinD.ofRows rel16 26 104
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0x89a27561c7a0d598b991dcdb52f274e6a, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0]]
    [0x2c5905f8d5321adf7eb1a8bb6bd9b]
    [0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0x9f, 0x15d, 0x4b, 0x142, 1,
     0x4f]
    1 1

theorem meet16 : meetAt base59 base16 1 (-1) = true := by decide +kernel

theorem side16 : joinD16.sideTest 51 base59.wt base16.wt = true := by decide +kernel

theorem jumps16 : allN 26 (fun c => allN 51 (joinD16.jumpTest base16.wt 1 (-1)
    (disc59.getD c .zero) (disc16.getD c .zero) (rel16.map fun R => R.1.getD c 0)
    (joinD16.ε.getD c 0))) = true := by decide +kernel

theorem errs16 : allN 26 (fun c => joinD16.errTest (errUp9.getD c 0) (errUp16.getD c 0) c) =
    true := by decide +kernel

/-- **The change to the columns of the disc around `T = 16`.** -/
theorem join16 {Z : ℕ → ℂ → ℂ} {x : ℕ → ℝ}
    (h : NearCols base59 51 disc59 Z x (pnt ⟨1, 0⟩ 1) errUp9)
    (hR : ∀ R ∈ rel16, |∑ c ∈ Finset.range 26, x c * (R.1.getD c 0 : ℤ)| ≤
      ∑ c ∈ Finset.range 26, |x c| * (R.2.getD c 0 : ℕ)) :
    NearCols base16 51 disc16 Z x (pnt ⟨-1, 0⟩ 1) errUp16 :=
  h.join_rows disc16 (-1) errUp16 hR meet16 rfl side16
    (fun c hc => allN_get jumps16 c hc) errs16

end QED.FourLoop.SetThree.Num.Final
