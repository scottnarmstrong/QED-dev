/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D4.Data
public import QED.FourLoop.SetThree.Num.Disc.D4.Path
public import QED.FourLoop.SetThree.Num.Disc.D59.Data
public import QED.FourLoop.SetThree.Num.Disc.D59.Path
public import QED.FourLoop.SetThree.Num.Disc.Errors
public import QED.Quadrature.ColumnEnd

/-!
# The change of the columns at `T = 23 / 4`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The relations at `T = 23 / 4`. -/
def rel59 : List (List ℤ × List ℕ) := []

/-- The numbers of the change of the columns at `T = 23 / 4`. -/
def joinD59 : JoinD :=
  JoinD.ofRows rel59 26 0
    []
    []
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    1 1

theorem meet59 : meetAt base4 base59 1 (-1) = true := by decide +kernel

theorem side59 : joinD59.sideTest 51 base4.wt base59.wt = true := by decide +kernel

theorem jumps59 : allN 26 (fun c => allN 51 (joinD59.jumpTest base59.wt 1 (-1)
    (disc4.getD c .zero) (disc59.getD c .zero) (rel59.map fun R => R.1.getD c 0)
    (joinD59.ε.getD c 0))) = true := by decide +kernel

theorem errs59 : allN 26 (fun c => joinD59.errTest (errUp4.getD c 0) (errUp59.getD c 0) c) =
    true := by decide +kernel

/-- **The change to the columns of the disc around `T = 59/8`.** -/
theorem join59 {Z : ℕ → ℂ → ℂ} {x : ℕ → ℝ}
    (h : NearCols base4 51 disc4 Z x (pnt ⟨1, 0⟩ 1) errUp4)
    (hR : ∀ R ∈ rel59, |∑ c ∈ Finset.range 26, x c * (R.1.getD c 0 : ℤ)| ≤
      ∑ c ∈ Finset.range 26, |x c| * (R.2.getD c 0 : ℕ)) :
    NearCols base59 51 disc59 Z x (pnt ⟨-1, 0⟩ 1) errUp59 :=
  h.join_rows disc59 (-1) errUp59 hR meet59 rfl side59
    (fun c hc => allN_get jumps59 c hc) errs59

end QED.FourLoop.SetThree.Num.Final
