/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D4.Data
public import QED.FourLoop.SetThree.Num.Disc.D4Down.Path
public import QED.FourLoop.SetThree.Num.Disc.D31.Data
public import QED.FourLoop.SetThree.Num.Disc.D31.Path
public import QED.FourLoop.SetThree.Num.Disc.Errors
public import QED.Quadrature.ColumnEnd

/-!
# The change of the columns at `T = 9 / 4`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The relations at `T = 9 / 4`. -/
def rel31 : List (List ℤ × List ℕ) := []

/-- The numbers of the change of the columns at `T = 9 / 4`. -/
def joinD31 : JoinD :=
  JoinD.ofRows rel31 26 0
    []
    []
    [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1]
    1 1

theorem meet31 : meetAt base4Down base31 (-1) 1 = true := by decide +kernel

theorem side31 : joinD31.sideTest 50 base4Down.wt base31.wt = true := by decide +kernel

theorem jumps31 : allN 26 (fun c => allN 50 (joinD31.jumpTest base31.wt (-1) 1
    (disc4.getD c .zero) (disc31.getD c .zero) (rel31.map fun R => R.1.getD c 0)
    (joinD31.ε.getD c 0))) = true := by decide +kernel

theorem errs31 : allN 26 (fun c => joinD31.errTest (errDown4.getD c 0) (errDown31.getD c 0) c) =
    true := by decide +kernel

/-- **The change to the columns of the disc around `T = 31/16`.** -/
theorem join31 {Z : ℕ → ℂ → ℂ} {x : ℕ → ℝ}
    (h : NearCols base4Down 50 disc4 Z x (pnt ⟨-1, 0⟩ 1) errDown4)
    (hR : ∀ R ∈ rel31, |∑ c ∈ Finset.range 26, x c * (R.1.getD c 0 : ℤ)| ≤
      ∑ c ∈ Finset.range 26, |x c| * (R.2.getD c 0 : ℕ)) :
    NearCols base31 50 disc31 Z x (pnt ⟨1, 0⟩ 1) errDown31 :=
  h.join_rows disc31 1 errDown31 hR meet31 rfl side31
    (fun c hc => allN_get jumps31 c hc) errs31

end QED.FourLoop.SetThree.Num.Final
