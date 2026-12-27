/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D16.Data
public import QED.FourLoop.SetThree.Num.Disc.D16.Path
public import QED.FourLoop.SetThree.Num.Disc.D63.Data
public import QED.FourLoop.SetThree.Num.Disc.D63.Path
public import QED.FourLoop.SetThree.Num.Disc.Errors
public import QED.Quadrature.ColumnEnd

/-!
# The change of the columns at `T = 23`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The relations at `T = 23`. -/
def rel63 : List (List ℤ × List ℕ) := []

/-- The numbers of the change of the columns at `T = 23`. -/
def joinD63 : JoinD :=
  JoinD.ofRows rel63 26 0
    []
    []
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    1 1

theorem meet63 : meetAt base16 base63 1 (-1) = true := by decide +kernel

theorem side63 : joinD63.sideTest 51 base16.wt base63.wt = true := by decide +kernel

theorem jumps63 : allN 26 (fun c => allN 51 (joinD63.jumpTest base63.wt 1 (-1)
    (disc16.getD c .zero) (disc63.getD c .zero) (rel63.map fun R => R.1.getD c 0)
    (joinD63.ε.getD c 0))) = true := by decide +kernel

theorem errs63 : allN 26 (fun c => joinD63.errTest (errUp23.getD c 0) (errUp63.getD c 0) c) =
    true := by decide +kernel

/-- **The change to the columns of the disc around `T = 63/2`.** -/
theorem join63 {Z : ℕ → ℂ → ℂ} {x : ℕ → ℝ}
    (h : NearCols base16 51 disc16 Z x (pnt ⟨1, 0⟩ 1) errUp23)
    (hR : ∀ R ∈ rel63, |∑ c ∈ Finset.range 26, x c * (R.1.getD c 0 : ℤ)| ≤
      ∑ c ∈ Finset.range 26, |x c| * (R.2.getD c 0 : ℕ)) :
    NearCols base63 51 disc63 Z x (pnt ⟨-1, 0⟩ 1) errUp63 :=
  h.join_rows disc63 (-1) errUp63 hR meet63 rfl side63
    (fun c hc => allN_get jumps63 c hc) errs63

end QED.FourLoop.SetThree.Num.Final
