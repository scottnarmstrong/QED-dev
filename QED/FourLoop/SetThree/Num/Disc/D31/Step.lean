/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D31.Data
public import QED.FourLoop.SetThree.Num.Disc.D31.Path
public import QED.FourLoop.SetThree.Num.Disc.D31.Grow1
public import QED.FourLoop.SetThree.Num.Disc.D31.Pass1
public import QED.FourLoop.SetThree.Num.Disc.D31.Pass2
public import QED.FourLoop.SetThree.Num.Disc.D31.Pass3
public import QED.FourLoop.SetThree.Num.Disc.D31.Pass4
public import QED.FourLoop.SetThree.Num.Disc.D31.Pass5
public import QED.FourLoop.SetThree.Num.Disc.D31.Pass6

/-!
# The step over the disc around `T = 31/16`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The growth on the path. -/
theorem grow31 : ∀ l ∈ path31,
    l.side = true ∧ growTest base31 sysRows 50 1000 l = true := by
  intro l hl
  simp only [path31, List.mem_cons, List.not_mem_nil, or_false] at hl
  subst hl
  simpa only [Bool.and_eq_true] using grow31s1

/-- All columns pass the tests. -/
theorem passed31 : ∀ c ∈ disc31, c.Passed base31 sysRows 50 path31 := by
  simp only [disc31, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨passed31c0, passed31c1, passed31c2, passed31c3, passed31c4, passed31c5, passed31c6,
     passed31c7, passed31c8, passed31c9, passed31c10, passed31c11, passed31c12, passed31c13,
     passed31c14, passed31c15, passed31c16, passed31c17, passed31c18, passed31c19, passed31c20,
     passed31c21, passed31c22, passed31c23, passed31c24, passed31c25⟩

/-- **The step over the disc**, from the errors `E` to the errors `E'`. -/
theorem discStep31 {Z : ℕ → ℂ → ℂ} {x : ℕ → ℝ} {E : List ℕ} (E' : List ℕ)
    (h : NearCols base31 50 disc31 Z x (pnt ⟨1, 0⟩ 1) E)
    (hZ : SolvesOn base31 sysRows 50 path31 Z)
    (hE : stepErrs 1 5606270 1048576 26
      (disc31.map ComplexPanel.Column.dn) E E' = true) :
    NearCols base31 50 disc31 Z x (pnt ⟨-1, 0⟩ 1) E' :=
  h.step (fn := 5606270) (fd := 1048576) (Y := 1000) E' hZ
    (by decide +kernel) grow31 passed31 hE

end QED.FourLoop.SetThree.Num.Final
