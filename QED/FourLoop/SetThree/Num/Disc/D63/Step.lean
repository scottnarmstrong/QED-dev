/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D63.Data
public import QED.FourLoop.SetThree.Num.Disc.D63.Path
public import QED.FourLoop.SetThree.Num.Disc.D63.Grow1
public import QED.FourLoop.SetThree.Num.Disc.D63.Pass1
public import QED.FourLoop.SetThree.Num.Disc.D63.Pass2
public import QED.FourLoop.SetThree.Num.Disc.D63.Pass3
public import QED.FourLoop.SetThree.Num.Disc.D63.Pass4
public import QED.FourLoop.SetThree.Num.Disc.D63.Pass5
public import QED.FourLoop.SetThree.Num.Disc.D63.Pass6

/-!
# The step over the disc around `T = 63/2`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The growth on the path. -/
theorem grow63 : ∀ l ∈ path63,
    l.side = true ∧ growTest base63 sysRows 51 1000 l = true := by
  intro l hl
  simp only [path63, List.mem_cons, List.not_mem_nil, or_false] at hl
  subst hl
  simpa only [Bool.and_eq_true] using grow63s1

/-- All columns pass the tests. -/
theorem passed63 : ∀ c ∈ disc63, c.Passed base63 sysRows 51 path63 := by
  simp only [disc63, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨passed63c0, passed63c1, passed63c2, passed63c3, passed63c4, passed63c5, passed63c6,
     passed63c7, passed63c8, passed63c9, passed63c10, passed63c11, passed63c12, passed63c13,
     passed63c14, passed63c15, passed63c16, passed63c17, passed63c18, passed63c19, passed63c20,
     passed63c21, passed63c22, passed63c23, passed63c24, passed63c25⟩

/-- **The step over the disc**, from the errors `E` to the errors `E'`. -/
theorem discStep63 {Z : ℕ → ℂ → ℂ} {x : ℕ → ℝ} {E : List ℕ} (E' : List ℕ)
    (h : NearCols base63 51 disc63 Z x (pnt ⟨-1, 0⟩ 1) E)
    (hZ : SolvesOn base63 sysRows 51 path63 Z)
    (hE : stepErrs 1 676667094 1048576 26
      (disc63.map ComplexPanel.Column.dn) E E' = true) :
    NearCols base63 51 disc63 Z x (pnt ⟨1, 0⟩ 1) E' :=
  h.step (fn := 676667094) (fd := 1048576) (Y := 1000) E' hZ
    (by decide +kernel) grow63 passed63 hE

end QED.FourLoop.SetThree.Num.Final
