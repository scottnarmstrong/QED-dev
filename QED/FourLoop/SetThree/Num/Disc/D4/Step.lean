/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D4.Data
public import QED.FourLoop.SetThree.Num.Disc.D4.Path
public import QED.FourLoop.SetThree.Num.Disc.D4.Grow1
public import QED.FourLoop.SetThree.Num.Disc.D4.Grow2
public import QED.FourLoop.SetThree.Num.Disc.D4.Pass1
public import QED.FourLoop.SetThree.Num.Disc.D4.Pass2
public import QED.FourLoop.SetThree.Num.Disc.D4.Pass3
public import QED.FourLoop.SetThree.Num.Disc.D4.Pass4
public import QED.FourLoop.SetThree.Num.Disc.D4.Pass5
public import QED.FourLoop.SetThree.Num.Disc.D4.Pass6

/-!
# The step over the disc around `T = 4`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The growth on the path. -/
theorem grow4 : ∀ l ∈ path4,
    l.side = true ∧ growTest base4 sysRows 51 1000 l = true := by
  intro l hl
  simp only [path4, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · simpa only [Bool.and_eq_true] using grow4s1
  · simpa only [Bool.and_eq_true] using grow4s2

/-- All columns pass the tests. -/
theorem passed4 : ∀ c ∈ disc4, c.Passed base4 sysRows 51 path4 := by
  simp only [disc4, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨passed4c0, passed4c1, passed4c2, passed4c3, passed4c4, passed4c5, passed4c6, passed4c7,
     passed4c8, passed4c9, passed4c10, passed4c11, passed4c12, passed4c13, passed4c14,
     passed4c15, passed4c16, passed4c17, passed4c18, passed4c19, passed4c20, passed4c21,
     passed4c22, passed4c23, passed4c24, passed4c25⟩

/-- **The step over the disc**, from the errors `E` to the errors `E'`. -/
theorem discStep4 {Z : ℕ → ℂ → ℂ} {x : ℕ → ℝ} {E : List ℕ} (E' : List ℕ)
    (h : NearCols base4 51 disc4 Z x (pnt ⟨1, 0⟩ 4) E)
    (hZ : SolvesOn base4 sysRows 51 path4 Z)
    (hE : stepErrs 2 31637803 1048576 26
      (disc4.map ComplexPanel.Column.dn) E E' = true) :
    NearCols base4 51 disc4 Z x (pnt ⟨1, 0⟩ 1) E' :=
  h.step (fn := 31637803) (fd := 1048576) (Y := 1000) E' hZ
    (by decide +kernel) grow4 passed4 hE

end QED.FourLoop.SetThree.Num.Final
