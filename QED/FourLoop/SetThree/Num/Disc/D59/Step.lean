/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D59.Data
public import QED.FourLoop.SetThree.Num.Disc.D59.Path
public import QED.FourLoop.SetThree.Num.Disc.D59.Grow1
public import QED.FourLoop.SetThree.Num.Disc.D59.Pass1
public import QED.FourLoop.SetThree.Num.Disc.D59.Pass2
public import QED.FourLoop.SetThree.Num.Disc.D59.Pass3
public import QED.FourLoop.SetThree.Num.Disc.D59.Pass4
public import QED.FourLoop.SetThree.Num.Disc.D59.Pass5
public import QED.FourLoop.SetThree.Num.Disc.D59.Pass6

/-!
# The step over the disc around `T = 59/8`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The growth on the path. -/
theorem grow59 : ∀ l ∈ path59,
    l.side = true ∧ growTest base59 sysRows 51 1000 l = true := by
  intro l hl
  simp only [path59, List.mem_cons, List.not_mem_nil, or_false] at hl
  subst hl
  simpa only [Bool.and_eq_true] using grow59s1

/-- All columns pass the tests. -/
theorem passed59 : ∀ c ∈ disc59, c.Passed base59 sysRows 51 path59 := by
  simp only [disc59, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨passed59c0, passed59c1, passed59c2, passed59c3, passed59c4, passed59c5, passed59c6,
     passed59c7, passed59c8, passed59c9, passed59c10, passed59c11, passed59c12, passed59c13,
     passed59c14, passed59c15, passed59c16, passed59c17, passed59c18, passed59c19, passed59c20,
     passed59c21, passed59c22, passed59c23, passed59c24, passed59c25⟩

/-- **The step over the disc**, from the errors `E` to the errors `E'`. -/
theorem discStep59 {Z : ℕ → ℂ → ℂ} {x : ℕ → ℝ} {E : List ℕ} (E' : List ℕ)
    (h : NearCols base59 51 disc59 Z x (pnt ⟨-1, 0⟩ 1) E)
    (hZ : SolvesOn base59 sysRows 51 path59 Z)
    (hE : stepErrs 1 156457458 1048576 26
      (disc59.map ComplexPanel.Column.dn) E E' = true) :
    NearCols base59 51 disc59 Z x (pnt ⟨1, 0⟩ 1) E' :=
  h.step (fn := 156457458) (fd := 1048576) (Y := 1000) E' hZ
    (by decide +kernel) grow59 passed59 hE

end QED.FourLoop.SetThree.Num.Final
