/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D1.Data
public import QED.FourLoop.SetThree.Num.Disc.D1.Path
public import QED.FourLoop.SetThree.Num.Disc.D1.Grow1
public import QED.FourLoop.SetThree.Num.Disc.D1.Grow2
public import QED.FourLoop.SetThree.Num.Disc.D1.Grow3
public import QED.FourLoop.SetThree.Num.Disc.D1.Pass1
public import QED.FourLoop.SetThree.Num.Disc.D1.Pass2
public import QED.FourLoop.SetThree.Num.Disc.D1.Pass3
public import QED.FourLoop.SetThree.Num.Disc.D1.Pass4
public import QED.FourLoop.SetThree.Num.Disc.D1.Pass5
public import QED.FourLoop.SetThree.Num.Disc.D1.Pass6

/-!
# The step over the disc around `T = 1`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The growth on the path. -/
theorem grow1 : ∀ l ∈ path1,
    l.side = true ∧ growTest base1 sysRows 50 1000 l = true := by
  intro l hl
  simp only [path1, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · simpa only [Bool.and_eq_true] using grow1s1
  · simpa only [Bool.and_eq_true] using grow1s2
  · simpa only [Bool.and_eq_true] using grow1s3

/-- All columns pass the tests. -/
theorem passed1 : ∀ c ∈ disc1, c.Passed base1 sysRows 50 path1 := by
  simp only [disc1, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨passed1c0, passed1c1, passed1c2, passed1c3, passed1c4, passed1c5, passed1c6, passed1c7,
     passed1c8, passed1c9, passed1c10, passed1c11, passed1c12, passed1c13, passed1c14,
     passed1c15, passed1c16, passed1c17, passed1c18, passed1c19, passed1c20, passed1c21,
     passed1c22, passed1c23, passed1c24, passed1c25⟩

/-- **The step over the disc**, from the errors `E` to the errors `E'`. -/
theorem discStep1 {Z : ℕ → ℂ → ℂ} {x : ℕ → ℝ} {E : List ℕ} (E' : List ℕ)
    (h : NearCols base1 50 disc1 Z x (pnt ⟨1, 0⟩ 1) E)
    (hZ : SolvesOn base1 sysRows 50 path1 Z)
    (hE : stepErrs 3 312023896198 1048576 26
      (disc1.map ComplexPanel.Column.dn) E E' = true) :
    NearCols base1 50 disc1 Z x (pnt ⟨-1, 0⟩ 1) E' :=
  h.step (fn := 312023896198) (fd := 1048576) (Y := 1000) E' hZ
    (by decide +kernel) grow1 passed1 hE

end QED.FourLoop.SetThree.Num.Final
