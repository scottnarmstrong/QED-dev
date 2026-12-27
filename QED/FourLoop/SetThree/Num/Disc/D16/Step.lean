/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D16.Data
public import QED.FourLoop.SetThree.Num.Disc.D16.Path
public import QED.FourLoop.SetThree.Num.Disc.D16.Grow1
public import QED.FourLoop.SetThree.Num.Disc.D16.Grow2
public import QED.FourLoop.SetThree.Num.Disc.D16.Grow3
public import QED.FourLoop.SetThree.Num.Disc.D16.Pass1
public import QED.FourLoop.SetThree.Num.Disc.D16.Pass2
public import QED.FourLoop.SetThree.Num.Disc.D16.Pass3
public import QED.FourLoop.SetThree.Num.Disc.D16.Pass4
public import QED.FourLoop.SetThree.Num.Disc.D16.Pass5
public import QED.FourLoop.SetThree.Num.Disc.D16.Pass6

/-!
# The step over the disc around `T = 16`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The growth on the path. -/
theorem grow16 : ∀ l ∈ path16,
    l.side = true ∧ growTest base16 sysRows 51 1000 l = true := by
  intro l hl
  simp only [path16, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · simpa only [Bool.and_eq_true] using grow16s1
  · simpa only [Bool.and_eq_true] using grow16s2
  · simpa only [Bool.and_eq_true] using grow16s3

/-- All columns pass the tests. -/
theorem passed16 : ∀ c ∈ disc16, c.Passed base16 sysRows 51 path16 := by
  simp only [disc16, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨passed16c0, passed16c1, passed16c2, passed16c3, passed16c4, passed16c5, passed16c6,
     passed16c7, passed16c8, passed16c9, passed16c10, passed16c11, passed16c12, passed16c13,
     passed16c14, passed16c15, passed16c16, passed16c17, passed16c18, passed16c19, passed16c20,
     passed16c21, passed16c22, passed16c23, passed16c24, passed16c25⟩

/-- **The step over the disc**, from the errors `E` to the errors `E'`. -/
theorem discStep16 {Z : ℕ → ℂ → ℂ} {x : ℕ → ℝ} {E : List ℕ} (E' : List ℕ)
    (h : NearCols base16 51 disc16 Z x (pnt ⟨-1, 0⟩ 1) E)
    (hZ : SolvesOn base16 sysRows 51 path16 Z)
    (hE : stepErrs 3 5033846669590237 1048576 26
      (disc16.map ComplexPanel.Column.dn) E E' = true) :
    NearCols base16 51 disc16 Z x (pnt ⟨1, 0⟩ 1) E' :=
  h.step (fn := 5033846669590237) (fd := 1048576) (Y := 1000) E' hZ
    (by decide +kernel) grow16 passed16 hE

end QED.FourLoop.SetThree.Num.Final
