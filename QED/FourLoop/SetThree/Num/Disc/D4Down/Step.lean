/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D4.Data
public import QED.FourLoop.SetThree.Num.Disc.D4Down.Path
public import QED.FourLoop.SetThree.Num.Disc.D4Down.Grow1
public import QED.FourLoop.SetThree.Num.Disc.D4Down.Grow2
public import QED.FourLoop.SetThree.Num.Disc.D4Down.Pass1
public import QED.FourLoop.SetThree.Num.Disc.D4Down.Pass2
public import QED.FourLoop.SetThree.Num.Disc.D4Down.Pass3
public import QED.FourLoop.SetThree.Num.Disc.D4Down.Pass4
public import QED.FourLoop.SetThree.Num.Disc.D4Down.Pass5
public import QED.FourLoop.SetThree.Num.Disc.D4Down.Pass6

/-!
# The step over the disc around `T = 4`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The growth on the path. -/
theorem grow4Down : ∀ l ∈ path4Down,
    l.side = true ∧ growTest base4Down sysRows 50 1000 l = true := by
  intro l hl
  simp only [path4Down, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · simpa only [Bool.and_eq_true] using grow4Downs1
  · simpa only [Bool.and_eq_true] using grow4Downs2

/-- The residuals of the columns on the path. -/
def dn4Down : List ℕ :=
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 6, 6, 0x3e, 0x3f, 0x3e, 0x3e, 0x3f, 1,
   0x104]

theorem solves4Down : List.Forall₂ (fun c (d : ℕ) => Solves' base4Down sysRows 50 path4Down
    (base4Down.col c).fnC (base4Down.col c).derC d) disc4 dn4Down :=
  .cons solves4Downc0 <| .cons solves4Downc1 <| .cons solves4Downc2 <|
  .cons solves4Downc3 <| .cons solves4Downc4 <| .cons solves4Downc5 <|
  .cons solves4Downc6 <| .cons solves4Downc7 <| .cons solves4Downc8 <|
  .cons solves4Downc9 <| .cons solves4Downc10 <| .cons solves4Downc11 <|
  .cons solves4Downc12 <| .cons solves4Downc13 <| .cons solves4Downc14 <|
  .cons solves4Downc15 <| .cons solves4Downc16 <| .cons solves4Downc17 <|
  .cons solves4Downc18 <| .cons solves4Downc19 <| .cons solves4Downc20 <|
  .cons solves4Downc21 <| .cons solves4Downc22 <| .cons solves4Downc23 <|
  .cons solves4Downc24 <| .cons solves4Downc25 <| .nil

/-- **The step from `4` down**, from the errors `E` to the errors `E'`. -/
theorem discStep4Down {Z : ℕ → ℂ → ℂ} {x : ℕ → ℝ} {E : List ℕ} (E' : List ℕ)
    (h : NearCols base4Down 50 disc4 Z x (pnt ⟨-1, 0⟩ 4) E)
    (hZ : SolvesOn base4Down sysRows 50 path4Down Z)
    (hE : stepErrs 2 82649757 1048576 26 dn4Down E E' = true) :
    NearCols base4Down 50 disc4 Z x (pnt ⟨-1, 0⟩ 1) E' :=
  h.step_of_solves (fn := 82649757) (fd := 1048576) (Y := 1000) dn4Down E' hZ
    (by decide +kernel) grow4Down (solves_of_forall₂ solves4Down) hE

end QED.FourLoop.SetThree.Num.Final
