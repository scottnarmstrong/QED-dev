/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8I3Sector

/-!
# Leaf exponents for the two I₃ labels

On the physical dimension line each exponent is `A - B ε`, where
`A` is the exponent at dimension four and `B` is the coefficient of
half the dimension. The same splitting trees apply to the dotted label.
-/

@[expose] public section

open QED.DimReg.Sector QED.DimReg.LineCont

namespace QED.DimReg.ThreeLoop

/-- The leaf exponent at unit powers and dimension four. -/
def i3FormBase (f : AffForm) : ℤ :=
  f.1 + ((List.finRange 6).map fun i => f.2.1.getD i.val 0).sum + 2 * f.2.2

/-- The real-part bounds on a leaf form for the unit and dotted cases. -/
def i3PhysicalFormOk (f : AffForm) : Bool :=
  decide (0 ≤ i3FormBase f ∧ (i3FormBase f = 0 → f.2.2 < 0) ∧
    -4 ≤ f.2.2 ∧ f.2.2 ≤ 4 ∧ 1 ≤ i3FormBase f + f.2.1.getD 5 0)

def i3CheckPhysicalBox (b : ℕ) : Bool :=
  let fl := bitsOf 6 b
  ((i3TreeAt b).paths).all fun p =>
    (leafForms i3ActiveDeg fl p (NPoly.minE ((i3BoxPoly fl).pull p))).all i3PhysicalFormOk

private theorem i3PhysicalChecks0 :
    (List.range' 0 8).all i3CheckPhysicalBox = true := by
  decide +kernel

private theorem i3PhysicalChecks8 :
    (List.range' 8 8).all i3CheckPhysicalBox = true := by
  decide +kernel

private theorem i3PhysicalChecks16 :
    (List.range' 16 8).all i3CheckPhysicalBox = true := by
  decide +kernel

private theorem i3PhysicalChecks24 :
    (List.range' 24 8).all i3CheckPhysicalBox = true := by
  decide +kernel

private theorem i3PhysicalChecks32 :
    (List.range' 32 8).all i3CheckPhysicalBox = true := by
  decide +kernel

private theorem i3PhysicalChecks40 :
    (List.range' 40 8).all i3CheckPhysicalBox = true := by
  decide +kernel

private theorem i3PhysicalChecks48 :
    (List.range' 48 8).all i3CheckPhysicalBox = true := by
  decide +kernel

private theorem i3PhysicalChecks56 :
    (List.range' 56 7).all i3CheckPhysicalBox = true := by
  decide +kernel

private theorem i3PhysicalChecks63 :
    (List.range' 63 1).all i3CheckPhysicalBox = true := by
  decide +kernel

theorem i3AllPhysicalChecks (b : ℕ) (hb : b < 64) :
    i3CheckPhysicalBox b = true := by
  have h (a n : ℕ) (hc : (List.range' a n).all i3CheckPhysicalBox = true)
      (ha : a ≤ b) (hb' : b < a + n) : i3CheckPhysicalBox b = true :=
    List.all_eq_true.mp hc b (List.mem_range'_1.2 ⟨ha, hb'⟩)
  by_cases h0 : b < 8
  · exact h 0 8 i3PhysicalChecks0 (by omega) (by omega)
  by_cases h8 : b < 16
  · exact h 8 8 i3PhysicalChecks8 (by omega) (by omega)
  by_cases h16 : b < 24
  · exact h 16 8 i3PhysicalChecks16 (by omega) (by omega)
  by_cases h24 : b < 32
  · exact h 24 8 i3PhysicalChecks24 (by omega) (by omega)
  by_cases h32 : b < 40
  · exact h 32 8 i3PhysicalChecks32 (by omega) (by omega)
  by_cases h40 : b < 48
  · exact h 40 8 i3PhysicalChecks40 (by omega) (by omega)
  by_cases h48 : b < 56
  · exact h 48 8 i3PhysicalChecks48 (by omega) (by omega)
  by_cases h56 : b < 63
  · exact h 56 7 i3PhysicalChecks56 (by omega) (by omega)
  exact h 63 1 i3PhysicalChecks63 (by omega) hb

end QED.DimReg.ThreeLoop
