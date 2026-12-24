/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEPCFam
public import QED.ThreeLoopE.SetEF3aSharpDefs

/-!
# The integer data of f3a

`aFam` is the integer data of the eight terms of `aSharp` for the checks of `SetEPCFam.lean`:
lines, damped lines, blocks and the thirteen degree bounds `aFacts` of the numerator. `aCls` are
the classes of lines with the same loop momentum.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3a

open SetEPC

/-! ### Degree bounds -/

/-- The unit matrix. -/
def aOne : Fin 3 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- New loop momenta with last direction `k₂ - k₃`. -/
def aDir23 : Fin 3 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 1], ![0, 0, -1]]

/-- New loop momenta with last direction `k₁ - k₂`. -/
def aDir12 : Fin 3 → Fin 3 → ℤ := ![![1, 0, 1], ![0, 0, -1], ![0, 1, 0]]

/-- **The degree bounds of the numerator of f3a.** The upper bounds are along `k₃`, `k₁`, `k₂`,
`k₂ - k₃`, `k₁ - k₂` and for the two-loop blocks `P`, `Q`; the lower bounds are at `k₁ = 0`,
`k₂ = 0`, `k₃ = 0`, `k₁ = k₂ = 0`, `k₂ = k₃ = 0` and at small loop momenta. -/
def aFacts : List PFact :=
  [⟨aOne, ![0, 0, 1], true, 6⟩, ⟨aOne, ![1, 0, 0], true, 6⟩, ⟨aOne, ![0, 1, 0], true, 9⟩,
    ⟨aDir23, ![0, 0, 1], true, 11⟩, ⟨aDir12, ![0, 0, 1], true, 11⟩,
    ⟨aOne, ![0, 1, 1], true, 12⟩, ⟨aOne, ![1, 1, 0], true, 12⟩, ⟨aOne, ![1, 0, 0], false, 1⟩,
    ⟨aOne, ![0, 1, 0], false, 1⟩, ⟨aOne, ![0, 0, 1], false, 1⟩, ⟨aOne, ![1, 1, 0], false, 3⟩,
    ⟨aOne, ![0, 1, 1], false, 3⟩, ⟨aOne, ![1, 1, 1], false, 5⟩]

/-- The powers to which the labels are lifted, as a list for the kernel checks. -/
def aNuLs : List ℤ := [1, 1, 1, 2, 2, 2, 2, 2, 0]

/-! ### Terms and blocks -/

/-- The blocks of f3a. -/
inductive ABlk
  | a | b | p | q
  deriving DecidableEq

/-- The damped lines. -/
def aDm : AForest → Fin 9 → Bool
  | .one => fun _ => false
  | .a => ![false, false, true, false, false, false, false, false, false]
  | .b => ![true, false, false, false, false, false, false, false, false]
  | .p | .pa => ![false, true, true, false, false, false, false, false, false]
  | .q | .qb => ![true, true, false, false, false, false, false, false, false]
  | .ab => ![true, false, true, false, false, false, false, false, false]

/-- The loop momenta and the degree of a block. -/
def aBlk : ABlk → PBlk
  | .a => ⟨![false, false, true], 3⟩
  | .b => ⟨![true, false, false], 3⟩
  | .p => ⟨![false, true, true], 6⟩
  | .q => ⟨![true, true, false], 6⟩

/-- The blocks of a forest element. -/
def aTX : AForest → List PBlk
  | .one => []
  | .a => [aBlk .a]
  | .b => [aBlk .b]
  | .p => [aBlk .p]
  | .q => [aBlk .q]
  | .ab => [aBlk .a, aBlk .b]
  | .pa => [aBlk .a, aBlk .p]
  | .qb => [aBlk .b, aBlk .q]

/-- The forest element with one more block. The pairs that do not occur have a dummy value. -/
def aJoin : AForest → ABlk → AForest
  | .one, .a => .a
  | .one, .b => .b
  | .one, .p => .p
  | .one, .q => .q
  | .a, .b | .b, .a => .ab
  | .a, .p | .p, .a => .pa
  | .b, .q | .q, .b => .qb
  | x, _ => x

/-- **The integer data of f3a.** -/
def aFam : PFam AForest ABlk where
  ν := aNu
  facts := aFacts
  n := 6
  line x := ⟨pRow (aLineX x), aExtX x, aDm x⟩
  tops := aTX
  blk := aBlk
  join := aJoin

/-- The classes of lines with the same loop momentum. -/
def aCls : List (List (Fin 8)) := [[0, 3], [1, 5], [2, 7], [4], [6]]

end QED.ThreeLoopE.SetEF3a
