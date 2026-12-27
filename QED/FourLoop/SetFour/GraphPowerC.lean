/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphPower

/-!
# Power counting for the graphs of IV(c)

For one flavour on the loop, the graphs have five bases (`PowerCounting.Packed`) as soon as one of
the four lines of the loop, no matter which, decays with one power more. Without that they diverge
logarithmically (not proved here).
-/

@[expose] public section

open QED.PowerCounting

namespace QED.FourLoop.Ring

def basesC : Fin 8 → Fin 4 → Fin 5 → Fin 4 → Fin 12 :=
  let a := basesFour ![0, 1, 3] ![2, 8, 11] ![8, 9, 11]
  let b := basesFour ![0, 1, 2] ![3, 9, 11] ![8, 9, 11]
  let c := basesFour ![0, 1, 2] ![3, 8, 9] ![8, 9, 11]
  ![a, b, c, a, b, c, b, c]

theorem uses_basesC : ∀ a s, ∀ j : Fin (8 + 4), uses (basesC a s) j ≤
    (Fin.append (fun _ => 1) (fun _ => 4) : Fin (8 + 4) → ℕ) j +
      if j = (s.natAdd 4).castAdd 4 then 1 else 0 := by decide +kernel

theorem packed_chordC (i a s) : Packed (lineRow (chordC i a)) (decaysAt (chordC i a) 1 s) :=
  .of_detZ (basesC a s) (by revert i a s; decide +kernel) (uses_basesC a s)

def basesMassC (v : Fin 2) (s : Fin 4) : Fin 5 → Fin 3 → Fin 10 :=
  let n := ringPick ![3, 4, 5, 6] s
  ![![0, ![2, 1] v, n 0], ![![1, 2] v, ![7, 8] v, n 1], ![n 2, 7, 8], ![n 3, 7, 8], ![n 4, 7, 8]]

theorem packed_massC (i v s) : Packed (lineRow (massC i v)) (decaysAt (massC i v) 1 s) :=
  .of_detZ (basesMassC v s) (by revert i v s; decide +kernel) (by revert i v s; decide +kernel)

def basesPlainC (s : Fin 4) : Fin 5 → Fin 3 → Fin 9 :=
  let n := ringPick ![2, 3, 4, 5] s
  ![![0, 1, n 0], ![n 1, 6, 7], ![n 2, 6, 7], ![n 3, 6, 7], ![n 4, 6, 7]]

/-- This also covers a scalar denominator more on the open line. -/
theorem packed_plainC (i s) : Packed (lineRow (plain i)) (decaysAt (plain i) 1 s) :=
  .of_detZ (basesPlainC s) (by revert i s; decide +kernel) (by revert i s; decide +kernel)

end QED.FourLoop.Ring

end
