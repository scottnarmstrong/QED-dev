/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceCheckDefs
public import QED.ThreeLoopE.SetETraceNumerator

/-!
# The words of the set (e) trace

The projected numerator of insertion `j` is a combination of traces of words with contracted
indices. The letters `20`, `21`, `22` are the photon vertices, `23` is the external vertex, and
`24` is the index of the transfer derivative. The letter `9` is the slash of the rest momentum, so
that `19` is the rest spin sum.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetETrace.Check

/-- The number of the momentum in electron slot `i`. -/
def slotNum (fam : Fin 10) (j : Fin 5) (i : Fin 6) : ℕ :=
  (seTraceSegmentOrder fam (seTraceSlot j i)).val

/-- The letter of vertex `i` of the open line. -/
def vertNum (fam : Fin 10) (j : Fin 5) (i : Fin 7) : ℕ :=
  if i.val = j.val + 1 then 23 else
    let v : Fin 6 :=
      if h : i.val < j.val + 1 then ⟨i.val, by omega⟩ else ⟨i.val - 1, by omega⟩
    20 + (seTracePhotonOrder fam v).val

/-- The open line, with the letters `P` in the electron slots. -/
def lineWord (fam : Fin 10) (j : Fin 5) (P : Fin 6 → ℕ) : List ℕ :=
  [vertNum fam j 6, P 5, vertNum fam j 5, P 4, vertNum fam j 4, P 3, vertNum fam j 3,
    P 2, vertNum fam j 2, P 1, vertNum fam j 1, P 0, vertNum fam j 0]

/-- The open line with a unit numerator in each slot. -/
def lineU (fam : Fin 10) (j : Fin 5) : List ℕ := lineWord fam j fun i => 10 + slotNum fam j i

/-- The open line with a gamma matrix in slot `i`. -/
def lineG (fam : Fin 10) (j : Fin 5) (i : Fin 6) : List ℕ :=
  lineWord fam j fun l => if l = i then 24 else 10 + slotNum fam j l

/-- The words with the index of the transfer derivative. -/
def jobA (fam : Fin 10) (j : Fin 5) : Job :=
  ([24, 23, 20, 21, 22],
    ([0, 1, 2, 3, 4, 5] : List (Fin 6)).flatMap (fun i =>
      let s : ℤ := if i.val ≤ j.val then 1 else -1
      [(-s, [19, 23, 24, 19] ++ lineG fam j i), (s, [19, 24, 23, 19] ++ lineG fam j i)]) ++
    [(1, [19, 23, 24, 24] ++ lineU fam j), (-1, [19, 24, 23, 24] ++ lineU fam j),
      (-1, [24, 23, 24, 19] ++ lineU fam j), (1, [24, 24, 23, 19] ++ lineU fam j)])

/-- The other words with the denominator of the undifferentiated line. -/
def jobB (fam : Fin 10) (j : Fin 5) : Job :=
  ([23, 20, 21, 22],
    [(1, [19, 23, 9, 9] ++ lineU fam j), (-1, [19, 9, 23, 9] ++ lineU fam j),
      (-1, [9, 23, 9, 19] ++ lineU fam j), (1, [9, 9, 23, 19] ++ lineU fam j),
      (18, [19, 23, 19] ++ lineU fam j)])

/-- The words in which segment `s` has an additional denominator. -/
def jobS (fam : Fin 10) (j s : Fin 5) : Job :=
  let v := (seTraceSegmentOrder fam s).val
  let c : ℤ := if s.val < j.val then 2 else if s.val = j.val then 0 else -2
  ([23, 20, 21, 22],
    [(-c, [19, 23, v, 19] ++ lineU fam j), (c, [19, v, 23, 19] ++ lineU fam j)])

end QED.ThreeLoopE.SetETrace.Check
