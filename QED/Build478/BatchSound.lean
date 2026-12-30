/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.BatchTest
public import QED.FourLoop.GroupV.Path.SectorSound

/-!
# The stored values from checked parts

The mask test is equivalent to looking in the list. The checked parts, modular
elimination and links therefore imply the ordinary sector result.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FastB
open QED.Algebra.RatCert.Replay

/-- Looking up a bit of the mask tests membership of a group. -/
theorem present_eq (l : GroupList) (g : ℕ) :
    present (listedGroups l) g = isListedGroup g l := by
  rw [isListedGroup_eq]
  apply Bool.eq_iff_iff.2
  simp [present, Nat.testBit]

/-- The mask equation is the original equation test in a group. -/
theorem equation_eq (p : ℕ → PackParams) (g : ℕ) :
    equation p g = checkRelationFast p g := by
  funext r
  cases r
  simp only [equation, checkRelationFast, present_eq]

/-- The shape and source tests with the grouped equations give the sector test. -/
theorem accepted {F : ℕ → Factor} {t : ℕ → Template} {m : ℕ → MomentumChange}
    {q : ℕ → ZeroSector} {p : ℕ → PackParams} {G : ℕ} {T : ℕ → ℕ} {a b : ℕ}
    {R : List (List Relation)} {Q : List (List RelationSource)} {S : List (List StoredLabel)}
    (hp : ∀ g < G, checkParams (p g) = true)
    (hr : every relationSorted R = true)
    (hc : every (checkRelationShape a b p G) R = true)
    (hl : every (fun s => StoredLabel.rec (fun L _ _ => labelSorted L) s) S = true)
    (hs : every (checkStoredShape G T) S = true)
    (hg : ∀ g < G, lazyAnd (every (equation p g) R)
      (every (checkStoredInGroup F p g) S) = true)
    (hq : every (checkSource t m q) Q = true) : SectorTest F t m q p G T a b R Q S where
  params := hp
  shape := both hr hc
  stored := both hl hs
  groups g h := by rw [← equation_eq]; exact hg g h
  sources := hq

end QED.FourLoop.GroupV.Path.FastB

end
