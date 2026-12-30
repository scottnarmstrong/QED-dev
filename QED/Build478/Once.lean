/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.PartB
public import QED.Build478.ZipSound

/-!
# The sector test from the stored labels and the equations
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FastB
open QED.Algebra.RatCert.Replay

/-- Checking each stored list once and each equation by group gives the sector test. -/
theorem acceptedOnce {F : ℕ → Factor} {t : ℕ → Template} {m : ℕ → MomentumChange}
    {q : ℕ → ZeroSector} {p : ℕ → PackParams} {G : ℕ} {T : ℕ → ℕ} {a b : ℕ}
    {R : List (List Relation)} {Q : List (List RelationSource)} {S : List (List StoredLabel)}
    (hp : ∀ g < G, checkParams (p g) = true)
    (hr : every relationSorted R = true)
    (hc : every (checkRelationShape a b p G) R = true)
    (hl : every (fun s => StoredLabel.rec (fun L _ _ => labelSorted L) s) S = true)
    (hs : every (checkStoredShape G T) S = true)
    (hz : every (storedOnce F p) S = true)
    (hg : ∀ g < G, every (equation p g) R = true)
    (hq : every (checkSource t m q) Q = true) : SectorTest F t m q p G T a b R Q S :=
  accepted hp hr hc hl hs
    (fun g h => both (hg g h)
      (transfer (f := storedOnce F p) (k := checkStoredInGroup F p g)
        (fun _ hx => all_groups hx g) hz)) hq

end QED.FourLoop.GroupV.Path.FastB
end
