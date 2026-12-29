/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.MeanFun
public import QED.Algebra.RatCert.StoredFast

/-!
# What the tests of a sector say

`SectorTest` collects the tests for the data of one sector: the parameters of the groups of columns,
the relations and the stored labels in every group, and the meaning of the relations. Each file with
data of sectors proves this structure for its sectors.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open QED.Algebra.RatCert.Replay

/-- **The tests of a sector.** `F` are the factors of the denominators, `t`, `m` and `z` are the
relations of integration by parts, the changes of the loop momenta and the zero sectors, `p g` are
the parameters of the group `g` of columns, `T g` its lanes, and `a`, `b` bound the powers of `z`
and of `d - 4` in the coefficients. The relations are `R`, their meanings `Q`, and the stored labels
`S`. -/
structure SectorTest (F : Nat → Factor) (t : Nat → Template) (m : Nat → MomentumChange)
    (z : Nat → ZeroSector) (p : Nat → PackParams) (G : Nat) (T : Nat → Nat) (a b : Nat)
    (R : List (List Relation)) (Q : List (List RelationSource)) (S : List (List StoredLabel)) :
    Prop where
  /-- The parameters are admissible. -/
  params : ∀ g < G, checkParams (p g) = true
  /-- The relations without large numbers. -/
  shape : lazyAnd (every relationSorted R) (every (checkRelationShape a b p G) R) = true
  /-- The stored labels without large numbers. -/
  stored : lazyAnd (every (fun s => StoredLabel.rec (fun L _ _ => labelSorted L) s) S)
    (every (checkStoredShape G T) S) = true
  /-- The relations and the stored labels in each group. -/
  groups : ∀ g < G, lazyAnd (every (checkRelationFast p g) R)
    (every (checkStoredInGroup F p g) S) = true
  /-- Each relation is a multiple of a relation of integration by parts, after changes of the loop
  momenta. -/
  sources : every (checkSource t m z) Q = true

/-- A test for the numbers below `n + 1`. -/
theorem forall_lt_step {n : Nat} {f : Nat → Bool} (h : ∀ g < n, f g = true) (h' : f n = true) :
    ∀ g < n + 1, f g = true := fun g hg =>
  (Nat.lt_succ_iff_lt_or_eq.1 hg).elim (h g) fun e => e ▸ h'

/-- A test for the numbers below zero. -/
theorem forall_lt_zero (f : Nat → Bool) : ∀ g < 0, f g = true := fun g hg => absurd hg g.not_lt_zero

end QED.FourLoop.GroupV.Path

end
