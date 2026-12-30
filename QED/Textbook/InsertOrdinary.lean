/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertOrdinarySum
public import QED.Textbook.InsertLineDensity

/-!
# Ordinary insertion at zero photon momentum
-/

@[expose] public section

open scoped Classical

namespace QED.Textbook.Insertion

/-- The ordinary photon insertion identity at zero transfer holds at any
charge order and for any external fermion and photon multiplicities in the
pole-clearing region. -/
theorem ordinary_insertion {F : Type} [Fintype F] [DecidableEq F] {nf na : ℕ} :
    OrdinaryInsertion (F := F) (nf := nf) (na := na) := by
  apply ordinary_insertion_of_density
  intro N κ P Φ D C g po pi q a b μ ν f hc he hm hclear
  exact ordinary_density_correspondence P Φ D C g po pi q a b μ ν f hc he hm hclear

end QED.Textbook.Insertion

end
