-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.IsOpenLineOnly
public import QED.Frozen.ThreeLoop.IsSetA
public import QED.Frozen.ThreeLoop.IsSetC
public import QED.Frozen.ThreeLoop.IsSetD
public import QED.Frozen.VPChain.IsVPChain
public import QED.Provider.ThreeLoop.IsOpenLineOnlyDisjoint

@[expose] public section

open QED.WickModel (Contraction)

namespace QED.ThreeLoop

/-- (ME₂) **Set (e) against sets (a)–(d)** (meaning theorem): no contraction is both in (Se₁) and
in (A₁), in a two-insertion chain (C₁), or in (Sd₁), each of which has a closed fermion loop or a
`photonCt` vertex. With (Sc₃), at any grading, the common contractions are exactly those of (Se₁)
with a single counterterm vertex, of level `1` (the third clause of (Sc₃)): the graphs that (HS₆)
evaluates at the vacuum-polarization share (Sc₂) and (HE₆) at the level-`1` remainder (Se₂′). No
order hypothesis is needed. -/
theorem isOpenLineOnly_disjoint {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
    (g : Graded.Grading κ) :
    ¬ (IsOpenLineOnly C ∧ IsSetA C) ∧ ¬ (IsOpenLineOnly C ∧ VPChain.IsVPChain 2 C) ∧
      ¬ (IsOpenLineOnly C ∧ IsSetD C) ∧
      (IsOpenLineOnly C ∧ IsSetC C g ↔ IsOpenLineOnly C ∧
        ∃ t₀ : Graded.CtVertex κ, g t₀ = 1 ∧ ∀ t : Graded.CtVertex κ, t = t₀) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.ThreeLoop.isOpenLineOnly_disjoint
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.ThreeLoop

end
-- FROZEN_ANCHOR_SUFFIX_END
