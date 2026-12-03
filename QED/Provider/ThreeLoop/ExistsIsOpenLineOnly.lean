/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.IsOpenLineOnly
public import QED.Frozen.WickModel.IsOnePI
public import QED.Frozen.TwoLoop.LoopCount

import QED.ChainProof.SetDLinkReps
import QED.TwoLoop.EnumerationDecide
/-!
# Provider for `QED.ThreeLoop.exists_isOpenLineOnly`

Proves (ME₁) by kernel evaluation of the triple ladder.
The export uses the binder convention of decision D-13.
Until the frozen anchor is sealed, this module is quarantined: only the frozen anchor file may
import it (`scripts/check_frozen_anchors.py`). It must never import the frozen anchor.
-/

public section

namespace QED.Provider.ThreeLoop

open QED.WickModel QED.TwoLoop.Enumeration QED.ChainProof.SetCLink
open QED.ChainProof.SetDLink (fvSD psSD)
open scoped QED.TwoLoop.Enumeration

private def sigmaSetELadder : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex (gauges 7)) :=
  mkSigma [fvSD 0, fvSD 1, fvSD 2, fvSD 3, fvSD 4, fvSD 5, fvSD 6] []

private def tauSetELadder : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot (gauges 7)) :=
  mkTau (psSD 3) [(psSD 0, psSD 6), (psSD 1, psSD 5), (psSD 2, psSD 4)]

private def setELadder : Contraction 1 1 (gauges 7) :=
  ⟨(sigmaSetELadder, tauSetELadder), by decide +kernel⟩

private theorem setELadder_onLine :
    ∀ t : Fin 7, (sigmaSetELadder ^ (t.val + 1)) (.inl 0) = .inr (fvSD t) := by
  decide +kernel

/-- (ME₁) The all-gauge triple ladder is 1PI and has three loops on a single fermion line. -/
theorem exists_isOpenLineOnly :
    ∃ C : Contraction 1 1 (fun _ : Fin 7 => Wick.VertexKind.gauge),
      IsOnePI C ∧ QED.ThreeLoop.IsOpenLineOnly C ∧ loopCount C = 3 := by
  refine ⟨setELadder, by decide +kernel, ?_, ?_⟩
  · intro t
    refine ⟨fvSD t, rfl, ⟨(t.val + 1 : ℕ), ?_⟩⟩
    rw [zpow_natCast]
    exact setELadder_onLine t
  · rw [loopCount_eq_card]
    decide +kernel

end QED.Provider.ThreeLoop

end
