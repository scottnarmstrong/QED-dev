/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCLinkReps
public import QED.Frozen.ThreeLoop.IsSetD
import QED.TwoLoop.EnumerationDecide

/-!
# The six set (d) representatives

The open fermion line is numbered from the external `Ψ(x)`, and the closed fermion cycle
starts at vertex `3`, which carries the external photon. The other three loop vertices
are paired with the open line in the six possible orders of (Sd₁).
-/

public section

namespace QED.ChainProof.SetDLink

open QED.WickModel QED.TwoLoop.Enumeration QED.ChainProof.SetCLink

/-- Fermion vertex of the all-gauge contraction. -/
@[expose] def fvSD (t : Fin 7) : Wick.FermionVertex (gauges 7) :=
  ⟨t, fun h => Wick.VertexKind.noConfusion h⟩

/-- Photon slot of the all-gauge contraction. -/
@[expose] def psSD (t : Fin 7) : Wick.PhotonSlot (gauges 7) :=
  ⟨t, ⟨0, Nat.one_pos⟩⟩

/-- The loop partners of the three open vertices, in open-line order. -/
@[expose] def partnersSD (i : Fin 6) : Fin 3 → Fin 7 :=
  (![![4, 5, 6], ![4, 6, 5], ![5, 4, 6], ![5, 6, 4], ![6, 4, 5], ![6, 5, 4]] :
    Fin 6 → Fin 3 → Fin 7) i

/-- The common fermion pairing. -/
@[expose] def sigmaSD : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex (gauges 7)) :=
  mkSigma [fvSD 0, fvSD 1, fvSD 2] [fvSD 3, fvSD 4, fvSD 5, fvSD 6]

/-- The photon pairing for a given ordering of the three internal photons. -/
@[expose] def tauSD (i : Fin 6) : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot (gauges 7)) :=
  mkTau (psSD 3) [(psSD 0, psSD (partnersSD i 0)), (psSD 1, psSD (partnersSD i 1)),
    (psSD 2, psSD (partnersSD i 2))]

theorem tauSD_invol : ∀ (i : Fin 6) x,
    tauSD i (tauSD i x) = x ∧ tauSD i x ≠ x := by decide +kernel

/-- The six all-gauge set (d) contractions. -/
@[expose] def repSD (i : Fin 6) : Contraction 1 1 (gauges 7) :=
  ⟨(sigmaSD, tauSD i), tauSD_invol i⟩

theorem repSD_isOnePI (i : Fin 6) : IsOnePI (repSD i) := by
  revert i
  decide +kernel

theorem repSD_isSetD (i : Fin 6) : QED.ThreeLoop.IsSetD (repSD i) := by
  refine ⟨fun _ => rfl, fvSD 0, fvSD 1, fvSD 2, fvSD 3, psSD 0, psSD 1, psSD 2, psSD 3,
    psSD (partnersSD i 0), psSD (partnersSD i 1), psSD (partnersSD i 2), ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, ?_, rfl, rfl, rfl, ?_, ?_, ?_,
    fvSD (partnersSD i 0), fvSD (partnersSD i 1), fvSD (partnersSD i 2), rfl, rfl, rfl,
    ?_, ?_, ?_⟩ <;> (revert i; decide +kernel)

theorem repSD_loopCount (i : Fin 6) : loopCount (repSD i) = 3 := by
  rw [loopCount_eq_card]
  revert i
  decide +kernel

/-- (MD₁) A 1PI three-loop set (d) contraction exists. -/
theorem exists_isSetD :
    ∃ C : Contraction 1 1 (fun _ : Fin 7 => Wick.VertexKind.gauge),
      IsOnePI C ∧ QED.ThreeLoop.IsSetD C ∧ loopCount C = 3 :=
  ⟨repSD 0, repSD_isOnePI 0, repSD_isSetD 0, repSD_loopCount 0⟩

end QED.ChainProof.SetDLink

end
