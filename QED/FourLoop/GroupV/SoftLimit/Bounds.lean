/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.Deletion
public import QED.FourLoop.GroupV.SoftLimit.DressedLine
public import QED.FourLoop.GroupV.SoftLimit.Dual
public import QED.FourLoop.GroupV.SoftLimit.HalfBound
public import QED.FourLoop.GroupV.SoftLimit.Near
public import QED.FourLoop.GroupV.SoftLimit.SelfEnergy
public import QED.FourLoop.GroupV.SoftLimit.ShellEquations
public import QED.FourLoop.GroupV.SoftLimit.Transverse
public import QED.FourLoop.GroupV.SoftLimit.WardHalf

/-!
# The bounds of self-energies, lines and halves

The self-energies on a set of photons are bounded if the dressed lines on all smaller sets are, and
the dressed lines are bounded if the self-energies are. So both are bounded, by induction over the
sets of photons.

* `LineAlgebra.halfBounds_of_isOnShell`: this induction, and the bound of the halves.
* `GammaRep.halves_bounds`: the bounds for the gamma matrices of an even dimension: the size of the
  integrand of a reading, and the error when a soft crossing photon is deleted.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

section

variable {D : ℕ} [NeZero D] {𝔅 : Type} [NormedRing 𝔅] [NormedAlgebra ℂ 𝔅] [CompleteSpace 𝔅]

/-- **The bounds of self-energies, dressed lines and halves**, by induction over the set of
photons. -/
theorem LineAlgebra.halfBounds_of_isOnShell (T : LineAlgebra D 𝔅) (hT : T.IsRegular)
    (hs : T.IsOnShell) : (∀ B, T.HasSelfEnergyBounds B) ∧ (∀ B, T.HasDressedLineBounds B) ∧
      T.HasHalfBounds := by
  have key : ∀ B : Finset Photon, T.HasSelfEnergyBounds B ∧ T.HasDressedLineBounds B := by
    intro B
    induction B using Finset.strongInduction with
    | H B ih =>
      have hB : T.HasSelfEnergyBounds B := T.hasSelfEnergyBounds hT hs B fun U hU => (ih U hU).2
      refine ⟨hB, T.hasDressedLineBounds hT hs B fun U hU _ => ?_⟩
      rcases eq_or_ne U B with rfl | hUB
      · exact hB
      · exact (ih U (Finset.ssubset_iff_subset_ne.2 ⟨hU, hUB⟩)).1
  exact ⟨fun B => (key B).1, fun B => (key B).2, T.hasHalfBounds hT fun B => (key B).2⟩

end

section

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] [FiniteDimensional ℂ 𝔄]

/-- The bounds that hold for each direction `j` of the transfer. -/
private theorem GammaRep.bounds_at (hD : Even D) (R : GammaRep D 𝔄) (j : Fin D)
    (hj : j ≠ 0) : (R.dualLines j).HasHalfBounds ∧ R.HasSoftPhotonBound j := by
  have : CompleteSpace 𝔄 := FiniteDimensional.complete ℂ 𝔄
  have hs := (R.isOnShellAt hD).2 j hj
  obtain ⟨_, hG, hH⟩ := (R.dualLines j).halfBounds_of_isOnShell ((R.isRegular_lines hD).2 j hj)
    fun t ht u hu => (hs t ht u hu).1
  exact ⟨hH, R.hasSoftPhotonBound hD j hj (R.hasTransverseBound hD j hj hs hG)
    (R.hasWardIdentity hD j hj hs)⟩

/-- **The bounds for gamma matrices**: the self-energies, the size of the integrand of a reading,
and the error when a soft crossing photon is deleted. -/
theorem GammaRep.halves_bounds (hD : Even D) (h4 : 4 ≤ D) (R : GammaRep D 𝔄) :
    (∀ B, R.lines.HasSelfEnergyBounds B) ∧ R.HasIntegrandBound ∧ R.HasPhotonDeletion := by
  have : CompleteSpace 𝔄 := FiniteDimensional.complete ℂ 𝔄
  have : FiniteDimensional ℂ 𝔄ᵐᵒᵖ := inferInstance
  have h := fun j hj => R.bounds_at hD j hj
  have h' := fun j hj => R.opposite.bounds_at hD j hj
  exact ⟨(R.lines.halfBounds_of_isOnShell (R.isRegular_lines hD).1 (R.isOnShellAt hD).1).1,
    R.hasIntegrandBound hD h4 fun j hj => ⟨(h j hj).1, (h' j hj).1⟩,
    R.hasPhotonDeletion hD h4 fun j hj => ⟨(h j hj).1, (h' j hj).1, (h j hj).2, (h' j hj).2⟩⟩

end

end

end QED.FourLoop.GroupV.SoftLimit
