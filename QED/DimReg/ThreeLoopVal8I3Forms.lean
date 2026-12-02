/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8I3FormData

/-!
# Leaf bounds for the two I₃ labels
-/

public section

open QED.DimReg.Sector

namespace QED.DimReg.ThreeLoop

/-- The leaf bounds on the physical dimension line. -/
theorem i3PhysicalForm_check (T : Finset (Fin 6)) (ps : List (Fin 6 × Fin 6))
    (hps : ps ∈ (i3ActiveSector.tree T).paths) (k : Fin 6) :
    i3PhysicalFormOk
      (leafForm i3ActiveDeg (flagsOf T) ps (i3ActiveSector.leafMin T ps) k) = true := by
  have h := i3AllPhysicalChecks _ (i3FlagIdx_lt T)
  unfold i3CheckPhysicalBox at h
  dsimp only at h
  rw [i3Bits_flags, i3BoxPoly_eq, flagSet_flagsOf] at h
  simp only [i3ActiveSector] at hps
  have h' := List.all_eq_true.mp h ps hps
  unfold leafForms at h'
  rw [LPSectorData.leafMin]
  simp only [i3ActiveSector]
  exact List.all_eq_true.mp h' _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)

end QED.DimReg.ThreeLoop
