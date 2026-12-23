/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEEnumReps
public import QED.ThreeLoopE.SetETraceKinematics

/-!
# The diagram numbering agrees with the trace side

`QED.ChainProof.SetEEnum.seTracePhotonOrder_seChord`: photon `c` of `seDiag f j` joins the two
vertices that carry the tag `c` in `QED.ThreeLoopE.SetETrace.seTracePhotonOrder f`, both numbered in
incoming-to-outgoing order.
-/

public section

namespace QED.ChainProof.SetEEnum

/-- **The chords of family `f` are the photon tags of the trace side.** -/
theorem seTracePhotonOrder_seChord : ∀ (f : Fin 10) (c : Fin 3) (i : Fin 6),
    QED.ThreeLoopE.SetETrace.seTracePhotonOrder f i = c ↔
      i = (seChord f c).1 ∨ i = (seChord f c).2 := by
  decide

end QED.ChainProof.SetEEnum

end
