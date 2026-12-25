/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblTraceFinal
import QED.TotalProof.LblTraceSlot0
import QED.TotalProof.LblTraceSlot1
import QED.TotalProof.LblTraceSlot2
import QED.TotalProof.LblTraceSlot3
import QED.TotalProof.LblTraceSlot4
import QED.TotalProof.LblTraceSlot5

/-!
# The trace identity from the statements on words

`partSlots` collects the kernel evaluations of the six slots. With `partFinal` it reduces
`TraceForm` to the four statements `PartWords`, `PartReverse`, `PartElectron` and `PartTrace`.
-/

public section

namespace QED.TotalProof.Lbl.Tr

/-- **The polynomials of the six slots.** -/
theorem partSlots : PartSlots slotPoly := by
  intro i n
  fin_cases i <;> fin_cases n
  · exact slot00_eq
  · exact slot01_eq
  · exact slot02_eq
  · exact slot10_eq
  · exact slot11_eq
  · exact slot12_eq
  · exact slot20_eq
  · exact slot21_eq
  · exact slot22_eq
  · exact slot30_eq
  · exact slot31_eq
  · exact slot32_eq
  · exact slot40_eq
  · exact slot41_eq
  · exact slot42_eq
  · exact slot50_eq
  · exact slot51_eq
  · exact slot52_eq

/-- The trace identity from the four statements which contain no data. -/
theorem traceForm_of_words (hW : PartWords) (hR : PartReverse) (hE : PartElectron)
    (hT : PartTrace) : TraceForm :=
  traceForm_of_parts hW hR hE hT partSlots partFinal

end QED.TotalProof.Lbl.Tr

end
