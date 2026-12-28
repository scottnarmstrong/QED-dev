/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TracePassRun
public import QED.FourLoop.SetFour.TraceMassPass
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V0_1
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V0_2
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V0_3
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V0_4
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V0_5
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V0_6
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V0_7
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V0_8
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V0_9
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V1_1
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V1_2
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V1_3
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V1_4
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V1_5
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V1_6
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V1_7
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V1_8
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V1_9
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V1_10
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V1_11
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V1_12
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V2_1
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V2_2
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V2_3
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V2_4
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V2_5
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V2_6
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V2_7
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V2_8
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V2_9
public import QED.FourLoop.LoopB.NumB.Trace.Pass.V2_10
public import QED.FourLoop.LoopB.NumB.Trace.Pass.S0_1
public import QED.FourLoop.LoopB.NumB.Trace.Pass.S1_1
public import QED.FourLoop.LoopB.NumB.Trace.Pass.S1_2
public import QED.FourLoop.LoopB.NumB.Trace.Pass.S2_1
public import QED.FourLoop.LoopB.NumB.Trace.Pass.S2_2
public import QED.FourLoop.LoopB.NumB.Trace.Pass.One

/-!
# All traces of group IV(b)

* `passes`, `passes_ok`: the passes of the traces with inner photon, and their correctness;
* `cover`: they contain each word once;
* `one_ok`: the traces without inner photon.

This file was written by a program.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel QED.FourLoop.TraceModel QED.FourLoop.LoopB.Table

namespace QED.FourLoop.LoopB.NumB.Trace

/-- The pass `V0_1`. -/
def passV0_1 : Pass :=
  ⟨true, [10], V0_1.lists⟩

theorem startV0_1 : StartOk 0 passV0_1.vert passV0_1.words V0_1.start = true := by
  decide +kernel

theorem okV0_1 : passV0_1.Ok 0 :=
  Run0.passV startV0_1 V0_1.check_ok V0_1.fits_ok

/-- The pass `V0_2`. -/
def passV0_2 : Pass :=
  ⟨true, [17], V0_2.lists⟩

theorem startV0_2 : StartOk 0 passV0_2.vert passV0_2.words V0_2.start = true := by
  decide +kernel

theorem okV0_2 : passV0_2.Ok 0 :=
  Run0.passV startV0_2 V0_2.check_ok V0_2.fits_ok

/-- The pass `V0_3`. -/
def passV0_3 : Pass :=
  ⟨true, [22], V0_3.lists⟩

theorem startV0_3 : StartOk 0 passV0_3.vert passV0_3.words V0_3.start = true := by
  decide +kernel

theorem okV0_3 : passV0_3.Ok 0 :=
  Run0.passV startV0_3 V0_3.check_ok V0_3.fits_ok

/-- The pass `V0_4`. -/
def passV0_4 : Pass :=
  ⟨true, [6, 4, 14, 12, 26], V0_4.lists⟩

theorem startV0_4 : StartOk 0 passV0_4.vert passV0_4.words V0_4.start = true := by
  decide +kernel

theorem okV0_4 : passV0_4.Ok 0 :=
  Run0.passV startV0_4 V0_4.check_ok V0_4.fits_ok

/-- The pass `V0_5`. -/
def passV0_5 : Pass :=
  ⟨true, [7, 8, 5], V0_5.lists⟩

theorem startV0_5 : StartOk 0 passV0_5.vert passV0_5.words V0_5.start = true := by
  decide +kernel

theorem okV0_5 : passV0_5.Ok 0 :=
  Run0.passV startV0_5 V0_5.check_ok V0_5.fits_ok

/-- The pass `V0_6`. -/
def passV0_6 : Pass :=
  ⟨true, [1, 3, 0, 11], V0_6.lists⟩

theorem startV0_6 : StartOk 0 passV0_6.vert passV0_6.words V0_6.start = true := by
  decide +kernel

theorem okV0_6 : passV0_6.Ok 0 :=
  Run0.passV startV0_6 V0_6.check_ok V0_6.fits_ok

/-- The pass `V0_7`. -/
def passV0_7 : Pass :=
  ⟨true, [19, 23, 21, 13, 25], V0_7.lists⟩

theorem startV0_7 : StartOk 0 passV0_7.vert passV0_7.words V0_7.start = true := by
  decide +kernel

theorem okV0_7 : passV0_7.Ok 0 :=
  Run0.passV startV0_7 V0_7.check_ok V0_7.fits_ok

/-- The pass `V0_8`. -/
def passV0_8 : Pass :=
  ⟨true, [20, 24, 2], V0_8.lists⟩

theorem startV0_8 : StartOk 0 passV0_8.vert passV0_8.words V0_8.start = true := by
  decide +kernel

theorem okV0_8 : passV0_8.Ok 0 :=
  Run0.passV startV0_8 V0_8.check_ok V0_8.fits_ok

/-- The pass `V0_9`. -/
def passV0_9 : Pass :=
  ⟨true, [18, 9, 16, 15], V0_9.lists⟩

theorem startV0_9 : StartOk 0 passV0_9.vert passV0_9.words V0_9.start = true := by
  decide +kernel

theorem okV0_9 : passV0_9.Ok 0 :=
  Run0.passV startV0_9 V0_9.check_ok V0_9.fits_ok

/-- The pass `V1_1`. -/
def passV1_1 : Pass :=
  ⟨true, [5], V1_1.lists⟩

theorem startV1_1 : StartOk 1 passV1_1.vert passV1_1.words V1_1.start = true := by
  decide +kernel

theorem okV1_1 : passV1_1.Ok 1 :=
  Run1.passV startV1_1 V1_1.check_ok V1_1.fits_ok

/-- The pass `V1_2`. -/
def passV1_2 : Pass :=
  ⟨true, [10], V1_2.lists⟩

theorem startV1_2 : StartOk 1 passV1_2.vert passV1_2.words V1_2.start = true := by
  decide +kernel

theorem okV1_2 : passV1_2.Ok 1 :=
  Run1.passV startV1_2 V1_2.check_ok V1_2.fits_ok

/-- The pass `V1_3`. -/
def passV1_3 : Pass :=
  ⟨true, [15], V1_3.lists⟩

theorem startV1_3 : StartOk 1 passV1_3.vert passV1_3.words V1_3.start = true := by
  decide +kernel

theorem okV1_3 : passV1_3.Ok 1 :=
  Run1.passV startV1_3 V1_3.check_ok V1_3.fits_ok

/-- The pass `V1_4`. -/
def passV1_4 : Pass :=
  ⟨true, [17], V1_4.lists⟩

theorem startV1_4 : StartOk 1 passV1_4.vert passV1_4.words V1_4.start = true := by
  decide +kernel

theorem okV1_4 : passV1_4.Ok 1 :=
  Run1.passV startV1_4 V1_4.check_ok V1_4.fits_ok

/-- The pass `V1_5`. -/
def passV1_5 : Pass :=
  ⟨true, [22], V1_5.lists⟩

theorem startV1_5 : StartOk 1 passV1_5.vert passV1_5.words V1_5.start = true := by
  decide +kernel

theorem okV1_5 : passV1_5.Ok 1 :=
  Run1.passV startV1_5 V1_5.check_ok V1_5.fits_ok

/-- The pass `V1_6`. -/
def passV1_6 : Pass :=
  ⟨true, [11, 3, 12, 4], V1_6.lists⟩

theorem startV1_6 : StartOk 1 passV1_6.vert passV1_6.words V1_6.start = true := by
  decide +kernel

theorem okV1_6 : passV1_6.Ok 1 :=
  Run1.passV startV1_6 V1_6.check_ok V1_6.fits_ok

/-- The pass `V1_7`. -/
def passV1_7 : Pass :=
  ⟨true, [7, 8], V1_7.lists⟩

theorem startV1_7 : StartOk 1 passV1_7.vert passV1_7.words V1_7.start = true := by
  decide +kernel

theorem okV1_7 : passV1_7.Ok 1 :=
  Run1.passV startV1_7 V1_7.check_ok V1_7.fits_ok

/-- The pass `V1_8`. -/
def passV1_8 : Pass :=
  ⟨true, [14, 6], V1_8.lists⟩

theorem startV1_8 : StartOk 1 passV1_8.vert passV1_8.words V1_8.start = true := by
  decide +kernel

theorem okV1_8 : passV1_8.Ok 1 :=
  Run1.passV startV1_8 V1_8.check_ok V1_8.fits_ok

/-- The pass `V1_9`. -/
def passV1_9 : Pass :=
  ⟨true, [18, 16, 9], V1_9.lists⟩

theorem startV1_9 : StartOk 1 passV1_9.vert passV1_9.words V1_9.start = true := by
  decide +kernel

theorem okV1_9 : passV1_9.Ok 1 :=
  Run1.passV startV1_9 V1_9.check_ok V1_9.fits_ok

/-- The pass `V1_10`. -/
def passV1_10 : Pass :=
  ⟨true, [1, 0, 23, 25, 19], V1_10.lists⟩

theorem startV1_10 : StartOk 1 passV1_10.vert passV1_10.words V1_10.start = true := by
  decide +kernel

theorem okV1_10 : passV1_10.Ok 1 :=
  Run1.passV startV1_10 V1_10.check_ok V1_10.fits_ok

/-- The pass `V1_11`. -/
def passV1_11 : Pass :=
  ⟨true, [24, 26, 20, 2], V1_11.lists⟩

theorem startV1_11 : StartOk 1 passV1_11.vert passV1_11.words V1_11.start = true := by
  decide +kernel

theorem okV1_11 : passV1_11.Ok 1 :=
  Run1.passV startV1_11 V1_11.check_ok V1_11.fits_ok

/-- The pass `V1_12`. -/
def passV1_12 : Pass :=
  ⟨true, [21, 13], V1_12.lists⟩

theorem startV1_12 : StartOk 1 passV1_12.vert passV1_12.words V1_12.start = true := by
  decide +kernel

theorem okV1_12 : passV1_12.Ok 1 :=
  Run1.passV startV1_12 V1_12.check_ok V1_12.fits_ok

/-- The pass `V2_1`. -/
def passV2_1 : Pass :=
  ⟨true, [10], V2_1.lists⟩

theorem startV2_1 : StartOk 2 passV2_1.vert passV2_1.words V2_1.start = true := by
  decide +kernel

theorem okV2_1 : passV2_1.Ok 2 :=
  Run2.passV startV2_1 V2_1.check_ok V2_1.fits_ok

/-- The pass `V2_2`. -/
def passV2_2 : Pass :=
  ⟨true, [17], V2_2.lists⟩

theorem startV2_2 : StartOk 2 passV2_2.vert passV2_2.words V2_2.start = true := by
  decide +kernel

theorem okV2_2 : passV2_2.Ok 2 :=
  Run2.passV startV2_2 V2_2.check_ok V2_2.fits_ok

/-- The pass `V2_3`. -/
def passV2_3 : Pass :=
  ⟨true, [22], V2_3.lists⟩

theorem startV2_3 : StartOk 2 passV2_3.vert passV2_3.words V2_3.start = true := by
  decide +kernel

theorem okV2_3 : passV2_3.Ok 2 :=
  Run2.passV startV2_3 V2_3.check_ok V2_3.fits_ok

/-- The pass `V2_4`. -/
def passV2_4 : Pass :=
  ⟨true, [15, 7, 8], V2_4.lists⟩

theorem startV2_4 : StartOk 2 passV2_4.vert passV2_4.words V2_4.start = true := by
  decide +kernel

theorem okV2_4 : passV2_4.Ok 2 :=
  Run2.passV startV2_4 V2_4.check_ok V2_4.fits_ok

/-- The pass `V2_5`. -/
def passV2_5 : Pass :=
  ⟨true, [11, 1, 3, 0, 19], V2_5.lists⟩

theorem startV2_5 : StartOk 2 passV2_5.vert passV2_5.words V2_5.start = true := by
  decide +kernel

theorem okV2_5 : passV2_5.Ok 2 :=
  Run2.passV startV2_5 V2_5.check_ok V2_5.fits_ok

/-- The pass `V2_6`. -/
def passV2_6 : Pass :=
  ⟨true, [4, 5], V2_6.lists⟩

theorem startV2_6 : StartOk 2 passV2_6.vert passV2_6.words V2_6.start = true := by
  decide +kernel

theorem okV2_6 : passV2_6.Ok 2 :=
  Run2.passV startV2_6 V2_6.check_ok V2_6.fits_ok

/-- The pass `V2_7`. -/
def passV2_7 : Pass :=
  ⟨true, [14, 6, 12], V2_7.lists⟩

theorem startV2_7 : StartOk 2 passV2_7.vert passV2_7.words V2_7.start = true := by
  decide +kernel

theorem okV2_7 : passV2_7.Ok 2 :=
  Run2.passV startV2_7 V2_7.check_ok V2_7.fits_ok

/-- The pass `V2_8`. -/
def passV2_8 : Pass :=
  ⟨true, [18, 16, 9], V2_8.lists⟩

theorem startV2_8 : StartOk 2 passV2_8.vert passV2_8.words V2_8.start = true := by
  decide +kernel

theorem okV2_8 : passV2_8.Ok 2 :=
  Run2.passV startV2_8 V2_8.check_ok V2_8.fits_ok

/-- The pass `V2_9`. -/
def passV2_9 : Pass :=
  ⟨true, [24, 26, 20, 13, 2], V2_9.lists⟩

theorem startV2_9 : StartOk 2 passV2_9.vert passV2_9.words V2_9.start = true := by
  decide +kernel

theorem okV2_9 : passV2_9.Ok 2 :=
  Run2.passV startV2_9 V2_9.check_ok V2_9.fits_ok

/-- The pass `V2_10`. -/
def passV2_10 : Pass :=
  ⟨true, [23, 25, 21], V2_10.lists⟩

theorem startV2_10 : StartOk 2 passV2_10.vert passV2_10.words V2_10.start = true := by
  decide +kernel

theorem okV2_10 : passV2_10.Ok 2 :=
  Run2.passV startV2_10 V2_10.check_ok V2_10.fits_ok

/-- The pass `S0_1`. -/
def passS0_1 : Pass :=
  ⟨false,
    [18, 16, 9, 23, 25, 24, 26, 11, 15, 1, 7, 3, 0, 19, 14, 6, 12, 8, 4, 5, 20, 21, 22, 13, 17,
     2, 10],
    S0_1.lists⟩

theorem startS0_1 : StartOk 0 passS0_1.vert passS0_1.words S0_1.start = true := by
  decide +kernel

theorem okS0_1 : passS0_1.Ok 0 :=
  Run0.passS startS0_1 S0_1.check_ok S0_1.fits_ok

/-- The pass `S1_1`. -/
def passS1_1 : Pass :=
  ⟨false, [9, 7, 3, 6, 8, 4, 5, 20, 24, 2, 11, 15, 25, 14, 12, 26], S1_1.lists⟩

theorem startS1_1 : StartOk 1 passS1_1.vert passS1_1.words S1_1.start = true := by
  decide +kernel

theorem okS1_1 : passS1_1.Ok 1 :=
  Run1.passS startS1_1 S1_1.check_ok S1_1.fits_ok

/-- The pass `S1_2`. -/
def passS1_2 : Pass :=
  ⟨false, [18, 16, 1, 0, 19, 23, 21, 22, 13, 17, 10], S1_2.lists⟩

theorem startS1_2 : StartOk 1 passS1_2.vert passS1_2.words S1_2.start = true := by
  decide +kernel

theorem okS1_2 : passS1_2.Ok 1 :=
  Run1.passS startS1_2 S1_2.check_ok S1_2.fits_ok

/-- The pass `S2_1`. -/
def passS2_1 : Pass :=
  ⟨false,
    [18, 16, 9, 11, 1, 7, 3, 0, 23, 14, 6, 12, 8, 4, 5, 24, 21, 25, 19, 26, 20],
    S2_1.lists⟩

theorem startS2_1 : StartOk 2 passS2_1.vert passS2_1.words S2_1.start = true := by
  decide +kernel

theorem okS2_1 : passS2_1.Ok 2 :=
  Run2.passS startS2_1 S2_1.check_ok S2_1.fits_ok

/-- The pass `S2_2`. -/
def passS2_2 : Pass :=
  ⟨false, [15, 22, 13, 17, 2, 10], S2_2.lists⟩

theorem startS2_2 : StartOk 2 passS2_2.vert passS2_2.words S2_2.start = true := by
  decide +kernel

theorem okS2_2 : passS2_2.Ok 2 :=
  Run2.passS startS2_2 S2_2.check_ok S2_2.fits_ok

/-- All passes. -/
def passes : Fin 3 → List Pass := ![
  [passV0_1, passV0_2, passV0_3, passV0_4, passV0_5, passV0_6, passV0_7, passV0_8, passV0_9,
   passS0_1],
  [passV1_1, passV1_2, passV1_3, passV1_4, passV1_5, passV1_6, passV1_7, passV1_8, passV1_9,
   passV1_10, passV1_11, passV1_12, passS1_1, passS1_2],
  [passV2_1, passV2_2, passV2_3, passV2_4, passV2_5, passV2_6, passV2_7, passV2_8, passV2_9,
   passV2_10, passS2_1, passS2_2]]

/-- Each pass is correct. -/
theorem passes_ok (E : Fin 3) : ∀ P ∈ passes E, P.Ok E := by
  fin_cases E
  · exact List.forall_mem_cons.2 ⟨okV0_1,
    List.forall_mem_cons.2 ⟨okV0_2,
    List.forall_mem_cons.2 ⟨okV0_3,
    List.forall_mem_cons.2 ⟨okV0_4,
    List.forall_mem_cons.2 ⟨okV0_5,
    List.forall_mem_cons.2 ⟨okV0_6,
    List.forall_mem_cons.2 ⟨okV0_7,
    List.forall_mem_cons.2 ⟨okV0_8,
    List.forall_mem_cons.2 ⟨okV0_9,
    List.forall_mem_cons.2 ⟨okS0_1,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · exact List.forall_mem_cons.2 ⟨okV1_1,
    List.forall_mem_cons.2 ⟨okV1_2,
    List.forall_mem_cons.2 ⟨okV1_3,
    List.forall_mem_cons.2 ⟨okV1_4,
    List.forall_mem_cons.2 ⟨okV1_5,
    List.forall_mem_cons.2 ⟨okV1_6,
    List.forall_mem_cons.2 ⟨okV1_7,
    List.forall_mem_cons.2 ⟨okV1_8,
    List.forall_mem_cons.2 ⟨okV1_9,
    List.forall_mem_cons.2 ⟨okV1_10,
    List.forall_mem_cons.2 ⟨okV1_11,
    List.forall_mem_cons.2 ⟨okV1_12,
    List.forall_mem_cons.2 ⟨okS1_1,
    List.forall_mem_cons.2 ⟨okS1_2,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · exact List.forall_mem_cons.2 ⟨okV2_1,
    List.forall_mem_cons.2 ⟨okV2_2,
    List.forall_mem_cons.2 ⟨okV2_3,
    List.forall_mem_cons.2 ⟨okV2_4,
    List.forall_mem_cons.2 ⟨okV2_5,
    List.forall_mem_cons.2 ⟨okV2_6,
    List.forall_mem_cons.2 ⟨okV2_7,
    List.forall_mem_cons.2 ⟨okV2_8,
    List.forall_mem_cons.2 ⟨okV2_9,
    List.forall_mem_cons.2 ⟨okV2_10,
    List.forall_mem_cons.2 ⟨okS2_1,
    List.forall_mem_cons.2 ⟨okS2_2,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- The passes contain each word once for each kind of trace. -/
theorem cover (E : Fin 3) : Cover (passes E) := by
  fin_cases E <;> decide +kernel

theorem startOne : startOk oneColKey oneColWidth gramMC (2 ^ 9801 - 1) 0 (codeS 0)
    [18, 16, 9, 23, 25, 24, 26, 11, 15, 1, 7, 3, 0, 19, 14, 6, 12, 8, 4, 5, 20, 21, 22,
      13, 17, 2, 10] One.start = true := by
  decide +kernel

/-- The loop without inner photon is correct. -/
theorem one_ok : OnePass One.lists :=
  RunOne.onePass (b := 281474976710656) (by decide +kernel) (by norm_num)
    startOne One.check_ok One.fits_ok

end QED.FourLoop.LoopB.NumB.Trace

end

end
