/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.FactorRuns.Lines09
public import QED.FourLoop.GroupV.TraceLabels.HostSources
public import QED.FourLoop.GroupV.ListText
public meta import QED.FourLoop.GroupV.ListText

/-!
# The small factors on the host 1

The last registers of their runs as lists of labels, with the values of the lists. Written by a
program.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.OtherFive.Host1
noncomputable section

/-- The line `00` of `.mass [0, 0] 0` as a list. -/
label_list small204_0 "
28823037615236711:128 28823037615236710:-64,-32 28823037615171175:64,32"

/-- The factor `.mass [0, 0] 0` as a list with rising labels. -/
label_list small204 "
28823037615171175:64,32 28823037615236710:-64,-32 28823037615236711:128"
/-- **The value of the list** of `.mass [0, 0] 0`. -/
theorem small204_value (d : ℝ) : HasValue d small204 16 (factorLabels (hostPhotons 1) (hostDots 1) d
    (.mass [0, 0] 0)) :=
  small_of_lines (vs := [FactorRuns.line204_0]) (by decide +kernel) (As := [small204_0])
    (.cons (table_of_register (n := 3) (FactorRuns.value204_0 d) (M := [1, 0, 0, 0, 1, 0, 0, 0, 0,
        0, 0, 0, 0, 0]) (A := small204_0)
    (by decide +kernel) (B := 8) (D := 1) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `0*0` of `.vertex false [0, 0] 1 0 0` as a list. -/
label_list small207_0 "
28823037615302247:-256 28823037615302246:0,64 28823037615236711:128 28823037615236710:-128,-64
28823037615302245:64,32 28823037615171175:64,32"

/-- The factor `.vertex false [0, 0] 1 0 0` as a list with rising labels. -/
label_list small207 "
28823037615171175:64,32 28823037615236710:-128,-64 28823037615236711:128 28823037615302245:64,32
28823037615302246:0,64 28823037615302247:-256"
/-- **The value of the list** of `.vertex false [0, 0] 1 0 0`. -/
theorem small207_value (d : ℝ) : HasValue d small207 16 (factorLabels (hostPhotons 1) (hostDots 1) d
    (.vertex false [0, 0] 1 0 0)) :=
  small_of_lines (vs := [FactorRuns.line207_0]) (by decide +kernel) (As := [small207_0])
    (.cons (table_of_register (n := 6) (FactorRuns.value207_0 d) (M := [1, 0, 0, 0, 2, 0, 0, 0, 0,
        0, 0, 0, 0, 0]) (A := small207_0)
    (by decide +kernel) (B := 9) (D := 1) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `0*0` of `.vertex true [0, 0] 1 0 0` as a list. -/
label_list small218_0 "
28823037615302246:-10240,-9216,-2048 28823037615236711:6144,5120,1024
28823037615236710:8192,10240,4096,512 28823037615302245:-4096,-5120,-2048,-256
28823037615171175:-4096,-5120,-2048,-256"

/-- The factor `.vertex true [0, 0] 1 0 0` as a list with rising labels. -/
label_list small218 "
28823037615171175:-4096,-5120,-2048,-256 28823037615236710:8192,10240,4096,512
28823037615236711:6144,5120,1024 28823037615302245:-4096,-5120,-2048,-256
28823037615302246:-10240,-9216,-2048"
/-- **The value of the list** of `.vertex true [0, 0] 1 0 0`. -/
theorem small218_value (d : ℝ) : HasValue d small218 64 (factorLabels (hostPhotons 1) (hostDots 1) d
    (.vertex true [0, 0] 1 0 0)) :=
  small_of_lines (vs := [FactorRuns.line218_0]) (by decide +kernel) (As := [small218_0])
    (.cons (table_of_register (n := 5) (FactorRuns.value218_0 d) (M := [1, 0, 0, 0, 2, 0, 0, 0, 0,
        0, 0, 0, 0, 0]) (A := small218_0)
    (by decide +kernel) (B := 14) (D := 3) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `0*o0` of `.vertex true [0, 0] 1 0 1` as a list. -/
label_list small219_0 "
28823037615367782:20480,18432,4096 28823037615302246:-10240,-13824,-5888,-768
28823037615367781:8192,10240,4096,512 28823037615236711:2048,3584,1792,256"

/-- The factor `.vertex true [0, 0] 1 0 1` as a list with rising labels. -/
label_list small219 "
28823037615236711:2048,3584,1792,256 28823037615302246:-10240,-13824,-5888,-768
28823037615367781:8192,10240,4096,512 28823037615367782:20480,18432,4096"
/-- **The value of the list** of `.vertex true [0, 0] 1 0 1`. -/
theorem small219_value (d : ℝ) : HasValue d small219 64 (factorLabels (hostPhotons 1) (hostDots 1) d
    (.vertex true [0, 0] 1 0 1)) :=
  small_of_lines (vs := [FactorRuns.line219_0]) (by decide +kernel) (As := [small219_0])
    (.cons (table_of_register (n := 4) (FactorRuns.value219_0 d) (M := [1, 0, 0, 0, 4, 0, 0, 0, 0,
        0, 0, 0, 0, 0]) (A := small219_0)
    (by decide +kernel) (B := 15) (D := 3) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `0o*0` of `.vertex true [0, 0] 1 1 0` as a list. -/
label_list small220_0 "
28823037615367782:20480,18432,4096 28823037615302246:-10240,-13824,-5888,-768
28823037615367781:8192,10240,4096,512 28823037615236711:2048,3584,1792,256"

/-- The factor `.vertex true [0, 0] 1 1 0` as a list with rising labels. -/
label_list small220 "
28823037615236711:2048,3584,1792,256 28823037615302246:-10240,-13824,-5888,-768
28823037615367781:8192,10240,4096,512 28823037615367782:20480,18432,4096"
/-- **The value of the list** of `.vertex true [0, 0] 1 1 0`. -/
theorem small220_value (d : ℝ) : HasValue d small220 64 (factorLabels (hostPhotons 1) (hostDots 1) d
    (.vertex true [0, 0] 1 1 0)) :=
  small_of_lines (vs := [FactorRuns.line220_0]) (by decide +kernel) (As := [small220_0])
    (.cons (table_of_register (n := 4) (FactorRuns.value220_0 d) (M := [1, 0, 0, 0, 4, 0, 0, 0, 0,
        0, 0, 0, 0, 0]) (A := small220_0)
    (by decide +kernel) (B := 15) (D := 3) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The small factors of the host with their lists. -/
noncomputable def small : List SmallFactor := [
  ⟨.mass [0, 0] 0, 16, small204⟩,
  ⟨.vertex false [0, 0] 1 0 0, 16, small207⟩,
  ⟨.vertex true [0, 0] 1 0 0, 64, small218⟩,
  ⟨.vertex true [0, 0] 1 0 1, 64, small219⟩,
  ⟨.vertex true [0, 0] 1 1 0, 64, small220⟩]
/-- The lists have their values. -/
theorem small_holds (d : ℝ) : ∀ s ∈ small, s.Holds (hostPhotons 1) (hostDots 1) d :=
  holds_cons (small204_value d) <|
  holds_cons (small207_value d) <|
  holds_cons (small218_value d) <|
  holds_cons (small219_value d) <|
  holds_cons (small220_value d) <|
  holds_nil
end

end QED.FourLoop.GroupV.OtherFive.Host1
