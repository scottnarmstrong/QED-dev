/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.FactorRuns.Lines14
public import QED.FourLoop.GroupV.TraceLabels.HostSources
public import QED.FourLoop.GroupV.ListText
public meta import QED.FourLoop.GroupV.ListText

/-!
# The small factors on the host 2

The last registers of their runs as lists of labels, with the values of the lists. Written by a
program.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.OtherFive.Host2
noncomputable section

/-- The line `00` of `.mass [0, 0] 0` as a list. -/
label_list small251_0 "
28823037615236711:128 28823037615236710:-64,-32 28823037615171175:64,32"

/-- The factor `.mass [0, 0] 0` as a list with rising labels. -/
label_list small251 "
28823037615171175:64,32 28823037615236710:-64,-32 28823037615236711:128"
/-- **The value of the list** of `.mass [0, 0] 0`. -/
theorem small251_value (d : ℝ) : HasValue d small251 16 (factorLabels (hostPhotons 2) (hostDots 2) d
    (.mass [0, 0] 0)) :=
  small_of_lines (vs := [FactorRuns.line251_0]) (by decide +kernel) (As := [small251_0])
    (.cons (table_of_register (n := 3) (FactorRuns.value251_0 d) (M := [1, 0, 0, 0, 1, 0, 0, 0, 0,
        0, 0, 0, 0, 0]) (A := small251_0)
    (by decide +kernel) (B := 8) (D := 1) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `0*0` of `.vertex false [0, 0] 1 0 0` as a list. -/
label_list small256_0 "
28823037615302247:-256 28823037615302246:0,64 28823037615236711:128 28823037615236710:-128,-64
28823037615302245:64,32 28823037615171175:64,32"

/-- The factor `.vertex false [0, 0] 1 0 0` as a list with rising labels. -/
label_list small256 "
28823037615171175:64,32 28823037615236710:-128,-64 28823037615236711:128 28823037615302245:64,32
28823037615302246:0,64 28823037615302247:-256"
/-- **The value of the list** of `.vertex false [0, 0] 1 0 0`. -/
theorem small256_value (d : ℝ) : HasValue d small256 16 (factorLabels (hostPhotons 2) (hostDots 2) d
    (.vertex false [0, 0] 1 0 0)) :=
  small_of_lines (vs := [FactorRuns.line256_0]) (by decide +kernel) (As := [small256_0])
    (.cons (table_of_register (n := 6) (FactorRuns.value256_0 d) (M := [1, 0, 0, 0, 2, 0, 0, 0, 0,
        0, 0, 0, 0, 0]) (A := small256_0)
    (by decide +kernel) (B := 9) (D := 1) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `0*0` of `.vertex true [0, 0] 1 0 0` as a list. -/
label_list small277_0 "
28823037615302246:-10240,-9216,-2048 28823037615236711:6144,5120,1024
28823037615236710:8192,10240,4096,512 28823037615302245:-4096,-5120,-2048,-256
28823037615171175:-4096,-5120,-2048,-256"

/-- The factor `.vertex true [0, 0] 1 0 0` as a list with rising labels. -/
label_list small277 "
28823037615171175:-4096,-5120,-2048,-256 28823037615236710:8192,10240,4096,512
28823037615236711:6144,5120,1024 28823037615302245:-4096,-5120,-2048,-256
28823037615302246:-10240,-9216,-2048"
/-- **The value of the list** of `.vertex true [0, 0] 1 0 0`. -/
theorem small277_value (d : ℝ) : HasValue d small277 64 (factorLabels (hostPhotons 2) (hostDots 2) d
    (.vertex true [0, 0] 1 0 0)) :=
  small_of_lines (vs := [FactorRuns.line277_0]) (by decide +kernel) (As := [small277_0])
    (.cons (table_of_register (n := 5) (FactorRuns.value277_0 d) (M := [1, 0, 0, 0, 2, 0, 0, 0, 0,
        0, 0, 0, 0, 0]) (A := small277_0)
    (by decide +kernel) (B := 14) (D := 3) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `0*o0` of `.vertex true [0, 0] 1 0 1` as a list. -/
label_list small278_0 "
28823037615367782:20480,18432,4096 28823037615302246:-10240,-13824,-5888,-768
28823037615367781:8192,10240,4096,512 28823037615236711:2048,3584,1792,256"

/-- The factor `.vertex true [0, 0] 1 0 1` as a list with rising labels. -/
label_list small278 "
28823037615236711:2048,3584,1792,256 28823037615302246:-10240,-13824,-5888,-768
28823037615367781:8192,10240,4096,512 28823037615367782:20480,18432,4096"
/-- **The value of the list** of `.vertex true [0, 0] 1 0 1`. -/
theorem small278_value (d : ℝ) : HasValue d small278 64 (factorLabels (hostPhotons 2) (hostDots 2) d
    (.vertex true [0, 0] 1 0 1)) :=
  small_of_lines (vs := [FactorRuns.line278_0]) (by decide +kernel) (As := [small278_0])
    (.cons (table_of_register (n := 4) (FactorRuns.value278_0 d) (M := [1, 0, 0, 0, 4, 0, 0, 0, 0,
        0, 0, 0, 0, 0]) (A := small278_0)
    (by decide +kernel) (B := 15) (D := 3) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `0o*0` of `.vertex true [0, 0] 1 1 0` as a list. -/
label_list small279_0 "
28823037615367782:20480,18432,4096 28823037615302246:-10240,-13824,-5888,-768
28823037615367781:8192,10240,4096,512 28823037615236711:2048,3584,1792,256"

/-- The factor `.vertex true [0, 0] 1 1 0` as a list with rising labels. -/
label_list small279 "
28823037615236711:2048,3584,1792,256 28823037615302246:-10240,-13824,-5888,-768
28823037615367781:8192,10240,4096,512 28823037615367782:20480,18432,4096"
/-- **The value of the list** of `.vertex true [0, 0] 1 1 0`. -/
theorem small279_value (d : ℝ) : HasValue d small279 64 (factorLabels (hostPhotons 2) (hostDots 2) d
    (.vertex true [0, 0] 1 1 0)) :=
  small_of_lines (vs := [FactorRuns.line279_0]) (by decide +kernel) (As := [small279_0])
    (.cons (table_of_register (n := 4) (FactorRuns.value279_0 d) (M := [1, 0, 0, 0, 4, 0, 0, 0, 0,
        0, 0, 0, 0, 0]) (A := small279_0)
    (by decide +kernel) (B := 15) (D := 3) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The small factors of the host with their lists. -/
noncomputable def small : List SmallFactor := [
  ⟨.mass [0, 0] 0, 16, small251⟩,
  ⟨.vertex false [0, 0] 1 0 0, 16, small256⟩,
  ⟨.vertex true [0, 0] 1 0 0, 64, small277⟩,
  ⟨.vertex true [0, 0] 1 0 1, 64, small278⟩,
  ⟨.vertex true [0, 0] 1 1 0, 64, small279⟩]
/-- The lists have their values. -/
theorem small_holds (d : ℝ) : ∀ s ∈ small, s.Holds (hostPhotons 2) (hostDots 2) d :=
  holds_cons (small251_value d) <|
  holds_cons (small256_value d) <|
  holds_cons (small277_value d) <|
  holds_cons (small278_value d) <|
  holds_cons (small279_value d) <|
  holds_nil
end

end QED.FourLoop.GroupV.OtherFive.Host2
