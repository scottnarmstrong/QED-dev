/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.FactorRuns.Lines01
public import QED.FourLoop.GroupV.FactorRuns.Lines08
public import QED.FourLoop.GroupV.FactorRuns.Lines09
public import QED.FourLoop.GroupV.TraceLabels.HostSources
public import QED.FourLoop.GroupV.ListText
public meta import QED.FourLoop.GroupV.ListText

/-!
# The small factors on the host 0

The last registers of their runs as lists of labels, with the values of the lists. Written by a
program.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.OtherFive.Host0
noncomputable section

/-- The line `11` of `.mass [1, 1] 0` as a list. -/
label_list small0_0 "
28823037631948406:128 28823037631948390:-64,-32 28823037615171190:64,32"

/-- The factor `.mass [1, 1] 0` as a list with rising labels. -/
label_list small0 "
28823037615171190:64,32 28823037631948390:-64,-32 28823037631948406:128"
/-- **The value of the list** of `.mass [1, 1] 0`. -/
theorem small0_value (d : ℝ) : HasValue d small0 16 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.mass [1, 1] 0)) :=
  small_of_lines (vs := [FactorRuns.line0_0]) (by decide +kernel) (As := [small0_0])
    (.cons (table_of_register (n := 3) (FactorRuns.value0_0 d) (M := [0, 1, 0, 0, 0, 0, 1, 0, 0, 0,
        0, 0, 0, 0]) (A := small0_0)
    (by decide +kernel) (B := 8) (D := 1) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `1o1` of `.mass [1, 1] 1` as a list. -/
label_list small1_0 "
28823037648725622:-256 28823037648725606:128,64 28823037631948406:128"

/-- The factor `.mass [1, 1] 1` as a list with rising labels. -/
label_list small1 "
28823037631948406:128 28823037648725606:128,64 28823037648725622:-256"
/-- **The value of the list** of `.mass [1, 1] 1`. -/
theorem small1_value (d : ℝ) : HasValue d small1 16 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.mass [1, 1] 1)) :=
  small_of_lines (vs := [FactorRuns.line1_0]) (by decide +kernel) (As := [small1_0])
    (.cons (table_of_register (n := 3) (FactorRuns.value1_0 d) (M := [0, 1, 0, 0, 0, 0, 2, 0, 0, 0,
        0, 0, 0, 0]) (A := small1_0)
    (by decide +kernel) (B := 9) (D := 1) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `22` of `.mass [2, 2] 0` as a list. -/
label_list small8_0 "
28823041910138726:128 28823041910138470:-64,-32 28823037615171430:64,32"

/-- The factor `.mass [2, 2] 0` as a list with rising labels. -/
label_list small8 "
28823037615171430:64,32 28823041910138470:-64,-32 28823041910138726:128"
/-- **The value of the list** of `.mass [2, 2] 0`. -/
theorem small8_value (d : ℝ) : HasValue d small8 16 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.mass [2, 2] 0)) :=
  small_of_lines (vs := [FactorRuns.line8_0]) (by decide +kernel) (As := [small8_0])
    (.cons (table_of_register (n := 3) (FactorRuns.value8_0 d) (M := [0, 0, 1, 0, 0, 0, 0, 0, 1, 0,
        0, 0, 0, 0]) (A := small8_0)
    (by decide +kernel) (B := 8) (D := 1) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `2o2` of `.mass [2, 2] 1` as a list. -/
label_list small9_0 "
28823046205106022:-256 28823046205105766:128,64 28823041910138726:128"

/-- The factor `.mass [2, 2] 1` as a list with rising labels. -/
label_list small9 "
28823041910138726:128 28823046205105766:128,64 28823046205106022:-256"
/-- **The value of the list** of `.mass [2, 2] 1`. -/
theorem small9_value (d : ℝ) : HasValue d small9 16 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.mass [2, 2] 1)) :=
  small_of_lines (vs := [FactorRuns.line9_0]) (by decide +kernel) (As := [small9_0])
    (.cons (table_of_register (n := 3) (FactorRuns.value9_0 d) (M := [0, 0, 1, 0, 0, 0, 0, 0, 2, 0,
        0, 0, 0, 0]) (A := small9_0)
    (by decide +kernel) (B := 9) (D := 1) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `2323` of `.mass [2, 3, 2, 3] 0` as a list. -/
label_list small10_0 "
28824210141247334:-512 28824205846280038:128 28823110629619558:128 28824141421770598:128
28824210141243238:0,128 28824210141247078:0,128 28823106334652262:0,64,32
28824205846275942:-128,-64 28824205846279782:-128,-64 28823110629615462:-128,-64
28823110629619302:-128,-64 28824141421766502:-128,-64 28823041910142822:128,64
28824141421770342:-128,-64 28824137126803302:128,64 28824210141242982:256,64,-32
28824210141239142:128,64 28824210141246822:128,64"

/-- The factor `.mass [2, 3, 2, 3] 0` as a list with rising labels. -/
label_list small10 "
28823041910142822:128,64 28823106334652262:0,64,32 28823110629615462:-128,-64
28823110629619302:-128,-64 28823110629619558:128 28824137126803302:128,64
28824141421766502:-128,-64 28824141421770342:-128,-64 28824141421770598:128
28824205846275942:-128,-64 28824205846279782:-128,-64 28824205846280038:128
28824210141239142:128,64 28824210141242982:256,64,-32 28824210141243238:0,128
28824210141246822:128,64 28824210141247078:0,128 28824210141247334:-512"
/-- **The value of the list** of `.mass [2, 3, 2, 3] 0`. -/
theorem small10_value (d : ℝ) : HasValue d small10 16 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.mass [2, 3, 2, 3] 0)) :=
  small_of_lines (vs := [FactorRuns.line10_0]) (by decide +kernel) (As := [small10_0])
    (.cons (table_of_register (n := 18) (FactorRuns.value10_0 d) (M := [0, 0, 1, 1, 0, 0, 0, 0, 1,
        1, 1, 0, 0, 0]) (A := small10_0)
    (by decide +kernel) (B := 10) (D := 2) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `2332` of `.mass [2, 3, 3, 2] 0` as a list. -/
label_list small12_0 "
28823114924586854:-512 28823110629619558:256 28823046205110118:-256,-128 28823114924586598:256,128
28823114924582758:256,128 28823046205109862:128,128,32 28823041910142822:-128,-128,-32
28822011117991782:128,128,32 28823114924582502:-128,-128,-32"

/-- The factor `.mass [2, 3, 3, 2] 0` as a list with rising labels. -/
label_list small12 "
28822011117991782:128,128,32 28823041910142822:-128,-128,-32 28823046205109862:128,128,32
28823046205110118:-256,-128 28823110629619558:256 28823114924582502:-128,-128,-32
28823114924582758:256,128 28823114924586598:256,128 28823114924586854:-512"
/-- **The value of the list** of `.mass [2, 3, 3, 2] 0`. -/
theorem small12_value (d : ℝ) : HasValue d small12 16 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.mass [2, 3, 3, 2] 0)) :=
  small_of_lines (vs := [FactorRuns.line12_0]) (by decide +kernel) (As := [small12_0])
    (.cons (table_of_register (n := 9) (FactorRuns.value12_0 d) (M := [0, 0, 1, 1, 0, 0, 0, 0, 2, 1,
        0, 0, 0, 0]) (A := small12_0)
    (by decide +kernel) (B := 10) (D := 2) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `33` of `.mass [3, 3] 0` as a list. -/
label_list small14_0 "
28824137126803046:128 28824137126798950:-64,-32 28823037615175270:64,32"

/-- The factor `.mass [3, 3] 0` as a list with rising labels. -/
label_list small14 "
28823037615175270:64,32 28824137126798950:-64,-32 28824137126803046:128"
/-- **The value of the list** of `.mass [3, 3] 0`. -/
theorem small14_value (d : ℝ) : HasValue d small14 16 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.mass [3, 3] 0)) :=
  small_of_lines (vs := [FactorRuns.line14_0]) (by decide +kernel) (As := [small14_0])
    (.cons (table_of_register (n := 3) (FactorRuns.value14_0 d) (M := [0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
        1, 0, 0, 0]) (A := small14_0)
    (by decide +kernel) (B := 8) (D := 1) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `3o3` of `.mass [3, 3] 1` as a list. -/
label_list small15_0 "
28825236638430822:-256 28825236638426726:128,64 28824137126803046:128"

/-- The factor `.mass [3, 3] 1` as a list with rising labels. -/
label_list small15 "
28824137126803046:128 28825236638426726:128,64 28825236638430822:-256"
/-- **The value of the list** of `.mass [3, 3] 1`. -/
theorem small15_value (d : ℝ) : HasValue d small15 16 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.mass [3, 3] 1)) :=
  small_of_lines (vs := [FactorRuns.line15_0]) (by decide +kernel) (As := [small15_0])
    (.cons (table_of_register (n := 3) (FactorRuns.value15_0 d) (M := [0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
        2, 0, 0, 0]) (A := small15_0)
    (by decide +kernel) (B := 9) (D := 1) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `0*0` of `.vertex false [0, 0] 1 0 0` as a list. -/
label_list small17_0 "
28823037615302247:-256 28823037615302246:0,64 28823037615236711:128 28823037615236710:-128,-64
28823037615302245:64,32 28823037615171175:64,32"

/-- The factor `.vertex false [0, 0] 1 0 0` as a list with rising labels. -/
label_list small17 "
28823037615171175:64,32 28823037615236710:-128,-64 28823037615236711:128 28823037615302245:64,32
28823037615302246:0,64 28823037615302247:-256"
/-- **The value of the list** of `.vertex false [0, 0] 1 0 0`. -/
theorem small17_value (d : ℝ) : HasValue d small17 16 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex false [0, 0] 1 0 0)) :=
  small_of_lines (vs := [FactorRuns.line17_0]) (by decide +kernel) (As := [small17_0])
    (.cons (table_of_register (n := 6) (FactorRuns.value17_0 d) (M := [1, 0, 0, 0, 2, 0, 0, 0, 0, 0,
        0, 0, 0, 0]) (A := small17_0)
    (by decide +kernel) (B := 9) (D := 1) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `0*o0` of `.vertex false [0, 0] 1 0 1` as a list. -/
label_list small18_0 "
28823037615367783:512 28823037615367782:0,-128 28823037615302247:-384 28823037615302246:128,96
28823037615367781:-128,-64 28823037615236711:0,-32"

/-- The factor `.vertex false [0, 0] 1 0 1` as a list with rising labels. -/
label_list small18 "
28823037615236711:0,-32 28823037615302246:128,96 28823037615302247:-384 28823037615367781:-128,-64
28823037615367782:0,-128 28823037615367783:512"
/-- **The value of the list** of `.vertex false [0, 0] 1 0 1`. -/
theorem small18_value (d : ℝ) : HasValue d small18 16 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex false [0, 0] 1 0 1)) :=
  small_of_lines (vs := [FactorRuns.line18_0]) (by decide +kernel) (As := [small18_0])
    (.cons (table_of_register (n := 6) (FactorRuns.value18_0 d) (M := [1, 0, 0, 0, 3, 0, 0, 0, 0, 0,
        0, 0, 0, 0]) (A := small18_0)
    (by decide +kernel) (B := 10) (D := 1) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `0o*0` of `.vertex false [0, 0] 1 1 0` as a list. -/
label_list small20_0 "
28823037615367783:512 28823037615367782:0,-128 28823037615302247:-384 28823037615302246:128,96
28823037615367781:-128,-64 28823037615236711:0,-32"

/-- The factor `.vertex false [0, 0] 1 1 0` as a list with rising labels. -/
label_list small20 "
28823037615236711:0,-32 28823037615302246:128,96 28823037615302247:-384 28823037615367781:-128,-64
28823037615367782:0,-128 28823037615367783:512"
/-- **The value of the list** of `.vertex false [0, 0] 1 1 0`. -/
theorem small20_value (d : ℝ) : HasValue d small20 16 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex false [0, 0] 1 1 0)) :=
  small_of_lines (vs := [FactorRuns.line20_0]) (by decide +kernel) (As := [small20_0])
    (.cons (table_of_register (n := 6) (FactorRuns.value20_0 d) (M := [1, 0, 0, 0, 3, 0, 0, 0, 0, 0,
        0, 0, 0, 0]) (A := small20_0)
    (by decide +kernel) (B := 10) (D := 1) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `0*101` of `.vertex false [0, 1, 0, 1] 1 0 0` as a list. -/
label_list small23_0 "
28823037633128055:1024 28823037633128039:0,-256 28823037616350839:-256 28823037633128054:512,-256
28823037633062519:-512 28823037632079479:-256 28823037633128038:-512,-256,64
28823037633062503:0,64 28823037616350838:128,128 28823037616285303:384,128,-32
28823037633128023:-256,-128 28823037632079463:256,128 28823037616350823:256,128
28823037615302263:-256,-128 28823037633062518:0,192 28823037632079478:128,128
28823037633128053:-256,-256 28823037632996983:256,0,-32 28823037632013943:-128,-64,32
28823037633062502:256,64,-32 28823037633128037:-256,-64,32 28823037616285302:0,-64,-32
28823037616350837:128,64 28823037616219767:-128,0,32 28823037633128022:-128,-64
28823037632079462:128,64 28823037632013927:-128,-64 28823037616285287:128,64
28823037616350822:128,64 28823037615302262:-128,-64 28823037615236727:128,64
28823037599508087:-128,-64 28823037633062517:256,128 28823037632013942:-256,-128
28823037633128052:-128,-64 28823037632079477:128,64 28823037632996982:-128,-64
28823037631948407:128,64"

/-- The factor `.vertex false [0, 1, 0, 1] 1 0 0` as a list with rising labels. -/
label_list small23 "
28823037599508087:-128,-64 28823037615236727:128,64 28823037615302262:-128,-64
28823037615302263:-256,-128 28823037616219767:-128,0,32 28823037616285287:128,64
28823037616285302:0,-64,-32 28823037616285303:384,128,-32 28823037616350822:128,64
28823037616350823:256,128 28823037616350837:128,64 28823037616350838:128,128
28823037616350839:-256 28823037631948407:128,64 28823037632013927:-128,-64
28823037632013942:-256,-128 28823037632013943:-128,-64,32 28823037632079462:128,64
28823037632079463:256,128 28823037632079477:128,64 28823037632079478:128,128
28823037632079479:-256 28823037632996982:-128,-64 28823037632996983:256,0,-32
28823037633062502:256,64,-32 28823037633062503:0,64 28823037633062517:256,128
28823037633062518:0,192 28823037633062519:-512 28823037633128022:-128,-64
28823037633128023:-256,-128 28823037633128037:-256,-64,32 28823037633128038:-512,-256,64
28823037633128039:0,-256 28823037633128052:-128,-64 28823037633128053:-256,-256
28823037633128054:512,-256 28823037633128055:1024"
/-- **The value of the list** of `.vertex false [0, 1, 0, 1] 1 0 0`. -/
theorem small23_value (d : ℝ) : HasValue d small23 16 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex false [0, 1, 0, 1] 1 0 0)) :=
  small_of_lines (vs := [FactorRuns.line23_0]) (by decide +kernel) (As := [small23_0])
    (.cons (table_of_register (n := 38) (FactorRuns.value23_0 d) (M := [1, 1, 0, 0, 2, 1, 1, 0, 0,
        0, 0, 0, 0, 0]) (A := small23_0)
    (by decide +kernel) (B := 11) (D := 2) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `01*01` of `.vertex false [0, 1, 0, 1] 2 0 0` as a list. -/
label_list small26_0 "
28823037634111095:1024 28823037634111094:512,-256 28823037634045559:-768
28823037634111079:512,-256 28823037617333879:-768 28823037634045558:128,256
28823037617333878:128,256 28823037633062518:0,64 28823037634111078:-512,-384,64
28823037633980023:128 28823037617268343:256,-128,-64 28823037632996983:-256,-128,32
28823037634045543:128,256 28823037634111093:-256,-256 28823037616285303:-256,-128,32
28823037600556663:128 28823037617333863:128,256 28823037632013943:256,64,-32
28823037633062503:0,64 28823037634111063:-256,-256 28823037617268342:-256,-192,-32
28823037634045542:512,192,-32 28823037634045557:256,128 28823037632996982:-256,-128
28823037617333862:512,192,-32 28823037600556662:-128,-64 28823037634111062:-384,-128,32
28823037617268327:-256,-192,-32 28823037600491127:0,64,32 28823037634045527:256,128
28823037634111092:-128,-64 28823037617333877:256,128 28823037633062517:128,64
28823037634111077:-384,-128,32 28823037633062502:256,64,-32 28823037616285302:-256,-64,32
28823037617202807:0,64,32 28823037633980007:-128,-64 28823037633980022:-128,-64
28823037632931447:128,64 28823037632996967:-256,-64,32 28823037616219767:256,64,-32
28823037600556647:-128,-64 28823037617333847:256,128 28823037616285287:-256,-128
28823037633062487:128,64 28823037599508087:128,64 28823037634111047:-128,-64"

/-- The factor `.vertex false [0, 1, 0, 1] 2 0 0` as a list with rising labels. -/
label_list small26 "
28823037599508087:128,64 28823037600491127:0,64,32 28823037600556647:-128,-64
28823037600556662:-128,-64 28823037600556663:128 28823037616219767:256,64,-32
28823037616285287:-256,-128 28823037616285302:-256,-64,32 28823037616285303:-256,-128,32
28823037617202807:0,64,32 28823037617268327:-256,-192,-32 28823037617268342:-256,-192,-32
28823037617268343:256,-128,-64 28823037617333847:256,128 28823037617333862:512,192,-32
28823037617333863:128,256 28823037617333877:256,128 28823037617333878:128,256
28823037617333879:-768 28823037632013943:256,64,-32 28823037632931447:128,64
28823037632996967:-256,-64,32 28823037632996982:-256,-128 28823037632996983:-256,-128,32
28823037633062487:128,64 28823037633062502:256,64,-32 28823037633062503:0,64
28823037633062517:128,64 28823037633062518:0,64 28823037633980007:-128,-64
28823037633980022:-128,-64 28823037633980023:128 28823037634045527:256,128
28823037634045542:512,192,-32 28823037634045543:128,256 28823037634045557:256,128
28823037634045558:128,256 28823037634045559:-768 28823037634111047:-128,-64
28823037634111062:-384,-128,32 28823037634111063:-256,-256 28823037634111077:-384,-128,32
28823037634111078:-512,-384,64 28823037634111079:512,-256 28823037634111092:-128,-64
28823037634111093:-256,-256 28823037634111094:512,-256 28823037634111095:1024"
/-- **The value of the list** of `.vertex false [0, 1, 0, 1] 2 0 0`. -/
theorem small26_value (d : ℝ) : HasValue d small26 16 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex false [0, 1, 0, 1] 2 0 0)) :=
  small_of_lines (vs := [FactorRuns.line26_0]) (by decide +kernel) (As := [small26_0])
    (.cons (table_of_register (n := 48) (FactorRuns.value26_0 d) (M := [1, 1, 0, 0, 1, 2, 1, 0, 0,
        0, 0, 0, 0, 0]) (A := small26_0)
    (by decide +kernel) (B := 11) (D := 2) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `010*1` of `.vertex false [0, 1, 0, 1] 3 0 0` as a list. -/
label_list small29_0 "
28823037649839735:1024 28823037649839719:512,-256 28823037633062519:-512 28823037649774199:-256
28823037648791159:-256 28823037649839734:0,-256 28823037633062503:0,192 28823037649774183:128,128
28823037648791143:128,128 28823037649839718:-512,-256,64 28823037632996983:384,128,-32
28823037633062518:0,64 28823037649839703:-256,-256 28823037616285303:256,0,-32
28823037632013943:-128,-64,32 28823037649774198:256,128 28823037648791158:256,128
28823037648725623:-256,-128 28823037649839733:-256,-128 28823037632996967:0,-64,-32
28823037633062487:256,128 28823037632013927:-256,-128 28823037649774182:128,64
28823037649774167:128,64 28823037649839702:-256,-64,32 28823037649839687:-128,-64
28823037648791127:128,64 28823037648791142:128,64 28823037648725607:-128,-64
28823037633062502:256,64,-32 28823037616219767:-128,0,32 28823037616285287:-128,-64
28823037615236727:128,64 28823037632996982:128,64 28823037632931447:-128,-64
28823037632013942:-128,-64 28823037631948407:128,64 28823037649839717:-128,-64"

/-- The factor `.vertex false [0, 1, 0, 1] 3 0 0` as a list with rising labels. -/
label_list small29 "
28823037615236727:128,64 28823037616219767:-128,0,32 28823037616285287:-128,-64
28823037616285303:256,0,-32 28823037631948407:128,64 28823037632013927:-256,-128
28823037632013942:-128,-64 28823037632013943:-128,-64,32 28823037632931447:-128,-64
28823037632996967:0,-64,-32 28823037632996982:128,64 28823037632996983:384,128,-32
28823037633062487:256,128 28823037633062502:256,64,-32 28823037633062503:0,192
28823037633062518:0,64 28823037633062519:-512 28823037648725607:-128,-64
28823037648725623:-256,-128 28823037648791127:128,64 28823037648791142:128,64
28823037648791143:128,128 28823037648791158:256,128 28823037648791159:-256
28823037649774167:128,64 28823037649774182:128,64 28823037649774183:128,128
28823037649774198:256,128 28823037649774199:-256 28823037649839687:-128,-64
28823037649839702:-256,-64,32 28823037649839703:-256,-256 28823037649839717:-128,-64
28823037649839718:-512,-256,64 28823037649839719:512,-256 28823037649839733:-256,-128
28823037649839734:0,-256 28823037649839735:1024"
/-- **The value of the list** of `.vertex false [0, 1, 0, 1] 3 0 0`. -/
theorem small29_value (d : ℝ) : HasValue d small29 16 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex false [0, 1, 0, 1] 3 0 0)) :=
  small_of_lines (vs := [FactorRuns.line29_0]) (by decide +kernel) (As := [small29_0])
    (.cons (table_of_register (n := 38) (FactorRuns.value29_0 d) (M := [1, 1, 0, 0, 1, 1, 2, 0, 0,
        0, 0, 0, 0, 0]) (A := small29_0)
    (by decide +kernel) (B := 11) (D := 2) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `0*110` of `.vertex false [0, 1, 1, 0] 1 0 0` as a list. -/
label_list small42_0 "
28823037616416375:1024 28823037616350839:-768 28823037615367799:512,256 28823037616416374:0,-256
28823037616416359:-512,-256 28823037616350838:256,192 28823037616285303:-128,-192,-32
28823037599573623:0,-64,-32 28823037615367798:0,-128,-64 28823037615302263:-128,0,32
28823037616416373:-256,-128 28823037616416358:0,128,64 28823037616350823:128,64
28823037599573622:-128,-128,-32 28823037615302262:256,256,64 28823037615367797:-128,-128,-32
28823037615236727:-128,-128,-32 28823037599508087:128,128,32 28823037616416357:128,128,32
28823037616350822:-128,-128,-32"

/-- The factor `.vertex false [0, 1, 1, 0] 1 0 0` as a list with rising labels. -/
label_list small42 "
28823037599508087:128,128,32 28823037599573622:-128,-128,-32 28823037599573623:0,-64,-32
28823037615236727:-128,-128,-32 28823037615302262:256,256,64 28823037615302263:-128,0,32
28823037615367797:-128,-128,-32 28823037615367798:0,-128,-64 28823037615367799:512,256
28823037616285303:-128,-192,-32 28823037616350822:-128,-128,-32 28823037616350823:128,64
28823037616350838:256,192 28823037616350839:-768 28823037616416357:128,128,32
28823037616416358:0,128,64 28823037616416359:-512,-256 28823037616416373:-256,-128
28823037616416374:0,-256 28823037616416375:1024"
/-- **The value of the list** of `.vertex false [0, 1, 1, 0] 1 0 0`. -/
theorem small42_value (d : ℝ) : HasValue d small42 16 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex false [0, 1, 1, 0] 1 0 0)) :=
  small_of_lines (vs := [FactorRuns.line42_0]) (by decide +kernel) (As := [small42_0])
    (.cons (table_of_register (n := 20) (FactorRuns.value42_0 d) (M := [1, 1, 0, 0, 3, 1, 0, 0, 0,
        0, 0, 0, 0, 0]) (A := small42_0)
    (by decide +kernel) (B := 11) (D := 2) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `01*10` of `.vertex false [0, 1, 1, 0] 2 0 0` as a list. -/
label_list small45_0 "
28823037617399415:1024 28823037617399399:0,-256 28823037600622199:-512 28823037617399414:0,-256
28823037617333879:-1024 28823037617399398:-256,0,64 28823037617333863:0,128
28823037600556663:0,-256,-64 28823037617399383:-256,-128 28823037616350823:256,128
28823037600622183:256,128 28823037600622198:256,128 28823037599573623:-256,-128
28823037617333878:0,128 28823037617399413:-256,-128 28823037617268343:256
28823037616285303:256,256,64 28823037617333862:-128,-128,-32 28823037617399382:128,128,32
28823037616350822:-128,-128,-32 28823037616285287:128,128,32 28823037600556647:-128,-128,-32
28823037600622182:-128,-128,-32 28823037600556662:-128,-128,-32 28823037599573622:128,128,32
28823037600491127:128,128,32 28823037599508087:-128,-128,-32 28823037583779447:128,128,32
28823037617399397:128,128,32"

/-- The factor `.vertex false [0, 1, 1, 0] 2 0 0` as a list with rising labels. -/
label_list small45 "
28823037583779447:128,128,32 28823037599508087:-128,-128,-32 28823037599573622:128,128,32
28823037599573623:-256,-128 28823037600491127:128,128,32 28823037600556647:-128,-128,-32
28823037600556662:-128,-128,-32 28823037600556663:0,-256,-64 28823037600622182:-128,-128,-32
28823037600622183:256,128 28823037600622198:256,128 28823037600622199:-512
28823037616285287:128,128,32 28823037616285303:256,256,64 28823037616350822:-128,-128,-32
28823037616350823:256,128 28823037617268343:256 28823037617333862:-128,-128,-32
28823037617333863:0,128 28823037617333878:0,128 28823037617333879:-1024
28823037617399382:128,128,32 28823037617399383:-256,-128 28823037617399397:128,128,32
28823037617399398:-256,0,64 28823037617399399:0,-256 28823037617399413:-256,-128
28823037617399414:0,-256 28823037617399415:1024"
/-- **The value of the list** of `.vertex false [0, 1, 1, 0] 2 0 0`. -/
theorem small45_value (d : ℝ) : HasValue d small45 16 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex false [0, 1, 1, 0] 2 0 0)) :=
  small_of_lines (vs := [FactorRuns.line45_0]) (by decide +kernel) (As := [small45_0])
    (.cons (table_of_register (n := 29) (FactorRuns.value45_0 d) (M := [1, 1, 0, 0, 2, 2, 0, 0, 0,
        0, 0, 0, 0, 0]) (A := small45_0)
    (by decide +kernel) (B := 11) (D := 2) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `011*0` of `.vertex false [0, 1, 1, 0] 3 0 0` as a list. -/
label_list small48_0 "
28823037616416375:1024 28823037616350839:-768 28823037615367799:512,256 28823037616416374:0,-256
28823037616416359:-512,-256 28823037616350838:256,192 28823037616285303:-128,-192,-32
28823037599573623:0,-64,-32 28823037615367798:0,-128,-64 28823037615302263:-128,0,32
28823037616416373:-256,-128 28823037616416358:0,128,64 28823037616350823:128,64
28823037599573622:-128,-128,-32 28823037615302262:256,256,64 28823037615367797:-128,-128,-32
28823037615236727:-128,-128,-32 28823037599508087:128,128,32 28823037616416357:128,128,32
28823037616350822:-128,-128,-32"

/-- The factor `.vertex false [0, 1, 1, 0] 3 0 0` as a list with rising labels. -/
label_list small48 "
28823037599508087:128,128,32 28823037599573622:-128,-128,-32 28823037599573623:0,-64,-32
28823037615236727:-128,-128,-32 28823037615302262:256,256,64 28823037615302263:-128,0,32
28823037615367797:-128,-128,-32 28823037615367798:0,-128,-64 28823037615367799:512,256
28823037616285303:-128,-192,-32 28823037616350822:-128,-128,-32 28823037616350823:128,64
28823037616350838:256,192 28823037616350839:-768 28823037616416357:128,128,32
28823037616416358:0,128,64 28823037616416359:-512,-256 28823037616416373:-256,-128
28823037616416374:0,-256 28823037616416375:1024"
/-- **The value of the list** of `.vertex false [0, 1, 1, 0] 3 0 0`. -/
theorem small48_value (d : ℝ) : HasValue d small48 16 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex false [0, 1, 1, 0] 3 0 0)) :=
  small_of_lines (vs := [FactorRuns.line48_0]) (by decide +kernel) (As := [small48_0])
    (.cons (table_of_register (n := 20) (FactorRuns.value48_0 d) (M := [1, 1, 0, 0, 3, 1, 0, 0, 0,
        0, 0, 0, 0, 0]) (A := small48_0)
    (by decide +kernel) (B := 11) (D := 2) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `1*1` of `.vertex false [1, 1] 1 0 0` as a list. -/
label_list small61_0 "
28823037648725622:-256 28823037648725606:0,64 28823037631948406:128 28823037631948390:-128,-64
28823037648725590:64,32 28823037615171190:64,32"

/-- The factor `.vertex false [1, 1] 1 0 0` as a list with rising labels. -/
label_list small61 "
28823037615171190:64,32 28823037631948390:-128,-64 28823037631948406:128 28823037648725590:64,32
28823037648725606:0,64 28823037648725622:-256"
/-- **The value of the list** of `.vertex false [1, 1] 1 0 0`. -/
theorem small61_value (d : ℝ) : HasValue d small61 16 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex false [1, 1] 1 0 0)) :=
  small_of_lines (vs := [FactorRuns.line61_0]) (by decide +kernel) (As := [small61_0])
    (.cons (table_of_register (n := 6) (FactorRuns.value61_0 d) (M := [0, 1, 0, 0, 0, 0, 2, 0, 0, 0,
        0, 0, 0, 0]) (A := small61_0)
    (by decide +kernel) (B := 9) (D := 1) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `0*o0` of `.vertex true [0, 0] 1 0 1` as a list. -/
label_list small71_0 "
28823037615367782:20480,18432,4096 28823037615302246:-10240,-13824,-5888,-768
28823037615367781:8192,10240,4096,512 28823037615236711:2048,3584,1792,256"

/-- The factor `.vertex true [0, 0] 1 0 1` as a list with rising labels. -/
label_list small71 "
28823037615236711:2048,3584,1792,256 28823037615302246:-10240,-13824,-5888,-768
28823037615367781:8192,10240,4096,512 28823037615367782:20480,18432,4096"
/-- **The value of the list** of `.vertex true [0, 0] 1 0 1`. -/
theorem small71_value (d : ℝ) : HasValue d small71 64 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [0, 0] 1 0 1)) :=
  small_of_lines (vs := [FactorRuns.line71_0]) (by decide +kernel) (As := [small71_0])
    (.cons (table_of_register (n := 4) (FactorRuns.value71_0 d) (M := [1, 0, 0, 0, 4, 0, 0, 0, 0, 0,
        0, 0, 0, 0]) (A := small71_0)
    (by decide +kernel) (B := 15) (D := 3) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `0*oo0` of `.vertex true [0, 0] 1 0 2` as a list. -/
label_list small72_0 "
28823037615433318:-40960,-32768,-6144 28823037615433317:-16384,-19456,-7680,-1024
28823037615367782:30720,34816,12800,1536 28823037615302247:-10240,-11264,-4096,-512
28823037615302246:-8192,-10240,-4096,-512 28823037615367781:4096,5120,2048,256
28823037615236711:4096,5120,2048,256"

/-- The factor `.vertex true [0, 0] 1 0 2` as a list with rising labels. -/
label_list small72 "
28823037615236711:4096,5120,2048,256 28823037615302246:-8192,-10240,-4096,-512
28823037615302247:-10240,-11264,-4096,-512 28823037615367781:4096,5120,2048,256
28823037615367782:30720,34816,12800,1536 28823037615433317:-16384,-19456,-7680,-1024
28823037615433318:-40960,-32768,-6144"
/-- **The value of the list** of `.vertex true [0, 0] 1 0 2`. -/
theorem small72_value (d : ℝ) : HasValue d small72 64 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [0, 0] 1 0 2)) :=
  small_of_lines (vs := [FactorRuns.line72_0]) (by decide +kernel) (As := [small72_0])
    (.cons (table_of_register (n := 7) (FactorRuns.value72_0 d) (M := [1, 0, 0, 0, 5, 0, 0, 0, 0, 0,
        0, 0, 0, 0]) (A := small72_0)
    (by decide +kernel) (B := 16) (D := 3) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `0o*0` of `.vertex true [0, 0] 1 1 0` as a list. -/
label_list small74_0 "
28823037615367782:20480,18432,4096 28823037615302246:-10240,-13824,-5888,-768
28823037615367781:8192,10240,4096,512 28823037615236711:2048,3584,1792,256"

/-- The factor `.vertex true [0, 0] 1 1 0` as a list with rising labels. -/
label_list small74 "
28823037615236711:2048,3584,1792,256 28823037615302246:-10240,-13824,-5888,-768
28823037615367781:8192,10240,4096,512 28823037615367782:20480,18432,4096"
/-- **The value of the list** of `.vertex true [0, 0] 1 1 0`. -/
theorem small74_value (d : ℝ) : HasValue d small74 64 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [0, 0] 1 1 0)) :=
  small_of_lines (vs := [FactorRuns.line74_0]) (by decide +kernel) (As := [small74_0])
    (.cons (table_of_register (n := 4) (FactorRuns.value74_0 d) (M := [1, 0, 0, 0, 4, 0, 0, 0, 0, 0,
        0, 0, 0, 0]) (A := small74_0)
    (by decide +kernel) (B := 15) (D := 3) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `0oo*0` of `.vertex true [0, 0] 1 2 0` as a list. -/
label_list small77_0 "
28823037615433318:-40960,-32768,-6144 28823037615433317:-16384,-19456,-7680,-1024
28823037615367782:30720,34816,12800,1536 28823037615302247:-10240,-11264,-4096,-512
28823037615302246:-8192,-10240,-4096,-512 28823037615367781:4096,5120,2048,256
28823037615236711:4096,5120,2048,256"

/-- The factor `.vertex true [0, 0] 1 2 0` as a list with rising labels. -/
label_list small77 "
28823037615236711:4096,5120,2048,256 28823037615302246:-8192,-10240,-4096,-512
28823037615302247:-10240,-11264,-4096,-512 28823037615367781:4096,5120,2048,256
28823037615367782:30720,34816,12800,1536 28823037615433317:-16384,-19456,-7680,-1024
28823037615433318:-40960,-32768,-6144"
/-- **The value of the list** of `.vertex true [0, 0] 1 2 0`. -/
theorem small77_value (d : ℝ) : HasValue d small77 64 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [0, 0] 1 2 0)) :=
  small_of_lines (vs := [FactorRuns.line77_0]) (by decide +kernel) (As := [small77_0])
    (.cons (table_of_register (n := 7) (FactorRuns.value77_0 d) (M := [1, 0, 0, 0, 5, 0, 0, 0, 0, 0,
        0, 0, 0, 0]) (A := small77_0)
    (by decide +kernel) (B := 16) (D := 3) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `1*1` of `.vertex true [1, 1] 1 0 0` as a list. -/
label_list small150_0 "
28823037648725606:-10240,-9216,-2048 28823037631948406:6144,5120,1024
28823037631948390:8192,10240,4096,512 28823037648725590:-4096,-5120,-2048,-256
28823037615171190:-4096,-5120,-2048,-256"

/-- The factor `.vertex true [1, 1] 1 0 0` as a list with rising labels. -/
label_list small150 "
28823037615171190:-4096,-5120,-2048,-256 28823037631948390:8192,10240,4096,512
28823037631948406:6144,5120,1024 28823037648725590:-4096,-5120,-2048,-256
28823037648725606:-10240,-9216,-2048"
/-- **The value of the list** of `.vertex true [1, 1] 1 0 0`. -/
theorem small150_value (d : ℝ) : HasValue d small150 64 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [1, 1] 1 0 0)) :=
  small_of_lines (vs := [FactorRuns.line150_0]) (by decide +kernel) (As := [small150_0])
    (.cons (table_of_register (n := 5) (FactorRuns.value150_0 d) (M := [0, 1, 0, 0, 0, 0, 2, 0, 0,
        0, 0, 0, 0, 0]) (A := small150_0)
    (by decide +kernel) (B := 14) (D := 3) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `1*o1` of `.vertex true [1, 1] 1 0 1` as a list. -/
label_list small151_0 "
28823037665502822:20480,18432,4096 28823037648725606:-10240,-13824,-5888,-768
28823037665502806:8192,10240,4096,512 28823037631948406:2048,3584,1792,256"

/-- The factor `.vertex true [1, 1] 1 0 1` as a list with rising labels. -/
label_list small151 "
28823037631948406:2048,3584,1792,256 28823037648725606:-10240,-13824,-5888,-768
28823037665502806:8192,10240,4096,512 28823037665502822:20480,18432,4096"
/-- **The value of the list** of `.vertex true [1, 1] 1 0 1`. -/
theorem small151_value (d : ℝ) : HasValue d small151 64 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [1, 1] 1 0 1)) :=
  small_of_lines (vs := [FactorRuns.line151_0]) (by decide +kernel) (As := [small151_0])
    (.cons (table_of_register (n := 4) (FactorRuns.value151_0 d) (M := [0, 1, 0, 0, 0, 0, 4, 0, 0,
        0, 0, 0, 0, 0]) (A := small151_0)
    (by decide +kernel) (B := 15) (D := 3) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `1o*1` of `.vertex true [1, 1] 1 1 0` as a list. -/
label_list small153_0 "
28823037665502822:20480,18432,4096 28823037648725606:-10240,-13824,-5888,-768
28823037665502806:8192,10240,4096,512 28823037631948406:2048,3584,1792,256"

/-- The factor `.vertex true [1, 1] 1 1 0` as a list with rising labels. -/
label_list small153 "
28823037631948406:2048,3584,1792,256 28823037648725606:-10240,-13824,-5888,-768
28823037665502806:8192,10240,4096,512 28823037665502822:20480,18432,4096"
/-- **The value of the list** of `.vertex true [1, 1] 1 1 0`. -/
theorem small153_value (d : ℝ) : HasValue d small153 64 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [1, 1] 1 1 0)) :=
  small_of_lines (vs := [FactorRuns.line153_0]) (by decide +kernel) (As := [small153_0])
    (.cons (table_of_register (n := 4) (FactorRuns.value153_0 d) (M := [0, 1, 0, 0, 0, 0, 4, 0, 0,
        0, 0, 0, 0, 0]) (A := small153_0)
    (by decide +kernel) (B := 15) (D := 3) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `1o*o1` of `.vertex true [1, 1] 1 1 1` as a list. -/
label_list small154_0 "
28823037682280038:-40960,-45056,-12288 28823037665502838:-24576,-20480,-4096
28823037665502822:8192,18432,9216,1024 28823037682280022:-16384,-22528,-9216,-1024
28823037648725622:8192,4096"

/-- The factor `.vertex true [1, 1] 1 1 1` as a list with rising labels. -/
label_list small154 "
28823037648725622:8192,4096 28823037665502822:8192,18432,9216,1024
28823037665502838:-24576,-20480,-4096 28823037682280022:-16384,-22528,-9216,-1024
28823037682280038:-40960,-45056,-12288"
/-- **The value of the list** of `.vertex true [1, 1] 1 1 1`. -/
theorem small154_value (d : ℝ) : HasValue d small154 64 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [1, 1] 1 1 1)) :=
  small_of_lines (vs := [FactorRuns.line154_0]) (by decide +kernel) (As := [small154_0])
    (.cons (table_of_register (n := 5) (FactorRuns.value154_0 d) (M := [0, 1, 0, 0, 0, 0, 4, 0, 0,
        0, 0, 0, 0, 0]) (A := small154_0)
    (by decide +kernel) (B := 16) (D := 3) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `2*2` of `.vertex true [2, 2] 1 0 0` as a list. -/
label_list small194_0 "
28823046205105766:-10240,-9216,-2048 28823041910138726:6144,5120,1024
28823041910138470:8192,10240,4096,512 28823046205105510:-4096,-5120,-2048,-256
28823037615171430:-4096,-5120,-2048,-256"

/-- The factor `.vertex true [2, 2] 1 0 0` as a list with rising labels. -/
label_list small194 "
28823037615171430:-4096,-5120,-2048,-256 28823041910138470:8192,10240,4096,512
28823041910138726:6144,5120,1024 28823046205105510:-4096,-5120,-2048,-256
28823046205105766:-10240,-9216,-2048"
/-- **The value of the list** of `.vertex true [2, 2] 1 0 0`. -/
theorem small194_value (d : ℝ) : HasValue d small194 64 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [2, 2] 1 0 0)) :=
  small_of_lines (vs := [FactorRuns.line194_0]) (by decide +kernel) (As := [small194_0])
    (.cons (table_of_register (n := 5) (FactorRuns.value194_0 d) (M := [0, 0, 1, 0, 0, 0, 0, 0, 2,
        0, 0, 0, 0, 0]) (A := small194_0)
    (by decide +kernel) (B := 14) (D := 3) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `2*o2` of `.vertex true [2, 2] 1 0 1` as a list. -/
label_list small195_0 "
28823050500073062:20480,18432,4096 28823046205105766:-10240,-13824,-5888,-768
28823050500072806:8192,10240,4096,512 28823041910138726:2048,3584,1792,256"

/-- The factor `.vertex true [2, 2] 1 0 1` as a list with rising labels. -/
label_list small195 "
28823041910138726:2048,3584,1792,256 28823046205105766:-10240,-13824,-5888,-768
28823050500072806:8192,10240,4096,512 28823050500073062:20480,18432,4096"
/-- **The value of the list** of `.vertex true [2, 2] 1 0 1`. -/
theorem small195_value (d : ℝ) : HasValue d small195 64 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [2, 2] 1 0 1)) :=
  small_of_lines (vs := [FactorRuns.line195_0]) (by decide +kernel) (As := [small195_0])
    (.cons (table_of_register (n := 4) (FactorRuns.value195_0 d) (M := [0, 0, 1, 0, 0, 0, 0, 0, 4,
        0, 0, 0, 0, 0]) (A := small195_0)
    (by decide +kernel) (B := 15) (D := 3) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `2o*2` of `.vertex true [2, 2] 1 1 0` as a list. -/
label_list small196_0 "
28823050500073062:20480,18432,4096 28823046205105766:-10240,-13824,-5888,-768
28823050500072806:8192,10240,4096,512 28823041910138726:2048,3584,1792,256"

/-- The factor `.vertex true [2, 2] 1 1 0` as a list with rising labels. -/
label_list small196 "
28823041910138726:2048,3584,1792,256 28823046205105766:-10240,-13824,-5888,-768
28823050500072806:8192,10240,4096,512 28823050500073062:20480,18432,4096"
/-- **The value of the list** of `.vertex true [2, 2] 1 1 0`. -/
theorem small196_value (d : ℝ) : HasValue d small196 64 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [2, 2] 1 1 0)) :=
  small_of_lines (vs := [FactorRuns.line196_0]) (by decide +kernel) (As := [small196_0])
    (.cons (table_of_register (n := 4) (FactorRuns.value196_0 d) (M := [0, 0, 1, 0, 0, 0, 0, 0, 4,
        0, 0, 0, 0, 0]) (A := small196_0)
    (by decide +kernel) (B := 15) (D := 3) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `2*332` of `.vertex true [2, 3, 3, 2] 1 0 0` as a list. -/
label_list small200_0 "
28823114924586854:4096,2048 28823114924586598:-18432,-26624,-12288,-1792
28823110629619558:6144,12288,7168,1280 28822015412959078:12288,15360,6144,768
28823114924582758:4096,7168,4096,768 28823119219553894:40960,36864,8192
28823050500077158:20480,28672,13312,2048 28823046205110118:-16384,-22528,-10240,-1536
28823119219553638:16384,20480,8192,1024 28823119219549798:-20480,-28672,-13312,-2048
28823179349096294:-4096,-2048 28822084132435814:-4096,-2048 28822084132435558:0,0,-512,-256
28823183644059238:2048,1024 28822079837468518:2048,1024 28823179349092198:-4096,-2048,512,256
28822015412958822:8192,14336,9216,2560,256 28823046205109862:-16384,-28672,-18432,-5120,-512
28823050500076902:8192,14336,9216,2560,256 28823041910142822:8192,14336,9216,2560,256
28822011117991782:-8192,-14336,-9216,-2560,-256 28823119219549542:-8192,-14336,-9216,-2560,-256
28823114924582502:8192,14336,9216,2560,256 28823183644063334:0,-4096,-2048
28823179349096038:-2048,1024,1536,256 28823175054128998:2048,0,-1024,-256
28823183644063078:0,-1024,-512 28823183644059494:8192,8192,2048
28822084132431718:-2048,-3072,-1536,-256 28820984620808038:0,1024,1024,256
28823183644055398:2048,2048,512"

/-- The factor `.vertex true [2, 3, 3, 2] 1 0 0` as a list with rising labels. -/
label_list small200 "
28820984620808038:0,1024,1024,256 28822011117991782:-8192,-14336,-9216,-2560,-256
28822015412958822:8192,14336,9216,2560,256 28822015412959078:12288,15360,6144,768
28822079837468518:2048,1024 28822084132431718:-2048,-3072,-1536,-256
28822084132435558:0,0,-512,-256 28822084132435814:-4096,-2048
28823041910142822:8192,14336,9216,2560,256 28823046205109862:-16384,-28672,-18432,-5120,-512
28823046205110118:-16384,-22528,-10240,-1536 28823050500076902:8192,14336,9216,2560,256
28823050500077158:20480,28672,13312,2048 28823110629619558:6144,12288,7168,1280
28823114924582502:8192,14336,9216,2560,256 28823114924582758:4096,7168,4096,768
28823114924586598:-18432,-26624,-12288,-1792 28823114924586854:4096,2048
28823119219549542:-8192,-14336,-9216,-2560,-256 28823119219549798:-20480,-28672,-13312,-2048
28823119219553638:16384,20480,8192,1024 28823119219553894:40960,36864,8192
28823175054128998:2048,0,-1024,-256 28823179349092198:-4096,-2048,512,256
28823179349096038:-2048,1024,1536,256 28823179349096294:-4096,-2048
28823183644055398:2048,2048,512 28823183644059238:2048,1024 28823183644059494:8192,8192,2048
28823183644063078:0,-1024,-512 28823183644063334:0,-4096,-2048"
/-- **The value of the list** of `.vertex true [2, 3, 3, 2] 1 0 0`. -/
theorem small200_value (d : ℝ) : HasValue d small200 64 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [2, 3, 3, 2] 1 0 0)) :=
  small_of_lines (vs := [FactorRuns.line200_0]) (by decide +kernel) (As := [small200_0])
    (.cons (table_of_register (n := 31) (FactorRuns.value200_0 d) (M := [0, 0, 1, 1, 0, 0, 0, 0, 4,
        2, 0, 0, 0, 0]) (A := small200_0)
    (by decide +kernel) (B := 16) (D := 4) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `23*32` of `.vertex true [2, 3, 3, 2] 2 0 0` as a list. -/
label_list small201_0 "
28823179349096294:-8192,8192,6144 28822084132435814:-8192,8192,6144
28823114924586854:-16384,-28672,-10240 28823183644059494:40960,36864,8192
28823183644063334:40960,45056,12288 28822079837468518:16384,22528,18432,5632
28823175054128998:8192,0,0,1024 28823110629619558:4096,-2048,-9216,-3584
28823179349092198:-24576,-20480,-6144,-1024 28823179349096038:-20480,-16384,-6144,-1536
28822015412959078:12288,12288,3072 28820984620808038:0,2048,2048,512
28822084132431718:-12288,-16384,-7168,-1024 28822084132435558:-16384,-24576,-9216,-512
28823046205110118:4096,6144,3072,512 28823114924582758:-20480,-24576,-9216,-1024
28823114924586598:-12288,-10240,3072,2560 28823183644059238:16384,10240,-9216,-5120
28823183644055398:16384,20480,8192,1024 28823183644063078:16384,22528,9216,1024
28823179349091942:8192,14336,9216,2560,256 28822084132431462:8192,14336,9216,2560,256
28822079837468262:8192,14336,9216,2560,256 28822075542501222:-8192,-14336,-9216,-2560,-256
28823114924582502:8192,14336,9216,2560,256 28823110629615462:-8192,-14336,-9216,-2560,-256
28822015412958822:-8192,-14336,-9216,-2560,-256 28822011117991782:8192,14336,9216,2560,256
28822079837464422:8192,14336,9216,2560,256 28820980325840742:-8192,-14336,-9216,-2560,-256
28823183644055142:-8192,-14336,-9216,-2560,-256 28823183644058982:-8192,-14336,-9216,-2560,-256"

/-- The factor `.vertex true [2, 3, 3, 2] 2 0 0` as a list with rising labels. -/
label_list small201 "
28820980325840742:-8192,-14336,-9216,-2560,-256 28820984620808038:0,2048,2048,512
28822011117991782:8192,14336,9216,2560,256 28822015412958822:-8192,-14336,-9216,-2560,-256
28822015412959078:12288,12288,3072 28822075542501222:-8192,-14336,-9216,-2560,-256
28822079837464422:8192,14336,9216,2560,256 28822079837468262:8192,14336,9216,2560,256
28822079837468518:16384,22528,18432,5632 28822084132431462:8192,14336,9216,2560,256
28822084132431718:-12288,-16384,-7168,-1024 28822084132435558:-16384,-24576,-9216,-512
28822084132435814:-8192,8192,6144 28823046205110118:4096,6144,3072,512
28823110629615462:-8192,-14336,-9216,-2560,-256 28823110629619558:4096,-2048,-9216,-3584
28823114924582502:8192,14336,9216,2560,256 28823114924582758:-20480,-24576,-9216,-1024
28823114924586598:-12288,-10240,3072,2560 28823114924586854:-16384,-28672,-10240
28823175054128998:8192,0,0,1024 28823179349091942:8192,14336,9216,2560,256
28823179349092198:-24576,-20480,-6144,-1024 28823179349096038:-20480,-16384,-6144,-1536
28823179349096294:-8192,8192,6144 28823183644055142:-8192,-14336,-9216,-2560,-256
28823183644055398:16384,20480,8192,1024 28823183644058982:-8192,-14336,-9216,-2560,-256
28823183644059238:16384,10240,-9216,-5120 28823183644059494:40960,36864,8192
28823183644063078:16384,22528,9216,1024 28823183644063334:40960,45056,12288"
/-- **The value of the list** of `.vertex true [2, 3, 3, 2] 2 0 0`. -/
theorem small201_value (d : ℝ) : HasValue d small201 64 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [2, 3, 3, 2] 2 0 0)) :=
  small_of_lines (vs := [FactorRuns.line201_0]) (by decide +kernel) (As := [small201_0])
    (.cons (table_of_register (n := 32) (FactorRuns.value201_0 d) (M := [0, 0, 1, 1, 0, 0, 0, 0, 2,
        2, 0, 0, 0, 0]) (A := small201_0)
    (by decide +kernel) (B := 16) (D := 4) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `233*2` of `.vertex true [2, 3, 3, 2] 3 0 0` as a list. -/
label_list small202_0 "
28823114924586854:4096,2048 28823114924586598:-18432,-26624,-12288,-1792
28823110629619558:6144,12288,7168,1280 28822015412959078:12288,15360,6144,768
28823114924582758:4096,7168,4096,768 28823119219553894:40960,36864,8192
28823050500077158:20480,28672,13312,2048 28823046205110118:-16384,-22528,-10240,-1536
28823119219553638:16384,20480,8192,1024 28823119219549798:-20480,-28672,-13312,-2048
28823179349096294:-4096,-2048 28822084132435814:-4096,-2048 28822084132435558:0,0,-512,-256
28823183644059238:2048,1024 28822079837468518:2048,1024 28823179349092198:-4096,-2048,512,256
28822015412958822:8192,14336,9216,2560,256 28823046205109862:-16384,-28672,-18432,-5120,-512
28823050500076902:8192,14336,9216,2560,256 28823041910142822:8192,14336,9216,2560,256
28822011117991782:-8192,-14336,-9216,-2560,-256 28823119219549542:-8192,-14336,-9216,-2560,-256
28823114924582502:8192,14336,9216,2560,256 28823183644063334:0,-4096,-2048
28823179349096038:-2048,1024,1536,256 28823175054128998:2048,0,-1024,-256
28823183644063078:0,-1024,-512 28823183644059494:8192,8192,2048
28822084132431718:-2048,-3072,-1536,-256 28820984620808038:0,1024,1024,256
28823183644055398:2048,2048,512"

/-- The factor `.vertex true [2, 3, 3, 2] 3 0 0` as a list with rising labels. -/
label_list small202 "
28820984620808038:0,1024,1024,256 28822011117991782:-8192,-14336,-9216,-2560,-256
28822015412958822:8192,14336,9216,2560,256 28822015412959078:12288,15360,6144,768
28822079837468518:2048,1024 28822084132431718:-2048,-3072,-1536,-256
28822084132435558:0,0,-512,-256 28822084132435814:-4096,-2048
28823041910142822:8192,14336,9216,2560,256 28823046205109862:-16384,-28672,-18432,-5120,-512
28823046205110118:-16384,-22528,-10240,-1536 28823050500076902:8192,14336,9216,2560,256
28823050500077158:20480,28672,13312,2048 28823110629619558:6144,12288,7168,1280
28823114924582502:8192,14336,9216,2560,256 28823114924582758:4096,7168,4096,768
28823114924586598:-18432,-26624,-12288,-1792 28823114924586854:4096,2048
28823119219549542:-8192,-14336,-9216,-2560,-256 28823119219549798:-20480,-28672,-13312,-2048
28823119219553638:16384,20480,8192,1024 28823119219553894:40960,36864,8192
28823175054128998:2048,0,-1024,-256 28823179349092198:-4096,-2048,512,256
28823179349096038:-2048,1024,1536,256 28823179349096294:-4096,-2048
28823183644055398:2048,2048,512 28823183644059238:2048,1024 28823183644059494:8192,8192,2048
28823183644063078:0,-1024,-512 28823183644063334:0,-4096,-2048"
/-- **The value of the list** of `.vertex true [2, 3, 3, 2] 3 0 0`. -/
theorem small202_value (d : ℝ) : HasValue d small202 64 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [2, 3, 3, 2] 3 0 0)) :=
  small_of_lines (vs := [FactorRuns.line202_0]) (by decide +kernel) (As := [small202_0])
    (.cons (table_of_register (n := 31) (FactorRuns.value202_0 d) (M := [0, 0, 1, 1, 0, 0, 0, 0, 4,
        2, 0, 0, 0, 0]) (A := small202_0)
    (by decide +kernel) (B := 16) (D := 4) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The line `3*3` of `.vertex true [3, 3] 1 0 0` as a list. -/
label_list small203_0 "
28825236638426726:-10240,-9216,-2048 28824137126803046:6144,5120,1024
28824137126798950:8192,10240,4096,512 28825236638422630:-4096,-5120,-2048,-256
28823037615175270:-4096,-5120,-2048,-256"

/-- The factor `.vertex true [3, 3] 1 0 0` as a list with rising labels. -/
label_list small203 "
28823037615175270:-4096,-5120,-2048,-256 28824137126798950:8192,10240,4096,512
28824137126803046:6144,5120,1024 28825236638422630:-4096,-5120,-2048,-256
28825236638426726:-10240,-9216,-2048"
/-- **The value of the list** of `.vertex true [3, 3] 1 0 0`. -/
theorem small203_value (d : ℝ) : HasValue d small203 64 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [3, 3] 1 0 0)) :=
  small_of_lines (vs := [FactorRuns.line203_0]) (by decide +kernel) (As := [small203_0])
    (.cons (table_of_register (n := 5) (FactorRuns.value203_0 d) (M := [0, 0, 0, 1, 0, 0, 0, 0, 0,
        0, 2, 0, 0, 0]) (A := small203_0)
    (by decide +kernel) (B := 14) (D := 3) (by decide) (by decide) (by decide +kernel)) .nil) (by
        decide +kernel)

/-- The small factors of the host with their lists. -/
noncomputable def small : List SmallFactor := [
  ⟨.mass [1, 1] 0, 16, small0⟩,
  ⟨.mass [1, 1] 1, 16, small1⟩,
  ⟨.mass [2, 2] 0, 16, small8⟩,
  ⟨.mass [2, 2] 1, 16, small9⟩,
  ⟨.mass [2, 3, 2, 3] 0, 16, small10⟩,
  ⟨.mass [2, 3, 3, 2] 0, 16, small12⟩,
  ⟨.mass [3, 3] 0, 16, small14⟩,
  ⟨.mass [3, 3] 1, 16, small15⟩,
  ⟨.vertex false [0, 0] 1 0 0, 16, small17⟩,
  ⟨.vertex false [0, 0] 1 0 1, 16, small18⟩,
  ⟨.vertex false [0, 0] 1 1 0, 16, small20⟩,
  ⟨.vertex false [0, 1, 0, 1] 1 0 0, 16, small23⟩,
  ⟨.vertex false [0, 1, 0, 1] 2 0 0, 16, small26⟩,
  ⟨.vertex false [0, 1, 0, 1] 3 0 0, 16, small29⟩,
  ⟨.vertex false [0, 1, 1, 0] 1 0 0, 16, small42⟩,
  ⟨.vertex false [0, 1, 1, 0] 2 0 0, 16, small45⟩,
  ⟨.vertex false [0, 1, 1, 0] 3 0 0, 16, small48⟩,
  ⟨.vertex false [1, 1] 1 0 0, 16, small61⟩,
  ⟨.vertex true [0, 0] 1 0 1, 64, small71⟩,
  ⟨.vertex true [0, 0] 1 0 2, 64, small72⟩,
  ⟨.vertex true [0, 0] 1 1 0, 64, small74⟩,
  ⟨.vertex true [0, 0] 1 2 0, 64, small77⟩,
  ⟨.vertex true [1, 1] 1 0 0, 64, small150⟩,
  ⟨.vertex true [1, 1] 1 0 1, 64, small151⟩,
  ⟨.vertex true [1, 1] 1 1 0, 64, small153⟩,
  ⟨.vertex true [1, 1] 1 1 1, 64, small154⟩,
  ⟨.vertex true [2, 2] 1 0 0, 64, small194⟩,
  ⟨.vertex true [2, 2] 1 0 1, 64, small195⟩,
  ⟨.vertex true [2, 2] 1 1 0, 64, small196⟩,
  ⟨.vertex true [2, 3, 3, 2] 1 0 0, 64, small200⟩,
  ⟨.vertex true [2, 3, 3, 2] 2 0 0, 64, small201⟩,
  ⟨.vertex true [2, 3, 3, 2] 3 0 0, 64, small202⟩,
  ⟨.vertex true [3, 3] 1 0 0, 64, small203⟩]
/-- The lists have their values. -/
theorem small_holds (d : ℝ) : ∀ s ∈ small, s.Holds (hostPhotons 0) (hostDots 0) d :=
  holds_cons (small0_value d) <|
  holds_cons (small1_value d) <|
  holds_cons (small8_value d) <|
  holds_cons (small9_value d) <|
  holds_cons (small10_value d) <|
  holds_cons (small12_value d) <|
  holds_cons (small14_value d) <|
  holds_cons (small15_value d) <|
  holds_cons (small17_value d) <|
  holds_cons (small18_value d) <|
  holds_cons (small20_value d) <|
  holds_cons (small23_value d) <|
  holds_cons (small26_value d) <|
  holds_cons (small29_value d) <|
  holds_cons (small42_value d) <|
  holds_cons (small45_value d) <|
  holds_cons (small48_value d) <|
  holds_cons (small61_value d) <|
  holds_cons (small71_value d) <|
  holds_cons (small72_value d) <|
  holds_cons (small74_value d) <|
  holds_cons (small77_value d) <|
  holds_cons (small150_value d) <|
  holds_cons (small151_value d) <|
  holds_cons (small153_value d) <|
  holds_cons (small154_value d) <|
  holds_cons (small194_value d) <|
  holds_cons (small195_value d) <|
  holds_cons (small196_value d) <|
  holds_cons (small200_value d) <|
  holds_cons (small201_value d) <|
  holds_cons (small202_value d) <|
  holds_cons (small203_value d) <|
  holds_nil
end

end QED.FourLoop.GroupV.OtherFive.Host0
