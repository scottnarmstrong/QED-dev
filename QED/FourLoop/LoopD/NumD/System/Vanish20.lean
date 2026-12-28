/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.System.Ready
public import QED.FourLoop.LoopB.LabelProved
public meta import QED.FourLoop.LoopB.LabelProved
public import QED.FourLoop.LoopD.NumD.System.Rows25
public import QED.FourLoop.LoopD.NumD.System.Rows26

/-!
# The relations of the certificates at `d = 4`, part 20

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopD.NumD.System

system_vanishes tab "
r12746 r12748-12750 r12754-12761 r12763 r12778 r12781 r12783 r12786-12787 r12789 r12791 r12793
r12795-12797 r12799-12802 r12804-12806 r12808-12814 r12816-12819 r12833-12834 r12839-12860
r12862-12870 r12872-12874 r12876-12883 r12885-12888 r12894 r12903 r12905 r12907-12912 r12914-12922
r12928-12929 r12931-12933 r12938 r12940 r12942 r12944-12952 r12954 r12956 r12958-12966 r12968
r12970 r12975-12976 r12979-12980 r12983 r12986 r12991-12992 r12996 r12998-12999 r13001-13006
r13008-13016 r13022-13025 r13027-13031 r13034-13035 r13043 r13046 r13048-13049 r13051 r13053-13055
r13058-13061 r13064-13066 r13069-13073 r13075 r13078-13080 r13084 r13087-13088 r13090-13092
r13095-13096 r13098 r13100 r13102 r13104-13107 r13109-13112 r13114 r13117-13122 r13128
r13133-13134 r13141 r13144 r13148-13149 r13151 r13156 r13163-13164 r13168 r13170-13171 r13173
r13175-13176 r13178-13182 r13186-13187 r13189"

end QED.FourLoop.LoopD.NumD.System
