/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.Host0.Sum
public import QED.FourLoop.GroupV.OtherFive.Host1.Sum
public import QED.FourLoop.GroupV.OtherFive.Host2.Sum
public import QED.FourLoop.GroupV.OtherFive.Host3.Sum
public import QED.FourLoop.GroupV.OtherFive.Host4.Sum
public import QED.FourLoop.GroupV.OtherFive.Host5.Sum
public import QED.FourLoop.GroupV.OtherFive.Host6.Sum
public import QED.FourLoop.GroupV.OtherFive.Host7.Sum
public import QED.FourLoop.GroupV.OtherFive.Host8.Sum
public import QED.FourLoop.GroupV.OtherFive.Host9.Sum
public import QED.FourLoop.GroupV.OtherFive.Host10.Sum
public import QED.FourLoop.GroupV.OtherFive.Host11.Sum
public import QED.FourLoop.GroupV.OtherFive.Host12.Sum
public import QED.FourLoop.GroupV.OtherFive.Host13.Sum
public import QED.FourLoop.GroupV.OtherFive.Host14.Sum
public import QED.FourLoop.GroupV.OtherFive.Host15.Sum
public import QED.FourLoop.GroupV.OtherFive.Host16.Sum

/-!
# The traces of the sets 1, 2, 4, 5 and 6 as one stored sum

`hostSum`: on each of the 17 hosts the terms of the five sets add up to the stored target;
`isStoredSum`: **the terms of the five sets are the stored sum `otherFiveTarget`**.
-/

@[expose] public section

open QED.FourLoop.GroupV.TraceLabels

namespace QED.FourLoop.GroupV.OtherFive

/-- The sum over each host. -/
theorem hostSum (k : Fin 17) (d : ℝ) :
    ((otherFiveTerms.filter fun κ => κ.1 = k).map fun κ =>
        Word.termLabels (Word.hostPhotons κ.1) (hostDots κ.1) d κ.2).sum =
      targetOnHost hostLabels otherFiveTarget.coefficientsOf (fun _ => [1]) k d := by
  fin_cases k
  exacts [Host0.sum_termLabels d, Host1.sum_termLabels d, Host2.sum_termLabels d,
    Host3.sum_termLabels d, Host4.sum_termLabels d, Host5.sum_termLabels d,
    Host6.sum_termLabels d, Host7.sum_termLabels d, Host8.sum_termLabels d,
    Host9.sum_termLabels d, Host10.sum_termLabels d, Host11.sum_termLabels d,
    Host12.sum_termLabels d, Host13.sum_termLabels d, Host14.sum_termLabels d,
    Host15.sum_termLabels d, Host16.sum_termLabels d]
/-- **The terms of the five sets are the stored sum.** -/
theorem isStoredSum : Word.IsStoredSum Word.hostPhotons hostDots otherFiveTerms
    (targetOnHost hostLabels otherFiveTarget.coefficientsOf fun _ => [1]) :=
  fun d k => hostSum k d

end QED.FourLoop.GroupV.OtherFive
