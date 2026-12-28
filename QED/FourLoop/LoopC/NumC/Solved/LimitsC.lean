/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solved.Relations
public import QED.FourLoop.LoopC.NumC.Solved.CombinedLimits0
public import QED.FourLoop.LoopC.NumC.Solved.CombinedLimits1
public import QED.FourLoop.LoopC.NumC.Solved.CombinedLimits2
public import QED.FourLoop.LoopC.NumC.Solved.CombinedLimits3

/-!
# The combinations in the tables of the relations tend to zero
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Solved

open QED.FourLoop.LoopC.NumC QED.FourLoop.LoopB QED.FourLoop.LoopB.NumberB
open QED.FourLoop.LoopB.Families QED.FourLoop.LoopB.Passage QED.FourLoop.Passage

variable {bad : Finset ℝ}

theorem F.limitsC :
    Range (fun i => ((F.rel i).form C.col).Vanishes bad
      fun d x c => Solution.value d x (T.back c)) 3451 3502 := by
  refine GroupData.range_cons (show ((F.rel 3451).form C.col).Vanishes bad _ from
    C.lim25) ?_
  refine GroupData.range_cons (show ((F.rel 3452).form C.col).Vanishes bad _ from
    C.lim49) ?_
  refine GroupData.range_cons (show ((F.rel 3453).form C.col).Vanishes bad _ from
    C.lim34) ?_
  refine GroupData.range_cons (show ((F.rel 3454).form C.col).Vanishes bad _ from
    C.lim12) ?_
  refine GroupData.range_cons (show ((F.rel 3455).form C.col).Vanishes bad _ from
    C.lim21) ?_
  refine GroupData.range_cons (show ((F.rel 3456).form C.col).Vanishes bad _ from
    C.lim50) ?_
  refine GroupData.range_cons (show ((F.rel 3457).form C.col).Vanishes bad _ from
    C.lim24) ?_
  refine GroupData.range_cons (show ((F.rel 3458).form C.col).Vanishes bad _ from
    C.lim38) ?_
  refine GroupData.range_cons (show ((F.rel 3459).form C.col).Vanishes bad _ from
    C.lim46) ?_
  refine GroupData.range_cons (show ((F.rel 3460).form C.col).Vanishes bad _ from
    C.lim2) ?_
  refine GroupData.range_cons (show ((F.rel 3461).form C.col).Vanishes bad _ from
    C.lim33) ?_
  refine GroupData.range_cons (show ((F.rel 3462).form C.col).Vanishes bad _ from
    C.lim16) ?_
  refine GroupData.range_cons (show ((F.rel 3463).form C.col).Vanishes bad _ from
    C.lim26) ?_
  refine GroupData.range_cons (show ((F.rel 3464).form C.col).Vanishes bad _ from
    C.lim0) ?_
  refine GroupData.range_cons (show ((F.rel 3465).form C.col).Vanishes bad _ from
    C.lim5) ?_
  refine GroupData.range_cons (show ((F.rel 3466).form C.col).Vanishes bad _ from
    C.lim7) ?_
  refine GroupData.range_cons (show ((F.rel 3467).form C.col).Vanishes bad _ from
    C.lim10) ?_
  refine GroupData.range_cons (show ((F.rel 3468).form C.col).Vanishes bad _ from
    C.lim11) ?_
  refine GroupData.range_cons (show ((F.rel 3469).form C.col).Vanishes bad _ from
    C.lim14) ?_
  refine GroupData.range_cons (show ((F.rel 3470).form C.col).Vanishes bad _ from
    C.lim40) ?_
  refine GroupData.range_cons (show ((F.rel 3471).form C.col).Vanishes bad _ from
    C.lim18) ?_
  refine GroupData.range_cons (show ((F.rel 3472).form C.col).Vanishes bad _ from
    C.lim44) ?_
  refine GroupData.range_cons (show ((F.rel 3473).form C.col).Vanishes bad _ from
    C.lim31) ?_
  refine GroupData.range_cons (show ((F.rel 3474).form C.col).Vanishes bad _ from
    C.lim15) ?_
  refine GroupData.range_cons (show ((F.rel 3475).form C.col).Vanishes bad _ from
    C.lim20) ?_
  refine GroupData.range_cons (show ((F.rel 3476).form C.col).Vanishes bad _ from
    C.lim27) ?_
  refine GroupData.range_cons (show ((F.rel 3477).form C.col).Vanishes bad _ from
    C.lim30) ?_
  refine GroupData.range_cons (show ((F.rel 3478).form C.col).Vanishes bad _ from
    C.lim28) ?_
  refine GroupData.range_cons (show ((F.rel 3479).form C.col).Vanishes bad _ from
    C.lim41) ?_
  refine GroupData.range_cons (show ((F.rel 3480).form C.col).Vanishes bad _ from
    C.lim4) ?_
  refine GroupData.range_cons (show ((F.rel 3481).form C.col).Vanishes bad _ from
    C.lim48) ?_
  refine GroupData.range_cons (show ((F.rel 3482).form C.col).Vanishes bad _ from
    C.lim13) ?_
  refine GroupData.range_cons (show ((F.rel 3483).form C.col).Vanishes bad _ from
    C.lim3) ?_
  refine GroupData.range_cons (show ((F.rel 3484).form C.col).Vanishes bad _ from
    C.lim6) ?_
  refine GroupData.range_cons (show ((F.rel 3485).form C.col).Vanishes bad _ from
    C.lim22) ?_
  refine GroupData.range_cons (show ((F.rel 3486).form C.col).Vanishes bad _ from
    C.lim23) ?_
  refine GroupData.range_cons (show ((F.rel 3487).form C.col).Vanishes bad _ from
    C.lim29) ?_
  refine GroupData.range_cons (show ((F.rel 3488).form C.col).Vanishes bad _ from
    C.lim47) ?_
  refine GroupData.range_cons (show ((F.rel 3489).form C.col).Vanishes bad _ from
    C.lim35) ?_
  refine GroupData.range_cons (show ((F.rel 3490).form C.col).Vanishes bad _ from
    C.lim17) ?_
  refine GroupData.range_cons (show ((F.rel 3491).form C.col).Vanishes bad _ from
    C.lim42) ?_
  refine GroupData.range_cons (show ((F.rel 3492).form C.col).Vanishes bad _ from
    C.lim43) ?_
  refine GroupData.range_cons (show ((F.rel 3493).form C.col).Vanishes bad _ from
    C.lim32) ?_
  refine GroupData.range_cons (show ((F.rel 3494).form C.col).Vanishes bad _ from
    C.lim1) ?_
  refine GroupData.range_cons (show ((F.rel 3495).form C.col).Vanishes bad _ from
    C.lim8) ?_
  refine GroupData.range_cons (show ((F.rel 3496).form C.col).Vanishes bad _ from
    C.lim9) ?_
  refine GroupData.range_cons (show ((F.rel 3497).form C.col).Vanishes bad _ from
    C.lim36) ?_
  refine GroupData.range_cons (show ((F.rel 3498).form C.col).Vanishes bad _ from
    C.lim37) ?_
  refine GroupData.range_cons (show ((F.rel 3499).form C.col).Vanishes bad _ from
    C.lim39) ?_
  refine GroupData.range_cons (show ((F.rel 3500).form C.col).Vanishes bad _ from
    C.lim45) ?_
  refine GroupData.range_cons (show ((F.rel 3501).form C.col).Vanishes bad _ from
    C.lim19) ?_
  exact GroupData.range_nil 3502

theorem F.limitsCB (hh8 : headsBad System8.heads ⊆ bad) :
    Range (fun i => ((F.rel i).form CB.col).Vanishes bad
      fun d x c => Solution.value d x (T.back c)) 3502 3503 := by
  refine GroupData.range_cons (show ((F.rel 3502).form CB.col).Vanishes bad _ from
    CB.lim0 hh8) ?_
  exact GroupData.range_nil 3503


theorem D.limitsCD :
    Range (fun i => ((D.rel i).form CD.col).Vanishes bad
      fun d x c => Solution.value d x (T.back c)) 195 221 := by
  refine GroupData.range_cons (show ((D.rel 195).form CD.col).Vanishes bad _ from
    CD.lim0) ?_
  refine GroupData.range_cons (show ((D.rel 196).form CD.col).Vanishes bad _ from
    CD.lim12) ?_
  refine GroupData.range_cons (show ((D.rel 197).form CD.col).Vanishes bad _ from
    CD.lim13) ?_
  refine GroupData.range_cons (show ((D.rel 198).form CD.col).Vanishes bad _ from
    CD.lim1) ?_
  refine GroupData.range_cons (show ((D.rel 199).form CD.col).Vanishes bad _ from
    CD.lim2) ?_
  refine GroupData.range_cons (show ((D.rel 200).form CD.col).Vanishes bad _ from
    CD.lim3) ?_
  refine GroupData.range_cons (show ((D.rel 201).form CD.col).Vanishes bad _ from
    CD.lim4) ?_
  refine GroupData.range_cons (show ((D.rel 202).form CD.col).Vanishes bad _ from
    CD.lim5) ?_
  refine GroupData.range_cons (show ((D.rel 203).form CD.col).Vanishes bad _ from
    CD.lim6) ?_
  refine GroupData.range_cons (show ((D.rel 204).form CD.col).Vanishes bad _ from
    CD.lim14) ?_
  refine GroupData.range_cons (show ((D.rel 205).form CD.col).Vanishes bad _ from
    CD.lim7) ?_
  refine GroupData.range_cons (show ((D.rel 206).form CD.col).Vanishes bad _ from
    CD.lim8) ?_
  refine GroupData.range_cons (show ((D.rel 207).form CD.col).Vanishes bad _ from
    CD.lim9) ?_
  refine GroupData.range_cons (show ((D.rel 208).form CD.col).Vanishes bad _ from
    CD.lim10) ?_
  refine GroupData.range_cons (show ((D.rel 209).form CD.col).Vanishes bad _ from
    CD.lim11) ?_
  refine GroupData.range_cons (show ((D.rel 210).form CD.col).Vanishes bad _ from
    CD.lim15) ?_
  refine GroupData.range_cons (show ((D.rel 211).form CD.col).Vanishes bad _ from
    CD.lim16) ?_
  refine GroupData.range_cons (show ((D.rel 212).form CD.col).Vanishes bad _ from
    CD.lim17) ?_
  refine GroupData.range_cons (show ((D.rel 213).form CD.col).Vanishes bad _ from
    CD.lim18) ?_
  refine GroupData.range_cons (show ((D.rel 214).form CD.col).Vanishes bad _ from
    CD.lim19) ?_
  refine GroupData.range_cons (show ((D.rel 215).form CD.col).Vanishes bad _ from
    CD.lim20) ?_
  refine GroupData.range_cons (show ((D.rel 216).form CD.col).Vanishes bad _ from
    CD.lim21) ?_
  refine GroupData.range_cons (show ((D.rel 217).form CD.col).Vanishes bad _ from
    CD.lim22) ?_
  refine GroupData.range_cons (show ((D.rel 218).form CD.col).Vanishes bad _ from
    CD.lim23) ?_
  refine GroupData.range_cons (show ((D.rel 219).form CD.col).Vanishes bad _ from
    CD.lim24) ?_
  refine GroupData.range_cons (show ((D.rel 220).form CD.col).Vanishes bad _ from
    CD.lim25) ?_
  exact GroupData.range_nil 221

theorem D.limitsCE (hh8 : headsBad System8.heads ⊆ bad) :
    Range (fun i => ((D.rel i).form CE.col).Vanishes bad
      fun d x c => Solution.value d x (T.back c)) 221 223 := by
  refine GroupData.range_cons (show ((D.rel 221).form CE.col).Vanishes bad _ from
    CE.lim1 hh8) ?_
  refine GroupData.range_cons (show ((D.rel 222).form CE.col).Vanishes bad _ from
    CE.lim0 hh8) ?_
  exact GroupData.range_nil 223


end QED.FourLoop.LoopC.NumC.Solved
