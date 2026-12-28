/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Target.Moves0
public import QED.FourLoop.LoopC.NumC.Target.Moves1
public import QED.FourLoop.LoopC.NumC.Target.Moves2
public import QED.FourLoop.LoopC.NumC.Target.Moves3

/-!
# The table of moves for the target of group IV(c)

* `mvOne`, `mvOne_ok`: the table, and that it passes the test for the changes `chOne`.

The number of a move has the number of the change in its lowest 10 bits. This file was written by a
program.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.LoopC.NumC.Target

/-- **The table of moves.** -/
noncomputable def mvOne : MTab :=
  .nd (.nd (.nd (.nd mv0 mv8) (.nd mv4 mv12)) (.nd (.nd mv2 mv10) (.nd mv6 mv14))) (.nd (.nd
    (.nd mv1 mv9) (.nd mv5 mv13)) (.nd (.nd mv3 mv11) (.nd mv7 mv15)))

/-- **The table passes the test.** -/
theorem mvOne_ok : mvOne.ok 14 8 false chOne = true :=
  have h {l r : MTab} (hl : l.ok 14 8 false chOne = true) (hr : r.ok 14 8 false chOne = true) :
      (MTab.nd l r).ok 14 8 false chOne = true := by rw [MTab.ok, hl, hr]; rfl
  h (h (h (h mv0_ok mv8_ok) (h mv4_ok mv12_ok)) (h (h mv2_ok mv10_ok) (h mv6_ok mv14_ok))) (h
    (h (h mv1_ok mv9_ok) (h mv5_ok mv13_ok)) (h (h mv3_ok mv11_ok) (h mv7_ok mv15_ok)))

end QED.FourLoop.LoopC.NumC.Target

end
