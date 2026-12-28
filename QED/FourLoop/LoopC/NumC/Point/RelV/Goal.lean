/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceLists

/-!
# The combination of labels for the coupled functions at `x = 1`

* `terms`: the labels with their coefficients;
* `goal`: the same, packed, with one list for each family;
* `split`: the two are equal up to the order of the labels.

This file was written by a program.
-/

@[expose] public section

open QED.FourLoop.TraceKernel QED.FourLoop.TraceModel

namespace QED.FourLoop.LoopC.NumC.Point.RelV

/-- **The labels with their coefficients.** -/
def terms : List (ℕ × ℤ) := [
  (0x566668868676776, 21), (0x566668878676676, -20), (0x566668776786776, 8),
  (0x566668786786676, 6), (0x766687678776667, 14), (0x566668768786676, -20),
  (0x666676877886676, 8), (0x566668887677676, -10), (0x666686877777676, -4),
  (0x566676877a77666, -120), (0x666676977777676, -8), (0x566668877677676, -1),
  (0x566667888866666, -6), (0x566678676977766, -16), (0x566677766886776, 8),
  (0x566677766786777, -12), (0x666677787696667, 8), (0x566668877767766, 2),
  (0x566668767777776, -2), (0x666688677777766, -6), (0x566678786777666, -2),
  (0x566667886777676, -2), (0x766668877777766, 4), (0x566678787776666, 8),
  (0x566687767776677, -4), (0x766687777777666, 4), (0x566677867777676, 2),
  (0x566687767777667, 2), (0x566688778667667, 4), (0x666687777786676, -16),
  (0x666687777777676, 8), (0x566667876867776, -2), (0x566667877867766, 2),
  (0x566668787776676, -4), (0x566688676877766, 8), (0x666676878876676, 8),
  (0x6666876776a6767, 60), (0x666688677696767, -44), (0x566668887686676, -44),
  (0x566669878676676, -100), (0x566668878776666, 8), (0x566686776886676, -6),
  (0x566668777877766, 8), (0x666686787777667, -8), (0x666678677876767, -8),
  (0x766687677777667, -4), (0x566668768686677, 8), (0x566687768776677, 32),
  (0x566687867776677, 40), (0x666697677777766, 12), (0x766669777777766, 8),
  (0x566688777686667, -16), (0x766666a77787676, -112), (0x566689878667666, -48),
  (0x5666a8766876667, 192), (0x566699778667666, 96), (0x166676877876776, 4),
  (0x166676787786776, 4), (0x166676877786776, 4)]

/-- The labels of the family 1. -/
noncomputable def goal1 : Tab :=
  .cons 3 56 1 10 0x20466676877786776811999d9e1de19dda0466676877876776 <| .nil

/-- The labels of the family 5. -/
noncomputable def goal5 : Tab :=
  .cons 4 56 1 10 0x819999a1e19e199da08666687767867767b1999a21e19d99da1566668868676776 <|
  .cons 4 56 1 10 0x7fd999a21dd9dd9d98866676877a776667d9999a221d9dd9d9ec66668768786676 <|
  .cons 4 56 1 10 0x7d1999ddd99e19dde08666777668867767c1999e19da5ddd99fa66667888866666 <|
  .cons 4 56 1 10 0x7f99999e219ddd9d9fe666787867776667f9999a1d9dddddda0266668877767766 <|
  .cons 4 56 1 10 0x80999a1dd9dddd99e02666778677776767f199a1dd9ddd99de0866678787776666 <|
  .cons 4 56 1 10 0x7f1999a1e1ddd99da02666678778677667f99999e1da19ddda0466688778667667 <|
  .cons 4 56 1 10 0x821999a21e1dd99999c66669878676676751999a221da199da0866688676877766 <|
  .cons 4 56 1 10 0x88199a1dda1dd99de0866668768686677821999a1dde1ddd99fa66686776886676 <|
  .cons 4 56 1 10 0xb0199aa1d9a1d999dd0666898786676667c199a21ddda1999e2866687867776677 <|
  .cons 1 56 1 10 0x26066699778667666 <| .nil

/-- The labels of the family 6. -/
noncomputable def goal6 : Tab :=
  .cons 4 56 1 10 0x821999dde1da5999df8666769777776767f199a1a1ddddd9da0866676877886676 <|
  .cons 4 56 1 10 0x821999da1e21d99da08666877777776767c199a1dddde199d9fa66688677777766 <|
  .cons 4 56 1 10 0x7e1999e19de1d9d9df86668678777766775199a219dda59d9e3c666876776a6767 <|
  .cons 1 56 1 10 0x20c66697677777766 <| .nil

/-- The labels of the family 7. -/
noncomputable def goal7 : Tab :=
  .cons 4 56 1 10 0x7f199a1d9ddddd99e0466687777777666811999a21dddddd9a0e66687678776667 <|
  .cons 2 56 1 10 0x6419999a9dde1d9da0866669777777766 <| .nil

/-- **The packed combination**, one piece for each family. -/
noncomputable def goal : List (ℕ × Tab) := [(1, goal1), (5, goal5), (6, goal6), (7, goal7)]

/-- The packed combination has the labels of `terms`. -/
theorem split : ((List.range 4).flatMap fun i => packTarget [goal.getD i (0, .nil)]).Perm
    (terms.map fun q => (q.1, [(0, 0, q.2)])) := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.Point.RelV

end
