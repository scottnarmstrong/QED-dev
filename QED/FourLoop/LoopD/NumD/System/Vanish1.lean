/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.System.Ready
public import QED.FourLoop.LoopB.LabelProved
public meta import QED.FourLoop.LoopB.LabelProved
public import QED.FourLoop.LoopD.NumD.System.Rows3
public import QED.FourLoop.LoopD.NumD.System.Rows4
public import QED.FourLoop.LoopD.NumD.System.Rows5

/-!
# The relations of the certificates at `d = 4`, part 1

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopD.NumD.System

system_vanishes tab "
p534-626 r297 r299-300 r306 r310-312 r314-316 r318-319 r324-325 r328-329 r333 r336-338 r341 r343
r345 r349 r352 r355 r357 r359-360 r363 r365 r367 r370 r372 r374-375 r382 r384-390 r392 r396 r403
r405-406 r412 r414-416 r418-419 r422 r424 r426 r428 r430 r436 r441 r447 r452-453 r459 r462-463
r466 r469-470 r472 r475 r479 r481 r484 r487-489 r494 r497-498 r500 r503 r507-509 r514-515 r518
r522 r524-525 r527 r535-536 r548 r555 r558 r560-561 r563 r565-567 r570 r572 r574 r577-578 r581-582
r586 r588 r591 r595 r597-599 r602 r606 r609 r616-617 r619-620 r627 r630 r639 r642 r649-653
r655-659 r670 r673 r675 r678 r681 r688 r691-693 r696 r701 r703-706 r713 r716"

end QED.FourLoop.LoopD.NumD.System
