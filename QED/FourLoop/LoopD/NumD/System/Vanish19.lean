/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.System.Ready
public import QED.FourLoop.LoopB.LabelProved
public meta import QED.FourLoop.LoopB.LabelProved
public import QED.FourLoop.LoopD.NumD.System.Rows24
public import QED.FourLoop.LoopD.NumD.System.Rows25

/-!
# The relations of the certificates at `d = 4`, part 19

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopD.NumD.System

system_vanishes tab "
r12327-12328 r12330-12331 r12333 r12335-12336 r12340 r12342 r12344 r12349-12350 r12352 r12356
r12358 r12360-12362 r12364 r12366-12378 r12380-12386 r12388 r12390-12397 r12402-12403 r12405
r12408-12410 r12413-12415 r12417-12424 r12429-12430 r12432 r12435-12438 r12441 r12451 r12466
r12468-12469 r12471 r12474-12480 r12482 r12484 r12487 r12491 r12493-12497 r12499-12511 r12515
r12520 r12522-12523 r12527 r12529-12530 r12535 r12537-12538 r12541 r12544-12545 r12548-12550
r12552 r12555 r12557 r12560 r12564 r12569 r12574 r12579 r12582-12584 r12587-12588 r12590-12595
r12599 r12601-12603 r12605 r12608-12617 r12621 r12623-12629 r12631-12634 r12636-12638 r12640-12644
r12646-12647 r12649-12651 r12653-12663 r12665-12673 r12675-12677 r12680-12682 r12686-12689
r12692-12694 r12696 r12698 r12700-12702 r12704-12706 r12708-12710 r12714-12730 r12733-12734 r12736
r12741-12743 r12745"

end QED.FourLoop.LoopD.NumD.System
