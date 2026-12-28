/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.Labels
public import QED.FourLoop.LoopA.ConvLists0
public import QED.FourLoop.LoopA.ConvLists1
public meta import QED.FourLoop.LoopA.ConvText

/-!
# The 57 functions converge

* `label_conv`: the labels of the functions pass the test of the convergence at `d = 4`;
* `label_seeds`: they have the form for which the derivative in `T` is a combination of labels.
-/

@[expose] public section

namespace QED.FourLoop.LoopA

open QED.FourLoop.LoopA.Families QED.FourLoop.LoopB QED.FourLoop.LoopB.NumberB

mass_conv_fast fnConv "
0x66666977777777 0x166666977777777 0x66666967877777 0x66666977767777 0x166666978677777
0x66666966977777 0x66666987767777 0x66666977777776 0x66666977777677 0x66666977877677
0x66666977777767 0x66666977877767 0x66666977768776 0x166666977777677 0x166666977777687
0x66666977786677 0x66666976877677 0x66666977777768 0x166666966977777 0x166666967877776
0x166666977787677 0x166666977777767 0x66666977777678 0x166666977877676 0x66666976867777
0x66666977867776 0x66666967886677 0x66666978776677 0x66666967886678 0x66666987767677
0x66666986867677 0x66666976878677 0x66666976876678 0x66666976976678 0x66666976888667
0x66666978687667 0x66666978796667 0x66666967877776 0x66666977767778 0x66666967878776
0x66666966986678 0x66666976866778 0x66666966987677 0x66666966998667 0x66666987766678
0x66666977877676 0x66666968887676 0x66666976887668 0x66666968896676 0x6666697868666a
0x66666988686667 0x66666986866678 0x66666978686668 0x66666978686669 0x66666968886676
0x66666967896668 0x66666966996669"

theorem fnConv_has : ∀ j : Fin 57, fnConv.has (label j) = true := by decide +kernel

/-- **The labels of all functions converge.** -/
theorem label_conv (j : Fin 57) : convLab (label j) = true := fnConv_all.convLab _ (fnConv_has j)

theorem label_seeds : ∀ j : Fin 57, seedsOk (one (label j)) = true := by decide +kernel

end QED.FourLoop.LoopA

end
