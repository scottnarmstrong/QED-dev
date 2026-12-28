/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System.TablesOk
public import QED.FourLoop.LoopC.NumC.System.BigTablesOk
public import QED.FourLoop.LoopC.NumC.System.TopTablesOk
public import QED.FourLoop.LoopC.NumC.System.Conv
public import QED.FourLoop.LoopC.NumC.System.LabelConv
public import QED.FourLoop.LoopC.Moves.All
public import QED.FourLoop.LoopB.LabelDerived
public import QED.FourLoop.LoopB.LabelHeadSet

/-!
# The tables of the system are ready for the equations at `d = 4`
-/

@[expose] public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC.System

theorem tab_ready : tab.Ready N label conv.has :=
  ⟨le_K, conv_has, label_conv, ⟨_, tab_ok⟩,
    ⟨_, QED.FourLoop.LoopC.Moves.maps_good, QED.FourLoop.LoopC.Moves.mv_ok⟩⟩

theorem big_ready : big.Ready N label conv.has :=
  ⟨le_K, conv_has, label_conv, ⟨_, big_ok⟩,
    ⟨_, QED.FourLoop.LoopC.Moves.maps_good, QED.FourLoop.LoopC.Moves.mv_ok⟩⟩

theorem top_ready : top.Ready N label conv.has :=
  ⟨le_K, conv_has, label_conv, ⟨_, top_ok⟩,
    ⟨_, QED.FourLoop.LoopC.Moves.maps_good, QED.FourLoop.LoopC.Moves.mv_ok⟩⟩

/-- The values of the functions, and in the columns from `K` on those of the derivatives. -/
noncomputable abbrev value : ℝ → ℝ → ℕ → ℝ := extVal (fun j => one (label j)) N

end QED.FourLoop.LoopC.NumC.System
