/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.TablesOk
public import QED.FourLoop.LoopB.NumB.System.BigTablesOk
public import QED.FourLoop.LoopB.NumB.System.WideTablesOk
public import QED.FourLoop.LoopB.NumB.System.AddTablesOk
public import QED.FourLoop.LoopB.NumB.System.AddConv
public import QED.FourLoop.LoopB.NumB.System.AddMaps
public import QED.FourLoop.LoopB.NumB.System.Conv
public import QED.FourLoop.LoopB.NumB.System.LabelConv
public import QED.FourLoop.LoopB.NumB.System.Maps
public import QED.FourLoop.LoopB.LabelDerived

/-!
# The tables of the system are ready for the equations at `d = 4`
-/

@[expose] public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopB.NumB.System

theorem tab_ready : tab.Ready N label conv.has :=
  ⟨le_K, conv_has, label_conv, ⟨_, tab_ok⟩, ⟨_, maps_good, mv_ok⟩⟩

theorem tab_add_ready : tab.Ready N label add_conv.has :=
  ⟨le_K, add_conv_has, label_conv, ⟨_, tab_ok⟩, ⟨_, maps_good, mv_ok⟩⟩

theorem big_ready : big.Ready N label conv.has :=
  ⟨le_K, conv_has, label_conv, ⟨_, big_ok⟩, ⟨_, maps_good, mv_ok⟩⟩

theorem big_add_ready : big.Ready N label add_conv.has :=
  ⟨le_K, add_conv_has, label_conv, ⟨_, big_ok⟩, ⟨_, maps_good, mv_ok⟩⟩

theorem wide_add_ready : wide.Ready N label add_conv.has :=
  ⟨le_K, add_conv_has, label_conv, ⟨_, wide_ok⟩, ⟨_, maps_good, mv_ok⟩⟩

theorem add_ready : add.Ready N label conv.has :=
  ⟨le_K, conv_has, label_conv, ⟨_, add_ok⟩, ⟨_, add_maps_good, add_mv_ok⟩⟩

theorem add_add_ready : add.Ready N label add_conv.has :=
  ⟨le_K, add_conv_has, label_conv, ⟨_, add_ok⟩, ⟨_, add_maps_good, add_mv_ok⟩⟩

/-- The values of the functions, and in the columns from `K` on those of the derivatives. -/
noncomputable abbrev value : ℝ → ℝ → ℕ → ℝ := extVal (fun j => one (label j)) N

end QED.FourLoop.LoopB.NumB.System
