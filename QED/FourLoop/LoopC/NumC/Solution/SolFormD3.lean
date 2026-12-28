/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Long.System2.Vanish0
public import QED.FourLoop.LoopC.NumC.System4.Vanish0
public import QED.FourLoop.LoopC.NumC.System6.Vanish0
public import QED.FourLoop.LoopC.NumC.Solution.SolTab
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion4
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion6
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion10
public import QED.FourLoop.LoopB.SolvedDerived

/-!
# The forms of the rows from two equations for one derivative, part 3

Two tables have an equation for the derivative of the same function. The stored forms are the
combinations without the derivative.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

theorem form_derived218 :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 218) :=
  Bits.of_cmb (B := 12) (D := 5) (M := 223)
    (l := [1251, 1517, 2550, 3366, 3734, 3775, 3975, 4245])
    (c := [([0, 0, -24, 8], Form.cols (LoopB.Passage.grow Long.System2.K K (digit16 map10))
      (Long.System2.tab.d218.full Long.System2.K 223 Long.System2.tab)), ([3, -7, 10],
      Form.cols (LoopB.Passage.grow System4.K K (digit16 map4)) (System4.tab.x718.full
      System4.K N System4.tab))])
    218 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion10.vanishes_cols Long.System2.d218_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem form_derived220 :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 220) :=
  Bits.of_cmb (B := 14) (D := 5) (M := 223)
    (l := [1251, 1517, 2550, 3366, 3734, 3775, 3979, 4004, 4247])
    (c := [([0, 96, -128, 32], Form.cols (LoopB.Passage.grow Long.System2.K K (digit16 map10))
      (Long.System2.tab.d220.full Long.System2.K 223 Long.System2.tab)), ([-21, 15],
      Form.cols (LoopB.Passage.grow System4.K K (digit16 map4)) (System4.tab.x718.full
      System4.K N System4.tab))])
    220 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion10.vanishes_cols Long.System2.d220_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem form_derived221 :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 221) :=
  Bits.of_cmb (B := 13) (D := 5) (M := 223)
    (l := [1251, 1517, 2550, 2952, 2953, 3366, 3734, 3775, 4248])
    (c := [([0, 48, -64, 16], Form.cols (LoopB.Passage.grow Long.System2.K K (digit16 map10))
      (Long.System2.tab.d221.full Long.System2.K 223 Long.System2.tab)), ([3, -14, 5],
      Form.cols (LoopB.Passage.grow System4.K K (digit16 map4)) (System4.tab.x718.full
      System4.K N System4.tab))])
    221 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion10.vanishes_cols Long.System2.d221_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem form_derived222 :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 222) :=
  Bits.of_cmb (B := 10) (D := 4) (M := 223)
    (l := [337, 352, 353, 359, 812, 826, 861, 1251, 1517, 2550, 2787, 3354, 3366, 3385, 3568,
      3614, 3615, 3616, 3618, 3734, 3775, 4005, 4015, 4249])
    (c := [([2, -4, 2], Form.cols (LoopB.Passage.grow Long.System2.K K (digit16 map10))
      (Long.System2.tab.d222.full Long.System2.K 223 Long.System2.tab)), ([-1], Form.cols
      (LoopB.Passage.grow System4.K K (digit16 map4)) (System4.tab.x718.full System4.K N
      System4.tab)), ([1], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6))
      (System6.tab.x774.full System6.K N System6.tab))])
    222 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion10.vanishes_cols Long.System2.d222_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.x774_vanishes
            (by decide +kernel),
          fun _ h => absurd h List.not_mem_nil⟩⟩⟩)

theorem formD3 :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor (Nat.shiftLeft 1 218) (Nat.shiftLeft 1 220)) (Nat.lor (Nat.shiftLeft 1
        221) (Nat.shiftLeft 1 222))) :=
  (((form_derived218)).or
    ((form_derived220))).or
    (((form_derived221)).or
    ((form_derived222)))

end QED.FourLoop.LoopC.NumC.Solution
