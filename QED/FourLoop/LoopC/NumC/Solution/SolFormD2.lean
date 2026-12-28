/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Long.System.Vanish0
public import QED.FourLoop.LoopC.NumC.Long.System2.Vanish0
public import QED.FourLoop.LoopC.NumC.System.Vanish0
public import QED.FourLoop.LoopC.NumC.System4.Vanish0
public import QED.FourLoop.LoopC.NumC.System6.Vanish0
public import QED.FourLoop.LoopC.NumC.Solution.SolTab
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion1
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion4
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion6
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion9
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion10
public import QED.FourLoop.LoopB.SolvedDerived

/-!
# The forms of the rows from two equations for one derivative, part 2

Two tables have an equation for the derivative of the same function. The stored forms are the
combinations without the derivative.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

theorem form_derived150 :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 150) :=
  Bits.of_cmb (B := 9) (D := 3) (M := 223)
    (l := [479, 519, 528, 1251, 1517, 2550, 3366, 3734, 3775, 4177])
    (c := [([0, 2], Form.cols (LoopB.Passage.grow System.K K (digit16 map1))
      (System.tab.d150.full System.K N System.tab)), ([3], Form.cols (LoopB.Passage.grow
      System4.K K (digit16 map4)) (System4.tab.x718.full System4.K N System4.tab))])
    150 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d150_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem form_derived211 :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 211) :=
  Bits.of_cmb (B := 10) (D := 4) (M := 223)
    (l := [1251, 1517, 2459, 2460, 2550, 3366, 3734, 3775, 3834, 4238])
    (c := [([0, 0, 8], Form.cols (LoopB.Passage.grow Long.System.K K (digit16 map9))
      (Long.System.tab.d211.full Long.System.K 216 Long.System.tab)), ([1, -3], Form.cols
      (LoopB.Passage.grow System4.K K (digit16 map4)) (System4.tab.x718.full System4.K N
      System4.tab))])
    211 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion9.vanishes_cols Long.System.d211_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem form_derived212 :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 212) :=
  Bits.of_cmb (B := 16) (D := 6) (M := 223)
    (l := [337, 352, 353, 359, 812, 826, 861, 1251, 1517, 2550, 2787, 3354, 3366, 3385, 3568,
      3614, 3615, 3616, 3618, 3734, 3775, 3901, 3947, 3948, 4239])
    (c := [([0, 0, 32, -64, 32], Form.cols (LoopB.Passage.grow Long.System.K K (digit16 map9))
      (Long.System.tab.d212.full Long.System.K 216 Long.System.tab)), ([16, -19, 24],
      Form.cols (LoopB.Passage.grow System4.K K (digit16 map4)) (System4.tab.x718.full
      System4.K N System4.tab)), ([-28, 39, -32], Form.cols (LoopB.Passage.grow System6.K K
      (digit16 map6)) (System6.tab.x774.full System6.K N System6.tab))])
    212 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion9.vanishes_cols Long.System.d212_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.x774_vanishes
            (by decide +kernel),
          fun _ h => absurd h List.not_mem_nil⟩⟩⟩)

theorem form_derived213 :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 213) :=
  Bits.of_cmb (B := 15) (D := 6) (M := 223)
    (l := [337, 352, 353, 359, 812, 826, 861, 1251, 1517, 2550, 2787, 3354, 3366, 3385, 3568,
      3614, 3615, 3616, 3618, 3734, 3775, 3902, 3903, 3948, 4240])
    (c := [([0, 0, 16, -32, 16], Form.cols (LoopB.Passage.grow Long.System.K K (digit16 map9))
      (Long.System.tab.d213.full Long.System.K 216 Long.System.tab)), ([8, -9, 22],
      Form.cols (LoopB.Passage.grow System4.K K (digit16 map4)) (System4.tab.x718.full
      System4.K N System4.tab)), ([-14, 19, -26], Form.cols (LoopB.Passage.grow System6.K K
      (digit16 map6)) (System6.tab.x774.full System6.K N System6.tab))])
    213 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion9.vanishes_cols Long.System.d213_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.x774_vanishes
            (by decide +kernel),
          fun _ h => absurd h List.not_mem_nil⟩⟩⟩)

theorem form_derived214 :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 214) :=
  Bits.of_cmb (B := 14) (D := 5) (M := 223)
    (l := [337, 352, 353, 359, 812, 826, 861, 1251, 1517, 2550, 2787, 3354, 3366, 3385, 3568,
      3614, 3615, 3616, 3618, 3734, 3775, 3931, 3969, 3970, 4241])
    (c := [([0, 16, -32, 16], Form.cols (LoopB.Passage.grow Long.System.K K (digit16 map9))
      (Long.System.tab.d214.full Long.System.K 216 Long.System.tab)), ([-2, -4, -19, 4],
      Form.cols (LoopB.Passage.grow System4.K K (digit16 map4)) (System4.tab.x718.full
      System4.K N System4.tab)), ([-2, 23], Form.cols (LoopB.Passage.grow System6.K K
      (digit16 map6)) (System6.tab.x774.full System6.K N System6.tab))])
    214 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion9.vanishes_cols Long.System.d214_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.x774_vanishes
            (by decide +kernel),
          fun _ h => absurd h List.not_mem_nil⟩⟩⟩)

theorem form_derived215 :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 215) :=
  Bits.of_cmb (B := 14) (D := 5) (M := 223)
    (l := [337, 352, 353, 359, 812, 826, 861, 1251, 1517, 2550, 2787, 3354, 3366, 3385, 3568,
      3614, 3615, 3616, 3618, 3685, 3734, 3775, 3930, 3931, 4242])
    (c := [([0, 16, -32, 16], Form.cols (LoopB.Passage.grow Long.System.K K (digit16 map9))
      (Long.System.tab.d215.full Long.System.K 216 Long.System.tab)), ([-2, -28, 13, -4],
      Form.cols (LoopB.Passage.grow System4.K K (digit16 map4)) (System4.tab.x718.full
      System4.K N System4.tab)), ([-1, 22], Form.cols (LoopB.Passage.grow System6.K K
      (digit16 map6)) (System6.tab.x774.full System6.K N System6.tab))])
    215 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion9.vanishes_cols Long.System.d215_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.x774_vanishes
            (by decide +kernel),
          fun _ h => absurd h List.not_mem_nil⟩⟩⟩)

theorem form_derived216 :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 216) :=
  Bits.of_cmb (B := 10) (D := 4) (M := 223)
    (l := [337, 352, 353, 359, 812, 826, 861, 1251, 1517, 2550, 2787, 3354, 3366, 3385, 3568,
      3614, 3615, 3616, 3618, 3734, 3775, 4024, 4025, 4243])
    (c := [([0, -8, 8], Form.cols (LoopB.Passage.grow Long.System2.K K (digit16 map10))
      (Long.System2.tab.d216.full Long.System2.K 223 Long.System2.tab)), ([-1], Form.cols
      (LoopB.Passage.grow System4.K K (digit16 map4)) (System4.tab.x718.full System4.K N
      System4.tab)), ([1], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6))
      (System6.tab.x774.full System6.K N System6.tab))])
    216 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion10.vanishes_cols Long.System2.d216_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.x774_vanishes
            (by decide +kernel),
          fun _ h => absurd h List.not_mem_nil⟩⟩⟩)

theorem form_derived217 :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 217) :=
  Bits.of_cmb (B := 12) (D := 5) (M := 223)
    (l := [337, 352, 353, 359, 812, 826, 861, 1251, 1517, 2550, 2787, 3354, 3366, 3385, 3568,
      3614, 3615, 3616, 3618, 3734, 3775, 3998, 3999, 4244])
    (c := [([0, 0, -16, 16], Form.cols (LoopB.Passage.grow Long.System2.K K (digit16 map10))
      (Long.System2.tab.d217.full Long.System2.K 223 Long.System2.tab)), ([1, -1, 4],
      Form.cols (LoopB.Passage.grow System4.K K (digit16 map4)) (System4.tab.x718.full
      System4.K N System4.tab)), ([0, -4], Form.cols (LoopB.Passage.grow System6.K K
      (digit16 map6)) (System6.tab.x774.full System6.K N System6.tab))])
    217 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion10.vanishes_cols Long.System2.d217_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.x774_vanishes
            (by decide +kernel),
          fun _ h => absurd h List.not_mem_nil⟩⟩⟩)

theorem formD2 :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 150) (Nat.shiftLeft 1 211)) (Nat.lor
        (Nat.shiftLeft 1 212) (Nat.shiftLeft 1 213))) (Nat.lor (Nat.lor (Nat.shiftLeft 1 214)
        (Nat.shiftLeft 1 215)) (Nat.lor (Nat.shiftLeft 1 216) (Nat.shiftLeft 1 217)))) :=
  ((((form_derived150)).or
    ((form_derived211))).or
    (((form_derived212)).or
    ((form_derived213)))).or
    ((((form_derived214)).or
    ((form_derived215))).or
    (((form_derived216)).or
    ((form_derived217))))

end QED.FourLoop.LoopC.NumC.Solution
