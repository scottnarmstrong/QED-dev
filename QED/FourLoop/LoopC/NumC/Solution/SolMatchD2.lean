/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System.Vanish0
public import QED.FourLoop.LoopC.NumC.System4.Vanish0
public import QED.FourLoop.LoopC.NumC.System6.Vanish0
public import QED.FourLoop.LoopC.NumC.System8.Vanish0
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion1
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion4
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion6
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion8
public import QED.FourLoop.LoopB.SolvedDerived

/-!
# The relations from two equations for one derivative, part 2

Two tables have an equation for the derivative of the same function. The stored forms are the
combinations without the derivative.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

theorem match_derived226 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 226) :=
  Bits.of_cmb (B := 6) (D := 2) (M := 223)
    (l := [366, 3692, 3693, 4101])
    (c := [([1], Form.cols (LoopB.Passage.grow System4.K K (digit16 map4)) (System4.tab.d74.full
      System4.K N System4.tab)), ([-1], Form.cols (LoopB.Passage.grow System.K K (digit16
      map1)) (System.tab.d74.full System.K N System.tab))])
    226 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.d74_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d74_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived344 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 344) :=
  Bits.of_cmb (B := 10) (D := 3) (M := 223)
    (l := [334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350,
      351, 352, 353, 354, 355, 356, 357, 358, 359, 3797, 3798, 4097])
    (c := [([0, 4], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6))
      (System6.tab.d70.full System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d70.full System.K N System.tab))])
    344 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d70_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d70_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived347 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 347) :=
  Bits.of_cmb (B := 6) (D := 2) (M := 223)
    (l := [328, 524, 3794, 3823, 4174])
    (c := [([1], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6))
      (System6.tab.d147.full System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d147.full System.K N System.tab))])
    347 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d147_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d147_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived355 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 355) :=
  Bits.of_cmb (B := 9) (D := 3) (M := 223)
    (l := [373, 374, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 3982, 3983,
      3984, 4124])
    (c := [([0, 4], Form.cols (LoopB.Passage.grow System8.K K (digit16 map8))
      (System8.tab.d97.full System8.K N System8.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d97.full System.K N System.tab))])
    355 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion8.vanishes_cols System8.d97_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d97_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived368 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 368) :=
  Bits.of_cmb (B := 5) (D := 2) (M := 223)
    (l := [376, 377, 3765, 3799, 3800, 4108])
    (c := [([1], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6)) (System6.tab.d81.full
      System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow System.K K (digit16
      map1)) (System.tab.d81.full System.K N System.tab))])
    368 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d81_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d81_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived378 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 378) :=
  Bits.of_cmb (B := 6) (D := 3) (M := 223)
    (l := [3694, 3695, 3696, 4111])
    (c := [([0, 2], Form.cols (LoopB.Passage.grow System4.K K (digit16 map4))
      (System4.tab.d84.full System4.K N System4.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d84.full System.K N System.tab))])
    378 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.d84_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d84_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived387 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 387) :=
  Bits.of_cmb (B := 5) (D := 2) (M := 223)
    (l := [257, 258, 3784, 4051])
    (c := [([1], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6)) (System6.tab.d24.full
      System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow System.K K (digit16
      map1)) (System.tab.d24.full System.K N System.tab))])
    387 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d24_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d24_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived421 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 421) :=
  Bits.of_cmb (B := 10) (D := 3) (M := 223)
    (l := [441, 461, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482,
      483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 3707, 3708, 4140])
    (c := [([0, 4], Form.cols (LoopB.Passage.grow System4.K K (digit16 map4))
      (System4.tab.d113.full System4.K N System4.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d113.full System.K N System.tab))])
    421 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.d113_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d113_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem matchD2 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 226) (Nat.shiftLeft 1 344)) (Nat.lor
        (Nat.shiftLeft 1 347) (Nat.shiftLeft 1 355))) (Nat.lor (Nat.lor (Nat.shiftLeft 1 368)
        (Nat.shiftLeft 1 378)) (Nat.lor (Nat.shiftLeft 1 387) (Nat.shiftLeft 1 421)))) :=
  ((((match_derived226)).or
    ((match_derived344))).or
    (((match_derived347)).or
    ((match_derived355)))).or
    ((((match_derived368)).or
    ((match_derived378))).or
    (((match_derived387)).or
    ((match_derived421))))

end QED.FourLoop.LoopC.NumC.Solution
