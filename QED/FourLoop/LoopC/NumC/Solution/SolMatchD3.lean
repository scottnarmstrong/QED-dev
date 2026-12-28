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
# The relations from two equations for one derivative, part 3

Two tables have an equation for the derivative of the same function. The stored forms are the
combinations without the derivative.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

theorem match_derived478 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 478) :=
  Bits.of_cmb (B := 7) (D := 3) (M := 223)
    (l := [332, 333, 579, 580, 3989, 3990, 3991, 4211])
    (c := [([0, 2], Form.cols (LoopB.Passage.grow System8.K K (digit16 map8))
      (System8.tab.d184.full System8.K N System8.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d184.full System.K N System.tab))])
    478 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion8.vanishes_cols System8.d184_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d184_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived512 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 512) :=
  Bits.of_cmb (B := 5) (D := 2) (M := 223)
    (l := [520, 521, 3822, 4172])
    (c := [([1], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6))
      (System6.tab.d145.full System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d145.full System.K N System.tab))])
    512 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d145_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d145_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived522 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 522) :=
  Bits.of_cmb (B := 5) (D := 2) (M := 223)
    (l := [319, 320, 3792, 4085])
    (c := [([1], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6)) (System6.tab.d58.full
      System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow System.K K (digit16
      map1)) (System.tab.d58.full System.K N System.tab))])
    522 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d58_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d58_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived529 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 529) :=
  Bits.of_cmb (B := 10) (D := 3) (M := 223)
    (l := [441, 460, 461, 462, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 480, 481,
      482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 3708, 3709,
      4141])
    (c := [([0, 4], Form.cols (LoopB.Passage.grow System4.K K (digit16 map4))
      (System4.tab.d114.full System4.K N System4.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d114.full System.K N System.tab))])
    529 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.d114_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d114_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived532 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 532) :=
  Bits.of_cmb (B := 5) (D := 2) (M := 223)
    (l := [328, 3794, 4091])
    (c := [([1], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6)) (System6.tab.d64.full
      System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow System.K K (digit16
      map1)) (System.tab.d64.full System.K N System.tab))])
    532 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d64_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d64_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived533 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 533) :=
  Bits.of_cmb (B := 5) (D := 2) (M := 223)
    (l := [278, 3786, 4062])
    (c := [([1], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6)) (System6.tab.d35.full
      System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow System.K K (digit16
      map1)) (System.tab.d35.full System.K N System.tab))])
    533 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d35_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d35_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived560 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 560) :=
  Bits.of_cmb (B := 5) (D := 2) (M := 223)
    (l := [456, 457, 3825, 4201])
    (c := [([1], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6))
      (System6.tab.d174.full System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d174.full System.K N System.tab))])
    560 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d174_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d174_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived562 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 562) :=
  Bits.of_cmb (B := 5) (D := 2) (M := 223)
    (l := [394, 396, 3697, 4119])
    (c := [([1], Form.cols (LoopB.Passage.grow System4.K K (digit16 map4)) (System4.tab.d92.full
      System4.K N System4.tab)), ([-1], Form.cols (LoopB.Passage.grow System.K K (digit16
      map1)) (System.tab.d92.full System.K N System.tab))])
    562 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.d92_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d92_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem matchD3 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 478) (Nat.shiftLeft 1 512)) (Nat.lor
        (Nat.shiftLeft 1 522) (Nat.shiftLeft 1 529))) (Nat.lor (Nat.lor (Nat.shiftLeft 1 532)
        (Nat.shiftLeft 1 533)) (Nat.lor (Nat.shiftLeft 1 560) (Nat.shiftLeft 1 562)))) :=
  ((((match_derived478)).or
    ((match_derived512))).or
    (((match_derived522)).or
    ((match_derived529)))).or
    ((((match_derived532)).or
    ((match_derived533))).or
    (((match_derived560)).or
    ((match_derived562))))

end QED.FourLoop.LoopC.NumC.Solution
