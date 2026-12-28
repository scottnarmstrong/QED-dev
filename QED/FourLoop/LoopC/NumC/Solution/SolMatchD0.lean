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
# The relations from two equations for one derivative, part 0

Two tables have an equation for the derivative of the same function. The stored forms are the
combinations without the derivative.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

theorem match_derived96 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 96) :=
  Bits.of_cmb (B := 5) (D := 2) (M := 223)
    (l := [3717, 4147])
    (c := [([1], Form.cols (LoopB.Passage.grow System4.K K (digit16 map4))
      (System4.tab.d120.full System4.K N System4.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d120.full System.K N System.tab))])
    96 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.d120_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d120_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived97 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 97) :=
  Bits.of_cmb (B := 7) (D := 3) (M := 223)
    (l := [3701, 3702, 3703, 4136])
    (c := [([0, 4], Form.cols (LoopB.Passage.grow System4.K K (digit16 map4))
      (System4.tab.d109.full System4.K N System4.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d109.full System.K N System.tab))])
    97 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.d109_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d109_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived105 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 105) :=
  Bits.of_cmb (B := 5) (D := 2) (M := 223)
    (l := [3733, 4198])
    (c := [([1], Form.cols (LoopB.Passage.grow System4.K K (digit16 map4))
      (System4.tab.d171.full System4.K N System4.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d171.full System.K N System.tab))])
    105 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.d171_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d171_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived106 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 106) :=
  Bits.of_cmb (B := 6) (D := 3) (M := 223)
    (l := [3727, 3728, 3729, 4166])
    (c := [([0, 2], Form.cols (LoopB.Passage.grow System4.K K (digit16 map4))
      (System4.tab.d139.full System4.K N System4.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d139.full System.K N System.tab))])
    106 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.d139_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d139_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived111 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 111) :=
  Bits.of_cmb (B := 5) (D := 2) (M := 223)
    (l := [3787, 4063])
    (c := [([1], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6)) (System6.tab.d36.full
      System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow System.K K (digit16
      map1)) (System.tab.d36.full System.K N System.tab))])
    111 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d36_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d36_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived127 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 127) :=
  Bits.of_cmb (B := 7) (D := 3) (M := 223)
    (l := [3804, 3805, 3806, 4139])
    (c := [([0, 4], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6))
      (System6.tab.d112.full System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d112.full System.K N System.tab))])
    127 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d112_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d112_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived132 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 132) :=
  Bits.of_cmb (B := 5) (D := 2) (M := 223)
    (l := [3971, 4118])
    (c := [([1], Form.cols (LoopB.Passage.grow System8.K K (digit16 map8)) (System8.tab.d91.full
      System8.K N System8.tab)), ([-1], Form.cols (LoopB.Passage.grow System.K K (digit16
      map1)) (System.tab.d91.full System.K N System.tab))])
    132 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion8.vanishes_cols System8.d91_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d91_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived148 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 148) :=
  Bits.of_cmb (B := 6) (D := 3) (M := 223)
    (l := [463, 517, 3819, 3820, 3821, 4167])
    (c := [([0, 2], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6))
      (System6.tab.d140.full System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d140.full System.K N System.tab))])
    148 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d140_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d140_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem matchD0 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 96) (Nat.shiftLeft 1 97)) (Nat.lor
        (Nat.shiftLeft 1 105) (Nat.shiftLeft 1 106))) (Nat.lor (Nat.lor (Nat.shiftLeft 1 111)
        (Nat.shiftLeft 1 127)) (Nat.lor (Nat.shiftLeft 1 132) (Nat.shiftLeft 1 148)))) :=
  ((((match_derived96)).or
    ((match_derived97))).or
    (((match_derived105)).or
    ((match_derived106)))).or
    ((((match_derived111)).or
    ((match_derived127))).or
    (((match_derived132)).or
    ((match_derived148))))

end QED.FourLoop.LoopC.NumC.Solution
