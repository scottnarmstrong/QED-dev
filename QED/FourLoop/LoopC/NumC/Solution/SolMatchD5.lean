/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System.Vanish0
public import QED.FourLoop.LoopC.NumC.System3.Vanish0
public import QED.FourLoop.LoopC.NumC.System4.Vanish0
public import QED.FourLoop.LoopC.NumC.System6.Vanish0
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion1
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion3
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion4
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion6
public import QED.FourLoop.LoopB.SolvedDerived

/-!
# The relations from two equations for one derivative, part 5

Two tables have an equation for the derivative of the same function. The stored forms are the
combinations without the derivative.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

theorem match_derived1250 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 1250) :=
  Bits.of_cmb (B := 6) (D := 3) (M := 223)
    (l := [463, 464, 3704, 3705, 3706, 4137])
    (c := [([0, 2], Form.cols (LoopB.Passage.grow System4.K K (digit16 map4))
      (System4.tab.d110.full System4.K N System4.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d110.full System.K N System.tab))])
    1250 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.d110_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d110_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived1273 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 1273) :=
  Bits.of_cmb (B := 10) (D := 4) (M := 223)
    (l := [372, 373, 374, 409, 429, 430, 431, 496, 2483, 2485, 2498, 2499, 2502, 2503, 2504,
      2505, 2506, 2507, 2511, 2617, 2761, 3121, 3290, 3291, 3690, 3691, 4098])
    (c := [([0, 2], Form.cols (LoopB.Passage.grow System4.K K (digit16 map4))
      (System4.tab.d71.full System4.K N System4.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System3.K K (digit16 map3)) (System3.tab.d71.full System3.K N System3.tab))])
    1273 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.d71_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion3.vanishes_cols System3.d71_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived1274 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 1274) :=
  Bits.of_cmb (B := 6) (D := 3) (M := 223)
    (l := [518, 519, 3730, 3731, 3732, 4171])
    (c := [([0, 2], Form.cols (LoopB.Passage.grow System4.K K (digit16 map4))
      (System4.tab.d144.full System4.K N System4.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d144.full System.K N System.tab))])
    1274 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.d144_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d144_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived1279 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 1279) :=
  Bits.of_cmb (B := 8) (D := 2) (M := 223)
    (l := [448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 3698, 3699, 3700, 4134])
    (c := [([2], Form.cols (LoopB.Passage.grow System4.K K (digit16 map4))
      (System4.tab.d107.full System4.K N System4.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d107.full System.K N System.tab))])
    1279 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.d107_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d107_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived1283 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 1283) :=
  Bits.of_cmb (B := 7) (D := 3) (M := 223)
    (l := [324, 325, 3688, 3689, 4088])
    (c := [([0, 4], Form.cols (LoopB.Passage.grow System4.K K (digit16 map4))
      (System4.tab.d61.full System4.K N System4.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d61.full System.K N System.tab))])
    1283 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.d61_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d61_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived1304 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 1304) :=
  Bits.of_cmb (B := 6) (D := 3) (M := 223)
    (l := [3718, 3719, 3720, 4148])
    (c := [([0, 2], Form.cols (LoopB.Passage.grow System4.K K (digit16 map4))
      (System4.tab.d121.full System4.K N System4.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d121.full System.K N System.tab))])
    1304 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.d121_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d121_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived3469 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 3469) :=
  Bits.of_cmb (B := 7) (D := 3) (M := 223)
    (l := [3807, 3808, 3809, 4142])
    (c := [([0, 4], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6))
      (System6.tab.d115.full System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d115.full System.K N System.tab))])
    3469 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d115_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d115_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived3470 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 3470) :=
  Bits.of_cmb (B := 7) (D := 3) (M := 223)
    (l := [3810, 3811, 3812, 4154])
    (c := [([0, 4], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6))
      (System6.tab.d127.full System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d127.full System.K N System.tab))])
    3470 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d127_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d127_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem matchD5 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 1250) (Nat.shiftLeft 1 1273)) (Nat.lor
        (Nat.shiftLeft 1 1274) (Nat.shiftLeft 1 1279))) (Nat.lor (Nat.lor (Nat.shiftLeft 1 1283)
        (Nat.shiftLeft 1 1304)) (Nat.lor (Nat.shiftLeft 1 3469) (Nat.shiftLeft 1 3470)))) :=
  ((((match_derived1250)).or
    ((match_derived1273))).or
    (((match_derived1274)).or
    ((match_derived1279)))).or
    ((((match_derived1283)).or
    ((match_derived1304))).or
    (((match_derived3469)).or
    ((match_derived3470))))

end QED.FourLoop.LoopC.NumC.Solution
