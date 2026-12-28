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
# The relations from two equations for one derivative, part 1

Two tables have an equation for the derivative of the same function. The stored forms are the
combinations without the derivative.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

theorem match_derived163 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 163) :=
  Bits.of_cmb (B := 5) (D := 2) (M := 223)
    (l := [281, 3788, 4065])
    (c := [([1], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6)) (System6.tab.d38.full
      System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow System.K K (digit16
      map1)) (System.tab.d38.full System.K N System.tab))])
    163 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d38_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d38_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived174 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 174) :=
  Bits.of_cmb (B := 5) (D := 2) (M := 223)
    (l := [329, 3795, 4093])
    (c := [([1], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6)) (System6.tab.d66.full
      System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow System.K K (digit16
      map1)) (System.tab.d66.full System.K N System.tab))])
    174 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d66_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d66_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived180 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 180) :=
  Bits.of_cmb (B := 7) (D := 3) (M := 223)
    (l := [3517, 3768, 3793, 4090])
    (c := [([0, 4], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6))
      (System6.tab.d63.full System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d63.full System.K N System.tab))])
    180 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d63_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d63_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived201 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 201) :=
  Bits.of_cmb (B := 5) (D := 2) (M := 223)
    (l := [267, 268, 3766, 3767, 3785, 4057])
    (c := [([1], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6)) (System6.tab.d30.full
      System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow System.K K (digit16
      map1)) (System.tab.d30.full System.K N System.tab))])
    201 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d30_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d30_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived202 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 202) :=
  Bits.of_cmb (B := 9) (D := 3) (M := 223)
    (l := [435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 3985, 3986, 3987, 4132])
    (c := [([0, 4], Form.cols (LoopB.Passage.grow System8.K K (digit16 map8))
      (System8.tab.d105.full System8.K N System8.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d105.full System.K N System.tab))])
    202 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion8.vanishes_cols System8.d105_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d105_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived204 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 204) :=
  Bits.of_cmb (B := 6) (D := 3) (M := 223)
    (l := [3724, 3725, 3726, 4164])
    (c := [([0, 2], Form.cols (LoopB.Passage.grow System4.K K (digit16 map4))
      (System4.tab.d137.full System4.K N System4.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d137.full System.K N System.tab))])
    204 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.d137_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d137_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived208 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 208) :=
  Bits.of_cmb (B := 6) (D := 3) (M := 223)
    (l := [509, 510, 3721, 3722, 3723, 4159])
    (c := [([0, 2], Form.cols (LoopB.Passage.grow System4.K K (digit16 map4))
      (System4.tab.d132.full System4.K N System4.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d132.full System.K N System.tab))])
    208 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.d132_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d132_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived212 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 212) :=
  Bits.of_cmb (B := 5) (D := 2) (M := 223)
    (l := [288, 289, 3789, 3790, 4069])
    (c := [([1], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6)) (System6.tab.d42.full
      System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow System.K K (digit16
      map1)) (System.tab.d42.full System.K N System.tab))])
    212 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d42_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d42_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem matchD1 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 163) (Nat.shiftLeft 1 174)) (Nat.lor
        (Nat.shiftLeft 1 180) (Nat.shiftLeft 1 201))) (Nat.lor (Nat.lor (Nat.shiftLeft 1 202)
        (Nat.shiftLeft 1 204)) (Nat.lor (Nat.shiftLeft 1 208) (Nat.shiftLeft 1 212)))) :=
  ((((match_derived163)).or
    ((match_derived174))).or
    (((match_derived180)).or
    ((match_derived201)))).or
    ((((match_derived202)).or
    ((match_derived204))).or
    (((match_derived208)).or
    ((match_derived212))))

end QED.FourLoop.LoopC.NumC.Solution
