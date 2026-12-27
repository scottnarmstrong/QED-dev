/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.SpecRows

/-!
# The derivatives of the masters without a certified row

Generated file.

The derivatives of the masters whose raised label is one of the independent integrals or
has an exact relation, and the derivatives which are zero: each reduction `SlopeHolds` with its
finite check.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

/-- The derivative of the master 0. -/
theorem slope0_holds : SlopeHolds 0 :=
  slopeHolds_zero (c := 8) (κ := 1745525249638) rfl (by decide +kernel) (by decide +kernel)

/-- The derivative of the master 1. -/
theorem slope1_holds : SlopeHolds 1 :=
  bigO_of_labs (L := [(⟨0x6010103, 1, [1]⟩, 1745525237353, unitRow 80), (⟨0x28010204, 1, [1]⟩,
    1745525237354, ex1745525237354)])
    (fun d T => by
      rw [show masterSlope 1 = slopeComb (specialSlope 0) from rfl]
      special_open
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[2]] (n := 0x6010103) (by decide +kernel), entVal [[0, -6]] (n := 0x28010204)
        (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 80) (by decide), lab1745525237354, List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 7) (K := 6) (E := [1, 1]) (by decide +kernel)

/-- The derivative of the master 2. -/
theorem slope2_holds : SlopeHolds 2 :=
  bigO_of_labs (L := [(⟨0x10102, 1, []⟩, 1745525245544, ex1745525245544)])
    (fun d T => by
      rw [val_slope (c := 2) (κ := 1745525245543) rfl (1) (by decide +kernel),
        show 1745525245543 + 16 ^ massLine 1745525245543 = 1745525245544 by decide +kernel]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal [[-2]] (n
        := 0x10102) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨lab1745525245544, List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 7) (K := 1) (E := [1, 1, 0, 0, 1]) (by decide +kernel)

/-- The derivative of the master 3, which is zero. -/
theorem slope3_holds : SlopeHolds 3 :=
  bigO_of_labs (L := [])
    (fun d T => by
      rw [show masterSlope 3 = slopeComb (specialSlope 1) from rfl]
      special_open
      simp [Comb.val, labSum])
    (fun _ h => absurd h List.not_mem_nil)
    (W := 120) (D := 24) (J := 6) (K := 1) (E := [0]) (by decide +kernel)

/-- The derivative of the master 4. -/
theorem slope4_holds : SlopeHolds 4 :=
  bigO_of_labs (L := [(⟨0x5c5198040106, 32, [1, 0, 0, 0, 0, 0, 1]⟩, 1745475757945, unitRow 81),
    (⟨0x9b80d180ce809880040208, 32, [1, 0, 0, 0, 0, 0, 1]⟩, 1745475757946, ex1745475757946),
    (⟨0x10102, 1, [3]⟩, 1745525237353, unitRow 80), (⟨0xe8010204, 1, [3]⟩, 1745525237354,
    ex1745525237354)])
    (fun d T => by
      rw [show masterSlope 4 = slopeComb (specialSlope 2) from rfl]
      special_open
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[-8], [-26], [-27], [-9]] (n := 0x5c5198040106) (by decide +kernel), entVal [[0, 24], [0,
        78], [0, 81], [0, 27]] (n := 0x9b80d180ce809880040208) (by decide +kernel), entVal [[-2]]
        (n := 0x10102) (by decide +kernel), entVal [[0, 6]] (n := 0xe8010204) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 81) (by decide), lab1745475757946, .unit (m := 80) (by decide),
          lab1745525237354, List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 9) (K := 192) (E := [3, 1, 0, 0, 0, 0, 1]) (by decide +kernel)

/-- The derivative of the master 5, which is zero. -/
theorem slope5_holds : SlopeHolds 5 :=
  bigO_of_labs (L := [])
    (fun d T => by
      rw [show masterSlope 5 = slopeComb (specialSlope 4) from rfl]
      special_open
      simp [Comb.val, labSum])
    (fun _ h => absurd h List.not_mem_nil)
    (W := 120) (D := 24) (J := 5) (K := 1) (E := [0]) (by decide +kernel)

/-- The derivative of the master 6. -/
theorem slope6_holds : SlopeHolds 6 :=
  bigO_of_labs (L := [(⟨0x10101, 2, [2]⟩, 1745493714537, unitRow 79), (⟨0x3c010203, 2, [2]⟩,
    1745493714538, ex1745493714538), (⟨0x5c5198040106, 64, [2, 0, 0, 0, 0, 0, 1]⟩, 1745475757945,
    unitRow 81), (⟨0x9b80d180ce809880040208, 64, [2, 0, 0, 0, 0, 0, 1]⟩, 1745475757946,
    ex1745475757946), (⟨0x10101, 1, [4]⟩, 1745525237353, unitRow 80), (⟨0x3c010203, 1, [4]⟩,
    1745525237354, ex1745525237354)])
    (fun d T => by
      rw [show masterSlope 6 = slopeComb (specialSlope 5) from rfl]
      special_open
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[-1]] (n := 0x10101) (by decide +kernel), entVal [[0, 3]] (n := 0x3c010203)
        (by decide +kernel), entVal [[-8], [-26], [-27], [-9]] (n := 0x5c5198040106)
        (by decide +kernel), entVal [[0, 24], [0, 78], [0, 81], [0, 27]] (n :=
        0x9b80d180ce809880040208) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 79) (by decide), lab1745493714538, .unit (m := 81) (by decide),
          lab1745475757946, .unit (m := 80) (by decide), lab1745525237354, List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 9) (K := 384) (E := [4, 1, 0, 0, 0, 0, 1]) (by decide +kernel)

/-- The derivative of the master 7. -/
theorem slope7_holds : SlopeHolds 7 :=
  bigO_of_labs (L := [(⟨0xa7bea8040106, 32, [0, 0, 0, 0, 0, 0, 1]⟩, 1745475766136,
    ex1745475766136), (⟨0x6010103, 1, [2]⟩, 1745525245544, ex1745525245544)])
    (fun d T => by
      rw [show masterSlope 7 = slopeComb (specialSlope 3) from rfl]
      special_open
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[8], [26], [27], [9]] (n := 0xa7bea8040106) (by decide +kernel), entVal [[2]] (n :=
        0x6010103) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨lab1745475766136, lab1745525245544, List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 9) (K := 32) (E := [3, 1, 0, 0, 1, 0, 1]) (by decide +kernel)

/-- The derivative of the master 8. -/
theorem slope8_holds : SlopeHolds 8 :=
  bigO_of_labs (L := [(⟨0x3010102, 2, [1]⟩, 1745493722728, ex1745493722728), (⟨0xa7bea8040106, 64,
    [1, 0, 0, 0, 0, 0, 1]⟩, 1745475766136, ex1745475766136), (⟨0x3010102, 1, [3]⟩, 1745525245544,
    ex1745525245544)])
    (fun d T => by
      rw [show masterSlope 8 = slopeComb (specialSlope 6) from rfl]
      special_open
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[1]] (n := 0x3010102) (by decide +kernel), entVal [[8], [26], [27], [9]] (n :=
        0xa7bea8040106) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨lab1745493722728, lab1745475766136, lab1745525245544, List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 9) (K := 64) (E := [4, 1, 0, 0, 1, 0, 1]) (by decide +kernel)

/-- The derivative of the master 9. -/
theorem slope9_holds : SlopeHolds 9 :=
  bigO_of_labs (L := [(⟨0xc010104, 1, []⟩, 1814213072534, ex1814213072534)])
    (fun d T => by
      rw [val_slope (c := -2) (κ := 1814213072518) rfl (2) (by decide +kernel),
        show 1814213072518 + 16 ^ massLine 1814213072518 = 1814213072534 by decide +kernel]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal [[4]] (n
        := 0xc010104) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨lab1814213072534, List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 7) (K := 2) (E := [1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      1, 0, 0, 0, 0, 1]) (by decide +kernel)

/-- The derivative of the master 10. -/
theorem slope10_holds : SlopeHolds 10 :=
  bigO_of_labs (L := [(⟨0x6010103, 1, []⟩, 1814213138054, ex1814213138054)])
    (fun d T => by
      rw [val_slope (c := -2) (κ := 1814213138038) rfl (1) (by decide +kernel),
        show 1814213138038 + 16 ^ massLine 1814213138038 = 1814213138054 by decide +kernel]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal [[2]] (n
        := 0x6010103) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨lab1814213138054, List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 7) (K := 4) (E := [1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 1, 0, 0, 0, 1]) (by decide +kernel)

/-- The derivative of the master 11. -/
theorem slope11_holds : SlopeHolds 11 :=
  bigO_of_labs (L := [(⟨0xc010104, 1, []⟩, 1814196295574, unitRow 86)])
    (fun d T => by
      rw [val_slope (c := -2) (κ := 1814196295558) rfl (2) (by decide +kernel),
        show 1814196295558 + 16 ^ massLine 1814196295558 = 1814196295574 by decide +kernel]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal [[4]] (n
        := 0xc010104) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 86) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 6) (K := 1) (E := [0]) (by decide +kernel)

/-- The derivative of the master 12. -/
theorem slope12_holds : SlopeHolds 12 :=
  slopeHolds_zero (c := -1) (κ := 28058351206) rfl (by decide +kernel) (by decide +kernel)

/-- The derivative of the master 13. -/
theorem slope13_holds : SlopeHolds 13 :=
  slopeHolds_zero (c := -1) (κ := 96240961382) rfl (by decide +kernel) (by decide +kernel)

/-- The derivative of the master 17. -/
theorem slope17_holds : SlopeHolds 17 :=
  slopeHolds_zero (c := -1) (κ := 28042622566) rfl (by decide +kernel) (by decide +kernel)

/-- The derivative of the master 34. -/
theorem slope34_holds : SlopeHolds 34 :=
  slopeHolds_zero (c := -1) (κ := 96509327207) rfl (by decide +kernel) (by decide +kernel)

/-- The derivative of the master 48. -/
theorem slope48_holds : SlopeHolds 48 :=
  bigO_of_labs (L := [(⟨0x3010102, 1, []⟩, 96492550023, unitRow 31)])
    (fun d T => by
      rw [val_slope (c := -1) (κ := 96492550007) rfl (1) (by decide +kernel),
        show 96492550007 + 16 ^ massLine 96492550007 = 96492550023 by decide +kernel]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal [[1]] (n
        := 0x3010102) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 31) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 4) (K := 1) (E := [0]) (by decide +kernel)

/-- The derivative of the master 49. -/
theorem slope49_holds : SlopeHolds 49 :=
  slopeHolds_zero (c := -1) (κ := 440091965302) rfl (by decide +kernel) (by decide +kernel)

/-- The derivative of the master 50. -/
theorem slope50_holds : SlopeHolds 50 :=
  slopeHolds_zero (c := -1) (κ := 439839324022) rfl (by decide +kernel) (by decide +kernel)

/-- The derivative of the master 51. -/
theorem slope51_holds : SlopeHolds 51 :=
  slopeHolds_zero (c := -1) (κ := 439823595382) rfl (by decide +kernel) (by decide +kernel)

/-- The derivative of the master 60. -/
theorem slope60_holds : SlopeHolds 60 :=
  slopeHolds_zero (c := 1) (κ := 440108742518) rfl (by decide +kernel) (by decide +kernel)

/-- The derivative of the master 61. -/
theorem slope61_holds : SlopeHolds 61 :=
  slopeHolds_zero (c := 1) (κ := 440093013878) rfl (by decide +kernel) (by decide +kernel)

/-- The derivative of the master 62. -/
theorem slope62_holds : SlopeHolds 62 :=
  bigO_of_labs (L := [(⟨0x3010102, 1, []⟩, 440090916728, unitRow 30)])
    (fun d T => by
      rw [val_slope (c := -1) (κ := 440090916727) rfl (1) (by decide +kernel),
        show 440090916727 + 16 ^ massLine 440090916727 = 440090916728 by decide +kernel]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal [[1]] (n
        := 0x3010102) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 30) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 4) (K := 1) (E := [0]) (by decide +kernel)

/-- The derivative of the master 63. -/
theorem slope63_holds : SlopeHolds 63 :=
  bigO_of_labs (L := [(⟨0x3010102, 1, []⟩, 439822546808, unitRow 29)])
    (fun d T => by
      rw [val_slope (c := -1) (κ := 439822546807) rfl (1) (by decide +kernel),
        show 439822546807 + 16 ^ massLine 439822546807 = 439822546808 by decide +kernel]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal [[1]] (n
        := 0x3010102) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 29) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 4) (K := 1) (E := [0]) (by decide +kernel)

/-- The derivative of the master 71. -/
theorem slope71_holds : SlopeHolds 71 :=
  bigO_of_labs (L := [(⟨0x10101, 1, []⟩, 440090982264, unitRow 27)])
    (fun d T => by
      rw [val_slope (c := 1) (κ := 440090982263) rfl (1) (by decide +kernel),
        show 440090982263 + 16 ^ massLine 440090982263 = 440090982264 by decide +kernel]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal [[-1]] (n
        := 0x10101) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 27) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 5) (K := 1) (E := [0]) (by decide +kernel)

/-- The derivative of the master 76. -/
theorem slope76_holds : SlopeHolds 76 :=
  bigO_of_labs (L := [(⟨0x3010102, 1, []⟩, 509062116999, unitRow 58)])
    (fun d T => by
      rw [val_slope (c := -1) (κ := 509062116983) rfl (1) (by decide +kernel),
        show 509062116983 + 16 ^ massLine 509062116983 = 509062116999 by decide +kernel]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal [[1]] (n
        := 0x3010102) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 58) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 5) (K := 1) (E := [0]) (by decide +kernel)

/-- The derivative of the master 83. -/
theorem slope83_holds : SlopeHolds 83 :=
  bigO_of_labs (L := [(⟨0x10101, 1, []⟩, 508810459015, unitRow 28)])
    (fun d T => by
      rw [val_slope (c := 1) (κ := 508810458999) rfl (1) (by decide +kernel),
        show 508810458999 + 16 ^ massLine 508810458999 = 508810459015 by decide +kernel]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal [[-1]] (n
        := 0x10101) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 28) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 5) (K := 1) (E := [0]) (by decide +kernel)

/-- The statements of this file together. -/
theorem slopeHolds_special : ∀ x ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 34, 48, 49,
  50, 51, 60, 61, 62, 63, 71, 76, 83] : List (Fin 91)), SlopeHolds x := by
  simp only [List.forall_mem_cons]
  exact ⟨slope0_holds, slope1_holds, slope2_holds, slope3_holds, slope4_holds, slope5_holds,
    slope6_holds, slope7_holds, slope8_holds, slope9_holds, slope10_holds, slope11_holds,
    slope12_holds, slope13_holds, slope17_holds, slope34_holds, slope48_holds, slope49_holds,
    slope50_holds, slope51_holds, slope60_holds, slope61_holds, slope62_holds, slope63_holds,
    slope71_holds, slope76_holds, slope83_holds, List.forall_mem_nil _⟩

end QED.FourLoop.SetThree.Num.FinStep

end
