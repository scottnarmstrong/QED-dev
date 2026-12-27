/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.SpecBase

/-!
# The reductions of the masters without a certified row

Generated file.

The masters which are multiples of the independent integrals, and the seven combinations
`special`: each reduction `RedHolds` with its finite check.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

open QED.FourLoop.SetThree.Num.System (key special)

/-- The reduction of the master 0. -/
theorem red0_holds : RedHolds 0 :=
  bigO_of_labs (L := [(⟨0x18010105, 1, []⟩, 1745525249638, unitRow 74)])
    (fun d T => by
      rw [show key 0 = [(fun _ _ => 8, 1745525249638)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[8]] (n := 0x18010105) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 74) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The reduction of the master 1. -/
theorem red1_holds : RedHolds 1 :=
  bigO_of_labs (L := [(⟨0x34010203, 1, [1]⟩, 1745525237353, unitRow 80), (⟨0x10102, 1, [1]⟩,
    1745525249638, unitRow 74)])
    (fun d T => by
      rw [show key 1 = special 0 from rfl, special_eq_slope]
      special_open
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[0, 2]] (n := 0x34010203) (by decide +kernel), entVal [[-2]] (n := 0x10102)
        (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 80) (by decide), .unit (m := 74) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 13) (K := 1) (E := [1]) (by decide +kernel)

/-- The reduction of the master 2. -/
theorem red2_holds : RedHolds 2 :=
  bigO_of_labs (L := [(⟨0x6010103, 1, []⟩, 1745525245543, unitRow 77)])
    (fun d T => by
      rw [show key 2 = [(fun _ _ => 2, 1745525245543)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[2]] (n := 0x6010103) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 77) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The reduction of the master 3. -/
theorem red3_holds : RedHolds 3 :=
  bigO_of_labs (L := [(⟨0x5c5198040106, 8, [0, 0, 0, 0, 0, 0, 1]⟩, 1745475770230, unitRow 75),
    (⟨0x10104, 1, [2]⟩, 1745525249638, unitRow 74)])
    (fun d T => by
      rw [show key 3 = special 1 from rfl, special_eq_slope]
      special_open
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[-8], [-26], [-27], [-9]] (n := 0x5c5198040106) (by decide +kernel), entVal [[-8]] (n :=
        0x10104) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 75) (by decide), .unit (m := 74) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 14) (K := 8) (E := [2, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

/-- The reduction of the master 4. -/
theorem red4_holds : RedHolds 4 :=
  bigO_of_labs (L := [(⟨0x5e01601a0620040206, 32, [1, 0, 0, 0, 0, 0, 1]⟩, 1745475757945, unitRow
    81), (⟨0xa7bea8040106, 32, [1, 0, 0, 0, 0, 0, 1]⟩, 1745475770230, unitRow 75), (⟨0x2010202, 1,
    [3]⟩, 1745525237353, unitRow 80), (⟨0x6010103, 1, [3]⟩, 1745525249638, unitRow 74)])
    (fun d T => by
      rw [show key 4 = special 2 from rfl, special_eq_slope]
      special_open
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[0, -8], [0, -26], [0, -27], [0, -9]] (n := 0x5e01601a0620040206) (by decide +kernel),
        entVal [[8], [26], [27], [9]] (n := 0xa7bea8040106) (by decide +kernel), entVal [[0, -2]]
        (n := 0x2010202) (by decide +kernel), entVal [[2]] (n := 0x6010103) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 81) (by decide), .unit (m := 75) (by decide), .unit (m := 80)
          (by decide), .unit (m := 74) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 15) (K := 32) (E := [3, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

/-- The reduction of the master 5. -/
theorem red5_holds : RedHolds 5 :=
  bigO_of_labs (L := [(⟨0x10102, 1, [1]⟩, 1745493726822, unitRow 73), (⟨0x5c5198040106, 16, [1, 0,
    0, 0, 0, 0, 1]⟩, 1745475770230, unitRow 75), (⟨0x10103, 1, [3]⟩, 1745525249638, unitRow 74)])
    (fun d T => by
      rw [show key 5 = special 4 from rfl, special_eq_slope]
      special_open
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[-2]] (n := 0x10102) (by decide +kernel), entVal [[-8], [-26], [-27], [-9]] (n :=
        0x5c5198040106) (by decide +kernel), entVal [[-4]] (n := 0x10103) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 73) (by decide), .unit (m := 75) (by decide), .unit (m := 74)
          (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 15) (K := 16) (E := [3, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

/-- The reduction of the master 6. -/
theorem red6_holds : RedHolds 6 :=
  bigO_of_labs (L := [(⟨0x1010201, 2, [2]⟩, 1745493714537, unitRow 79), (⟨0x3010102, 2, [2]⟩,
    1745493726822, unitRow 73), (⟨0x5e01601a0620040206, 64, [2, 0, 0, 0, 0, 0, 1]⟩, 1745475757945,
    unitRow 81), (⟨0xa7bea8040106, 64, [2, 0, 0, 0, 0, 0, 1]⟩, 1745475770230, unitRow 75),
    (⟨0x1010201, 1, [4]⟩, 1745525237353, unitRow 80), (⟨0x3010102, 1, [4]⟩, 1745525249638, unitRow
    74)])
    (fun d T => by
      rw [show key 6 = special 5 from rfl, special_eq_slope]
      special_open
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[0, -1]] (n := 0x1010201) (by decide +kernel), entVal [[1]] (n := 0x3010102)
        (by decide +kernel), entVal [[0, -8], [0, -26], [0, -27], [0, -9]] (n :=
        0x5e01601a0620040206) (by decide +kernel), entVal [[8], [26], [27], [9]] (n :=
        0xa7bea8040106) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 79) (by decide), .unit (m := 73) (by decide), .unit (m := 81)
          (by decide), .unit (m := 75) (by decide), .unit (m := 80) (by decide), .unit (m := 74)
          (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 16) (K := 64) (E := [4, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

/-- The reduction of the master 7. -/
theorem red7_holds : RedHolds 7 :=
  bigO_of_labs (L := [(⟨0x5c5198040106, 32, [0, 0, 0, 0, 0, 0, 1]⟩, 1745475766135, unitRow 78),
    (⟨0x10102, 1, [2]⟩, 1745525245543, unitRow 77)])
    (fun d T => by
      rw [show key 7 = special 3 from rfl, special_eq_slope]
      special_open
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[-8], [-26], [-27], [-9]] (n := 0x5c5198040106) (by decide +kernel), entVal [[-2]] (n :=
        0x10102) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 78) (by decide), .unit (m := 77) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 14) (K := 32) (E := [2, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

/-- The reduction of the master 8. -/
theorem red8_holds : RedHolds 8 :=
  bigO_of_labs (L := [(⟨0x10101, 2, [1]⟩, 1745493722727, unitRow 76), (⟨0x5c5198040106, 64, [1, 0,
    0, 0, 0, 0, 1]⟩, 1745475766135, unitRow 78), (⟨0x10101, 1, [3]⟩, 1745525245543, unitRow 77)])
    (fun d T => by
      rw [show key 8 = special 6 from rfl, special_eq_slope]
      special_open
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[-1]] (n := 0x10101) (by decide +kernel), entVal [[-8], [-26], [-27], [-9]] (n :=
        0x5c5198040106) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 76) (by decide), .unit (m := 78) (by decide), .unit (m := 77)
          (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 15) (K := 64) (E := [3, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

/-- The reduction of the master 9. -/
theorem red9_holds : RedHolds 9 :=
  bigO_of_labs (L := [(⟨0x10102, 1, []⟩, 1814213072518, unitRow 83)])
    (fun d T => by
      rw [show key 9 = [(fun _ _ => -2, 1814213072518)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[-2]] (n := 0x10102) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 83) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The reduction of the master 10. -/
theorem red10_holds : RedHolds 10 :=
  bigO_of_labs (L := [(⟨0x10102, 1, []⟩, 1814213138038, unitRow 82)])
    (fun d T => by
      rw [show key 10 = [(fun _ _ => -2, 1814213138038)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[-2]] (n := 0x10102) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 82) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The reduction of the master 11. -/
theorem red11_holds : RedHolds 11 :=
  bigO_of_labs (L := [(⟨0x10102, 1, []⟩, 1814196295558, unitRow 84)])
    (fun d T => by
      rw [show key 11 = [(fun _ _ => -2, 1814196295558)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[-2]] (n := 0x10102) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 84) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The reduction of the master 35. -/
theorem red35_holds : RedHolds 35 :=
  bigO_of_labs (L := [(⟨0x10101, 1, []⟩, 27773134711, unitRow 20)])
    (fun d T => by
      rw [show key 35 = [(fun _ _ => -1, 27773134711)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[-1]] (n := 0x10101) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 20) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The reduction of the master 38. -/
theorem red38_holds : RedHolds 38 :=
  bigO_of_labs (L := [(⟨0x10101, 1, []⟩, 27773069176, unitRow 33)])
    (fun d T => by
      rw [show key 38 = [(fun _ _ => -1, 27773069176)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[-1]] (n := 0x10101) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 33) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The reduction of the master 48. -/
theorem red48_holds : RedHolds 48 :=
  bigO_of_labs (L := [(⟨0x10101, 1, []⟩, 96492550007, unitRow 15)])
    (fun d T => by
      rw [show key 48 = [(fun _ _ => -1, 96492550007)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[-1]] (n := 0x10101) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 15) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The reduction of the master 54. -/
theorem red54_holds : RedHolds 54 :=
  bigO_of_labs (L := [(⟨0x10101, 1, []⟩, 440091043447, unitRow 45)])
    (fun d T => by
      rw [show key 54 = [(fun _ _ => -1, 440091043447)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[-1]] (n := 0x10101) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 45) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The reduction of the master 62. -/
theorem red62_holds : RedHolds 62 :=
  bigO_of_labs (L := [(⟨0x10101, 1, []⟩, 440090916727, unitRow 14)])
    (fun d T => by
      rw [show key 62 = [(fun _ _ => -1, 440090916727)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[-1]] (n := 0x10101) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 14) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The reduction of the master 63. -/
theorem red63_holds : RedHolds 63 :=
  bigO_of_labs (L := [(⟨0x10101, 1, []⟩, 439822546807, unitRow 13)])
    (fun d T => by
      rw [show key 63 = [(fun _ _ => -1, 439822546807)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[-1]] (n := 0x10101) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 13) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The reduction of the master 70. -/
theorem red70_holds : RedHolds 70 :=
  bigO_of_labs (L := [(⟨0x3010102, 1, []⟩, 439822546808, unitRow 29)])
    (fun d T => by
      rw [show key 70 = [(fun _ _ => 1, 439822546808)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[1]] (n := 0x3010102) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 29) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The reduction of the master 71. -/
theorem red71_holds : RedHolds 71 :=
  bigO_of_labs (L := [(⟨0x3010102, 1, []⟩, 440090982263, unitRow 17)])
    (fun d T => by
      rw [show key 71 = [(fun _ _ => 1, 440090982263)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[1]] (n := 0x3010102) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 17) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The reduction of the master 76. -/
theorem red76_holds : RedHolds 76 :=
  bigO_of_labs (L := [(⟨0x10101, 1, []⟩, 509062116983, unitRow 46)])
    (fun d T => by
      rw [show key 76 = [(fun _ _ => -1, 509062116983)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[-1]] (n := 0x10101) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 46) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The reduction of the master 77. -/
theorem red77_holds : RedHolds 77 :=
  bigO_of_labs (L := [(⟨0x10101, 1, []⟩, 508558796663, unitRow 18)])
    (fun d T => by
      rw [show key 77 = [(fun _ _ => -1, 508558796663)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[-1]] (n := 0x10101) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 18) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The reduction of the master 80. -/
theorem red80_holds : RedHolds 80 :=
  bigO_of_labs (L := [(⟨0x10101, 1, []⟩, 508542019463, unitRow 32)])
    (fun d T => by
      rw [show key 80 = [(fun _ _ => -1, 508542019463)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[-1]] (n := 0x10101) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 32) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The reduction of the master 81. -/
theorem red81_holds : RedHolds 81 :=
  bigO_of_labs (L := [(⟨0x10101, 1, []⟩, 508793616263, unitRow 34)])
    (fun d T => by
      rw [show key 81 = [(fun _ _ => -1, 508793616263)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[-1]] (n := 0x10101) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 34) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The reduction of the master 83. -/
theorem red83_holds : RedHolds 83 :=
  bigO_of_labs (L := [(⟨0x3010102, 1, []⟩, 508810458999, unitRow 16)])
    (fun d T => by
      rw [show key 83 = [(fun _ _ => 1, 508810458999)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[1]] (n := 0x3010102) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 16) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The reduction of the master 86. -/
theorem red86_holds : RedHolds 86 :=
  bigO_of_labs (L := [(⟨0x10101, 1, []⟩, 96492550023, unitRow 31)])
    (fun d T => by
      rw [show key 86 = [(fun _ _ => -1, 96492550023)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[-1]] (n := 0x10101) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 31) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The reduction of the master 87. -/
theorem red87_holds : RedHolds 87 :=
  bigO_of_labs (L := [(⟨0x10101, 1, []⟩, 440090916728, unitRow 30)])
    (fun d T => by
      rw [show key 87 = [(fun _ _ => -1, 440090916728)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[-1]] (n := 0x10101) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 30) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The reduction of the master 88. -/
theorem red88_holds : RedHolds 88 :=
  bigO_of_labs (L := [(⟨0x3010102, 1, []⟩, 440090982264, unitRow 27)])
    (fun d T => by
      rw [show key 88 = [(fun _ _ => 1, 440090982264)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[1]] (n := 0x3010102) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 27) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The reduction of the master 89. -/
theorem red89_holds : RedHolds 89 :=
  bigO_of_labs (L := [(⟨0x10101, 1, []⟩, 509062116999, unitRow 58)])
    (fun d T => by
      rw [show key 89 = [(fun _ _ => -1, 509062116999)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[-1]] (n := 0x10101) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 58) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The reduction of the master 90. -/
theorem red90_holds : RedHolds 90 :=
  bigO_of_labs (L := [(⟨0x3010102, 1, []⟩, 508810459015, unitRow 28)])
    (fun d T => by
      rw [show key 90 = [(fun _ _ => 1, 508810459015)] from rfl]
      simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum, entVal
        [[1]] (n := 0x3010102) (by decide +kernel)]
      entry_ring d)
    (by simp only [List.forall_mem_cons]
        exact ⟨.unit (m := 28) (by decide), List.forall_mem_nil _⟩)
    (W := 120) (D := 24) (J := 12) (K := 1) (E := [0]) (by decide +kernel)

/-- The statements of this file together. -/
theorem redHolds_special : ∀ x ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 35, 38, 48, 54, 62, 63,
  70, 71, 76, 77, 80, 81, 83, 86, 87, 88, 89, 90] : List (Fin 91)), RedHolds x := by
  simp only [List.forall_mem_cons]
  exact ⟨red0_holds, red1_holds, red2_holds, red3_holds, red4_holds, red5_holds, red6_holds,
    red7_holds, red8_holds, red9_holds, red10_holds, red11_holds, red35_holds, red38_holds,
    red48_holds, red54_holds, red62_holds, red63_holds, red70_holds, red71_holds, red76_holds,
    red77_holds, red80_holds, red81_holds, red83_holds, red86_holds, red87_holds, red88_holds,
    red89_holds, red90_holds, List.forall_mem_nil _⟩

end QED.FourLoop.SetThree.Num.FinStep

end
