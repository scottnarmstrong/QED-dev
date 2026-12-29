/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndTableFar1
public import QED.FourLoop.GroupV.OtherFive.EndTableFar2
public import QED.FourLoop.GroupV.OtherFive.EndTableFar3
public import QED.FourLoop.GroupV.OtherFive.EndTableFar4
public import QED.FourLoop.GroupV.OtherFive.EndTableFar5
public import QED.FourLoop.GroupV.OtherFive.EndTableFar6
public import QED.FourLoop.GroupV.OtherFive.EndTableFar7
public import QED.FourLoop.GroupV.OtherFive.EndTableFar8
public import QED.FourLoop.GroupV.OtherFive.EndTableFar9
public import QED.FourLoop.GroupV.OtherFive.EndTableFar10
public import QED.FourLoop.GroupV.OtherFive.EndTableFar11
public import QED.FourLoop.GroupV.OtherFive.EndTableFar12
public import QED.FourLoop.GroupV.OtherFive.EndTableFar13
public import QED.FourLoop.GroupV.OtherFive.EndTableFar14
public import QED.FourLoop.GroupV.OtherFive.EndTableFar15
public import QED.FourLoop.GroupV.OtherFive.EndTableFar16
public import QED.FourLoop.GroupV.OtherFive.EndTableFar17
public import QED.FourLoop.GroupV.OtherFive.EndTableFar18
public import QED.FourLoop.GroupV.OtherFive.EndTableFar19
public import QED.FourLoop.GroupV.OtherFive.EndTableFar20
public import QED.FourLoop.GroupV.OtherFive.EndTableFar21

/-!
# The functions of the other five sets at infinity

* `growRows`, `prodRow102`, `prodRow852`, `constRows`: the rows of the checks for the functions with
  a numerator and for the constant functions;
* `farFn`: **the bound at infinity** for each function that is not constant;
* `fnL_const`: **the six constant functions**.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The rows of the one function with slow growth. -/
def growRows : List (GrowRow) := [
  ⟨3, 16, 1, 11, 0, 1, [(8, [(9, 2), (10, -2)])], [(8, [(7, 1)])], [(15, [(4, 1), (5, -1), (7, 1),
    (9, -1), (10, 1)])], [(7, [(4, 1), (5, -1), (7, 1), (9, -1), (10, 1)])], [(7, [(4, 1), (5, -1),
    (7, 1), (9, -1), (10, 1)])], ⟨⟨16, [⟨4, 16, false, true⟩, ⟨5, 32, false, true⟩, ⟨7, 48, false,
    true⟩, ⟨9, 32, false, true⟩, ⟨10, 32, false, true⟩], 0, [(8, 1536), (8, 128)]⟩, [(16, 16, 32),
    (32, 32, 64), (128, 48, 96), (512, 32, 64), (1024, 32, 64)], 1712, 1712, 0, 1712, 32, 128⟩,
    ⟨⟨16, [⟨4, 16, false, true⟩, ⟨5, 32, false, true⟩, ⟨7, 48, false, true⟩, ⟨9, 32, false, true⟩,
    ⟨10, 32, false, true⟩], 0, [(15, 1712)]⟩, [(16, 16, 32), (32, 32, 64), (128, 48, 96), (512, 32,
    64), (1024, 32, 64)], 1712, 1712, 0, 1712, 32, 128⟩, ⟨⟨16, [⟨4, 16, false, true⟩, ⟨5, 32,
    false, true⟩, ⟨7, 48, false, true⟩, ⟨9, 32, false, true⟩, ⟨10, 32, false, true⟩], 0, [(7,
    1712), (8, 128)]⟩, [(16, 16, 32), (32, 32, 64), (128, 48, 96), (512, 32, 64), (1024, 32, 64)],
    1712, 1712, 0, 1712, 32, 128⟩, ⟨⟨16, [⟨4, 16, false, true⟩, ⟨5, 32, false, true⟩, ⟨7, 48,
    false, true⟩, ⟨9, 32, false, true⟩, ⟨10, 32, false, true⟩], 0, [(7, 1712), (8, 1536)]⟩, [(16,
    16, 32), (32, 32, 64), (128, 48, 96), (512, 32, 64), (1024, 32, 64)], 1712, 1712, 0, 1712, 32,
    128⟩⟩]

/-- All rows of this list pass their check. -/
theorem growRows_ok : growRows.all growRow = true := by decide +kernel

/-- The row of the function with a line in the numerator. -/
def prodRow102 : ProdRow :=
  ⟨⟨102, 16, 14, 11, [(6, [(0, -1), (1, -1), (5, 1)]), (8, [(1, -1), (3, -1), (9, 1)])], [(8, [(0,
    2)])], [(8, [(2, -1), (7, 1)])], ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16,
    false, false⟩, ⟨3, 16, false, false⟩, ⟨5, 32, false, true⟩, ⟨7, 32, false, true⟩, ⟨9, 32,
    false, true⟩], 0, [(6, 35), (8, 522), (8, 1), (8, 132)]⟩, [(1, 16, 32), (2, 16, 32), (4, 16,
    32), (8, 16, 32), (32, 32, 64), (128, 32, 64), (512, 32, 64)], 687, 672, 0, 687, 32, 128⟩⟩, 0,
    15, 2, 0, 1, [(15, [(1, -1), (2, -1), (7, 1)])], ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false,
    false⟩, ⟨2, 16, false, false⟩, ⟨3, 16, false, false⟩, ⟨5, 32, false, true⟩, ⟨7, 32, false,
    true⟩, ⟨9, 32, false, true⟩], 0, [(15, 134), (15, 1)]⟩, [(1, 16, 32), (2, 16, 32), (4, 16, 32),
    (8, 16, 32), (32, 32, 64), (128, 32, 64), (512, 32, 64)], 687, 672, 0, 687, 32, 128⟩⟩

/-- The row passes its check. -/
theorem prodRow102_ok : prodRow prodRow102 = true := by decide +kernel

/-- The row of the function with a line in the numerator. -/
def prodRow852 : ProdRow :=
  ⟨⟨852, 48, 138, 11, [(38, [(0, -1), (4, 1)]), (9, [(0, -1), (1, -1), (5, 1)]), (15, [(1, -1), (2,
    -1), (7, 1)]), (26, [(2, -1), (3, -1), (9, 1)]), (10, [(7, 1), (8, -1), (10, 1)]), (20, [(3,
    -1), (4, 1), (6, -1), (8, 1)]), (20, [(4, 1), (5, -1), (7, 1), (9, -1), (10, 1)])], [(17, [(5,
    -2), (6, 2)]), (7, [(1, -2), (8, 2), (10, -2)])], [(15, [(4, 1)]), (9, [(6, 1), (8, -1), (10,
    1)])], ⟨⟨48, [⟨0, 48, false, false⟩, ⟨1, 48, false, false⟩, ⟨2, 48, false, false⟩, ⟨3, 48,
    false, false⟩, ⟨4, 96, false, true⟩, ⟨5, 48, false, true⟩, ⟨6, 48, false, true⟩, ⟨7, 48, false,
    true⟩, ⟨8, 48, false, true⟩, ⟨9, 48, false, true⟩, ⟨10, 48, false, true⟩], 0, [(38, 17), (9,
    35), (15, 134), (26, 524), (10, 1408), (20, 344), (20, 1712), (17, 96), (7, 1282), (15, 16),
    (9, 1344)]⟩, [(1, 48, 96), (2, 48, 96), (4, 48, 96), (8, 48, 96), (16, 96, 192), (32, 48, 96),
    (64, 48, 96), (128, 48, 96), (256, 48, 96), (512, 48, 96), (1024, 48, 96)], 2047, 2032, 0,
    2047, 96, 384⟩⟩, 2, 45, 2, 0, 1, [(46, [(0, -1), (4, 1)]), (44, [(3, -1), (10, 1)]), (1, [(0,
    -1), (6, 1), (8, -1), (10, 1)]), (1, [(1, -1), (2, -1), (3, -1), (8, 1)]), (44, [(1, -1), (5,
    1), (6, -1), (7, 1)]), (2, [(1, -1), (7, 1), (9, -1), (10, 1)]), (1, [(2, -1), (4, 1), (5, -1),
    (7, 1)]), (2, [(3, -1), (5, 1), (6, -1), (9, 1)])], ⟨⟨48, [⟨0, 48, false, false⟩, ⟨1, 48,
    false, false⟩, ⟨2, 48, false, false⟩, ⟨3, 48, false, false⟩, ⟨4, 96, false, true⟩, ⟨5, 48,
    false, true⟩, ⟨6, 48, false, true⟩, ⟨7, 48, false, true⟩, ⟨8, 48, false, true⟩, ⟨9, 48, false,
    true⟩, ⟨10, 48, false, true⟩], 0, [(46, 17), (44, 1032), (1, 1345), (1, 270), (44, 226), (2,
    1666), (1, 180), (2, 616), (45, 4)]⟩, [(1, 48, 96), (2, 48, 96), (4, 48, 96), (8, 48, 96), (16,
    96, 192), (32, 48, 96), (64, 48, 96), (128, 48, 96), (256, 48, 96), (512, 48, 96), (1024, 48,
    96)], 2047, 2032, 0, 2047, 96, 384⟩⟩

/-- The row passes its check. -/
theorem prodRow852_ok : prodRow prodRow852 = true := by decide +kernel

/-- The rows of the constant functions: the shift, and the row for the mass shell. -/
def constRows : List (List ℤ × ℕ × Lab × Flat) := [
  ([-1, 0, -1, 0], (0, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨4, 12, true, false⟩, ⟨5, 12, true, false⟩, ⟨7,
    12, true, false⟩, ⟨9, 12, true, false⟩], 1, []⟩, [(16, 12, 12), (32, 12, 12), (128, 12, 12),
    (512, 12, 12)], 688, 0, 688, 0, 8, 32⟩)),
  ([-1, 0, -1, 0], (1, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨3, 4, false, false⟩, ⟨4, 8, true, false⟩, ⟨5,
    8, true, false⟩, ⟨7, 8, true, false⟩, ⟨9, 8, true, false⟩], 1, []⟩, [(8, 4, 8), (16, 8, 8),
    (32, 8, 8), (128, 8, 8), (512, 8, 8)], 696, 0, 688, 8, 8, 32⟩)),
  ([-1, 0, -1, 0], (11, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5,
    8, true, false⟩, ⟨7, 8, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 8, true, false⟩], 1, []⟩, [(8,
    4, 8), (16, 4, 4), (32, 8, 8), (128, 8, 8), (256, 4, 4), (512, 8, 8)], 952, 0, 944, 8, 8, 32⟩)),
  ([0, -1, 0, 0], (67, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3,
    4, false, false⟩, ⟨5, 8, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 8, true, false⟩, ⟨9, 4, true,
    false⟩], 1, []⟩, [(1, 4, 8), (4, 4, 8), (8, 4, 8), (32, 8, 8), (128, 4, 4), (256, 8, 8), (512,
    4, 4)], 941, 0, 928, 13, 8, 32⟩)),
  ([0, -1, 0, 0], (68, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3,
    4, false, false⟩, ⟨5, 8, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 8, true,
    false⟩], 1, []⟩, [(1, 4, 8), (4, 4, 8), (8, 4, 8), (32, 8, 8), (128, 4, 4), (256, 4, 4), (512,
    8, 8)], 941, 0, 928, 13, 8, 32⟩)),
  ([0, -1, 0, 0], (134, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3,
    4, false, false⟩, ⟨5, 8, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true,
    false⟩, ⟨9, 4, true, false⟩], 1, []⟩, [(1, 4, 8), (4, 4, 8), (8, 4, 8), (32, 8, 8), (64, 4, 4),
    (128, 4, 4), (256, 4, 4), (512, 4, 4)], 1005, 0, 992, 13, 8, 32⟩))]

/-- All rows of this list pass their check. -/
theorem constRows_ok : (constRows.all fun r => constRow r.1 r.2) = true := by decide +kernel

/-- Each function with the mark `fnCst` has a row. -/
theorem constRows_all : (List.range 857).all (fun i => !(fnCst i) ||
    constRows.any fun r => Nat.beq r.2.1 i) = true := by
  decide +kernel

/-- **The six constant functions.** -/
theorem fnL_const {i : ℕ} (hi : i < 857) (hc : fnCst i = true) {t : ℝ} (ht : 0 ≤ t) :
    fnL i t = fnL i 0 := by
  have h := List.all_eq_true.1 constRows_all i (List.mem_range.2 hi)
  simp only [hc, Bool.not_true, Bool.false_or, List.any_eq_true] at h
  obtain ⟨r, hr, h1⟩ := h
  exact Nat.eq_of_beq_eq_true h1 ▸ const_of_row (List.all_eq_true.1 constRows_ok r hr) ht

/-- The numbers of all functions with a row for infinity. -/
def farIndices : List ℕ :=
  plainRows1.map Prod.fst ++ (plainRows2.map Prod.fst ++ (plainRows3.map Prod.fst ++
  (plainRows4.map Prod.fst ++ (plainRows5.map Prod.fst ++ (plainRows6.map Prod.fst ++
  (plainRows7.map Prod.fst ++ (plainRows8.map Prod.fst ++ (plainRows9.map Prod.fst ++
  (plainRows10.map Prod.fst ++ (plainRows11.map Prod.fst ++ (plainRows12.map Prod.fst ++
  (plainRows13.map Prod.fst ++ (plainRows14.map Prod.fst ++ (plainRows15.map Prod.fst ++
  (plainRows16.map Prod.fst ++ (plainRows17.map Prod.fst ++ (plainRows18.map Prod.fst ++
  (plainRows19.map Prod.fst ++ (plainRows20.map Prod.fst ++ (plainRows21.map Prod.fst ++
  (plainRows22.map Prod.fst ++ (plainRows23.map Prod.fst ++ (plainRows24.map Prod.fst ++
  (plainRows25.map Prod.fst ++ (plainRows26.map Prod.fst ++ (numRows1.map NumRow.i ++
  (numRows2.map NumRow.i ++ (numRows3.map NumRow.i ++ (numRows4.map NumRow.i ++
  (numRows5.map NumRow.i ++ (numRows6.map NumRow.i ++ (numRows7.map NumRow.i ++
  (numRows8.map NumRow.i ++ (numRows9.map NumRow.i ++ (numRows10.map NumRow.i ++
  (numRows11.map NumRow.i ++ (numRows12.map NumRow.i ++ (farSquareRows1.map NumRow.i ++
  (farSquareRows2.map NumRow.i ++ (farSquareRows3.map NumRow.i ++ (farSquareRows4.map NumRow.i ++
  (growRows.map GrowRow.i ++ ([prodRow102.i] ++
  [prodRow852.i])))))))))))))))))))))))))))))))))))))))))))

/-- Each function has a row for infinity, or it is constant. -/
theorem farIndices_all : covered 857 (fun i => !fnCst i) farIndices = true := by decide +kernel

/-- Each function with a row has its rate at infinity. -/
theorem farFn_of_mem : ∀ i ∈ farIndices, HasLim i → FarFn i := by
  simp only [farIndices, List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton]
  exact ⟨
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows1_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows2_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows3_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows4_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows5_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows6_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows7_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows8_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows9_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows10_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows11_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows12_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows13_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows14_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows15_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows16_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows17_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows18_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows19_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows20_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows21_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows22_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows23_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows24_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows25_ok r hr),
    fun r hr => farFn_of_plain (List.all_eq_true.1 plainRows26_ok r hr),
    fun r hr => farFn_of_num (List.all_eq_true.1 numRows1_ok r hr),
    fun r hr => farFn_of_num (List.all_eq_true.1 numRows2_ok r hr),
    fun r hr => farFn_of_num (List.all_eq_true.1 numRows3_ok r hr),
    fun r hr => farFn_of_num (List.all_eq_true.1 numRows4_ok r hr),
    fun r hr => farFn_of_num (List.all_eq_true.1 numRows5_ok r hr),
    fun r hr => farFn_of_num (List.all_eq_true.1 numRows6_ok r hr),
    fun r hr => farFn_of_num (List.all_eq_true.1 numRows7_ok r hr),
    fun r hr => farFn_of_num (List.all_eq_true.1 numRows8_ok r hr),
    fun r hr => farFn_of_num (List.all_eq_true.1 numRows9_ok r hr),
    fun r hr => farFn_of_num (List.all_eq_true.1 numRows10_ok r hr),
    fun r hr => farFn_of_num (List.all_eq_true.1 numRows11_ok r hr),
    fun r hr => farFn_of_num (List.all_eq_true.1 numRows12_ok r hr),
    fun r hr => farFn_of_square (List.all_eq_true.1 farSquareRows1_ok r hr),
    fun r hr => farFn_of_square (List.all_eq_true.1 farSquareRows2_ok r hr),
    fun r hr => farFn_of_square (List.all_eq_true.1 farSquareRows3_ok r hr),
    fun r hr => farFn_of_square (List.all_eq_true.1 farSquareRows4_ok r hr),
    fun r hr => farFn_of_grow (List.all_eq_true.1 growRows_ok r hr),
    farFn_of_prod prodRow102_ok,
    farFn_of_prod prodRow852_ok⟩

/-- **The functions at infinity.** -/
theorem farFn {i : ℕ} (hi : i < 857) (hc : fnCst i = false) (hl : HasLim i) : FarFn i :=
  farFn_of_mem i (mem_of_covered farIndices_all hi (by rw [hc, Bool.not_false])) hl

end QED.FourLoop.GroupV.OtherFive
