/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Traces.HostRuns1
public import QED.FourLoop.GroupV.SetThree.Traces.HostSum1
public import QED.FourLoop.GroupV.SetThreeTerms
public import QED.FourLoop.GroupV.SetThree.Target

/-!
# The terms of set 3 on the host 1

The values of the runs (`HostRuns1`) and the sum of the kernel (`HostSum1`) give the sum of the
terms.

* `value_small..`: the value of a small table, a product of short factors, from its test;
* `value_family..`: the value of a family of the sum of the host;
* `terms_perm`: the terms of the families are all terms of the set on the host;
* `sum_termLabels`: **the terms on the host 1 add up to the stored target**.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.FourLoop.LineTrace hiding Point
open QED.FourLoop.LineTrace (Point)
open QED.FourLoop.GroupV.Word hiding Point
open QED.FourLoop.GroupV.TraceLabels

namespace QED.FourLoop.GroupV.SetThree.Traces.Host1

/-! ### The small tables -/

/-- The value of the small table 00: a product of 1 factor. -/
theorem value_small00 (d : ℝ) : HasProductValue (hostPhotons 1) (hostDots 1) d small00 (1/2)
    [.mass [0, 0] 0] := by
  have h := val_of_sum (W := 11) (N := 35) (D' := 2) (m := 1) (fs := [smallFamily00])
      (tab := small00) (d := d) (q := 1/2) (Ps :=
      [(([.mass [0, 0] 0] : List ReadingFactor).map
      (factorLabels (hostPhotons 1) (hostDots 1) d)).prod])
    (by norm_num) (by norm_num) (by norm_num)
    (fun f hf => by
      obtain rfl := List.mem_singleton.1 hf
      exact fam_fits run_factor05.fits run_factor05.size rfl rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallTest00_eq (by norm_num)
    fun ho => .cons (pval_step (xs := []) (f := smallFamily00) (L := Factor05.lay) (r := [])
        (κ := 0) (by constructor <;> decide +kernel) (ho _ List.mem_cons_self) (by decide +kernel)
        pval_nil (value_factor05 d) (by decide +kernel)) .nil
  rw [List.sum_singleton, show ((1/2 : ℚ) / (1 : ℕ) : ℚ) = 1/2 by norm_num] at h
  exact h

/-! ### The families -/

/-- The value of the family 00, from the run of `ABACDBCDPart1`. -/
theorem value_family00 (ho : family00.Ok) (d : ℝ) : HasValue d family00.list 32
    (partLabels d ABACDBCDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACDBCDPart1.line (true, [0])) := by
  have h := val_step (f := family00) (q := 1) (c := 2) (q' := 32) (Q := 1) (L := ABACDBCDPart1.lay)
      (r := []) (κ := 1) (by constructor <;> decide +kernel) ho (by decide +kernel)
      (TraceLabels.val_one d) (value_ABACDBCDPart1 d) (by decide +kernel)
  rwa [one_mul] at h

/-- The value of the family 01, from the run of `ABACDBCDPart2`. -/
theorem value_family01 (ho : family01.Ok) (d : ℝ) : HasValue d family01.list 32
    (partLabels d ABACDBCDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACDBCDPart1.line (false, [1])) := by
  have h := val_step (f := family01) (q := 1) (c := 2) (q' := 32) (Q := 1) (L := ABACDBCDPart2.lay)
      (r := []) (κ := 1) (by constructor <;> decide +kernel) ho (by decide +kernel)
      (TraceLabels.val_one d) (value_ABACDBCDPart2 d) (by decide +kernel)
  rwa [one_mul] at h

/-- The value of the family 02, from the run of `ABACDBCDPart3`. -/
theorem value_family02 (ho : family02.Ok) (d : ℝ) : HasValue d family02.list 32
    (partLabels d ABACDBCDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACDBCDPart1.line (false, [2, 3, 4])) := by
  have h := val_step (f := family02) (q := 1) (c := 2) (q' := 32) (Q := 1) (L := ABACDBCDPart3.lay)
      (r := []) (κ := 1) (by constructor <;> decide +kernel) ho (by decide +kernel)
      (TraceLabels.val_one d) (value_ABACDBCDPart3 d) (by decide +kernel)
  rwa [one_mul] at h

/-- The value of the family 03, from the run of `ABACDBCDPart4`. -/
theorem value_family03 (ho : family03.Ok) (d : ℝ) : HasValue d family03.list 32
    (partLabels d ABACDBCDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACDBCDPart1.line (false, [5, 6])) := by
  have h := val_step (f := family03) (q := 1) (c := 2) (q' := 32) (Q := 1) (L := ABACDBCDPart4.lay)
      (r := []) (κ := 1) (by constructor <;> decide +kernel) ho (by decide +kernel)
      (TraceLabels.val_one d) (value_ABACDBCDPart4 d) (by decide +kernel)
  rwa [one_mul] at h

/-- The value of the family 04, from the run of `ABACDBCDPart5`. -/
theorem value_family04 (ho : family04.Ok) (d : ℝ) : HasValue d family04.list 32
    (partLabels d ABACDBCDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACDBCDPart1.line (false, [7])) := by
  have h := val_step (f := family04) (q := 1) (c := 2) (q' := 32) (Q := 1) (L := ABACDBCDPart5.lay)
      (r := []) (κ := 1) (by constructor <;> decide +kernel) ho (by decide +kernel)
      (TraceLabels.val_one d) (value_ABACDBCDPart5 d) (by decide +kernel)
  rwa [one_mul] at h

/-- The value of the family 05, from the run of `ABCABDDCPart1`. -/
theorem value_family05 (ho : family05.Ok) (d : ℝ) : HasValue d family05.list 32
    (partLabels d ABCABDDCPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABCABDDCPart1.line (true, [0, 1, 2])) := by
  have h := val_step (f := family05) (q := 1) (c := 2) (q' := 32) (Q := 1) (L := ABCABDDCPart1.lay)
      (r := []) (κ := 1) (by constructor <;> decide +kernel) ho (by decide +kernel)
      (TraceLabels.val_one d) (value_ABCABDDCPart1 d) (by decide +kernel)
  rwa [one_mul] at h

/-- The value of the family 06, from the run of `ABCABDDCPart2`. -/
theorem value_family06 (ho : family06.Ok) (d : ℝ) : HasValue d family06.list 32
    (partLabels d ABCABDDCPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABCABDDCPart1.line (false, [3, 4, 5, 6, 7])) := by
  have h := val_step (f := family06) (q := 1) (c := 2) (q' := 32) (Q := 1) (L := ABCABDDCPart2.lay)
      (r := []) (κ := 1) (by constructor <;> decide +kernel) ho (by decide +kernel)
      (TraceLabels.val_one d) (value_ABCABDDCPart2 d) (by decide +kernel)
  rwa [one_mul] at h

/-- The value of the family 07, from the run of `ABACDDCB`. -/
theorem value_family07 (ho : family07.Ok) (d : ℝ) : HasValue d family07.list 32
    (([(2, [.vertex true [0, 1, 0, 2, 3, 3, 2, 1] 3 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 1) (hostDots 1) d)).sum := by
  have h := val_step (f := family07) (q := 1) (c := 2) (q' := 32) (Q := 1) (L := ABACDDCB.lay)
      (r := []) (κ := 1) (by constructor <;> decide +kernel) ho (by decide +kernel)
      (TraceLabels.val_one d) (value_ABACDDCB d) (by decide +kernel)
  rwa [one_mul] at h

/-- The value of the family 08, from the run of `ABBCDDCA`. -/
theorem value_family08 (ho : family08.Ok) (d : ℝ) : HasValue d family08.list 32
    (([(2, [.vertex true [1, 0, 0, 2, 3, 3, 2, 1] 3 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 1) (hostDots 1) d)).sum := by
  have h := val_step (f := family08) (q := 1) (c := 2) (q' := 32) (Q := 1) (L := ABBCDDCA.lay)
      (r := []) (κ := 1) (by constructor <;> decide +kernel) ho (by decide +kernel)
      (TraceLabels.val_one d) (value_ABBCDDCA d) (by decide +kernel)
  rwa [one_mul] at h

/-- The value of the family 09, a product whose last factor is from the run of
`Factor04`. -/
theorem value_family09 (ho : family09.Ok) (d : ℝ) : HasValue d family09.list 32
    (([(-1, [.vertex true [1, 2, 3, 3, 2, 1] 5 0 1, .mass [0, 0] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 1) (hostDots 1) d)).sum := by
  have h := pval_step (f := family09) (c := 2) (q' := -8) (L := Factor04.lay) (r := []) (κ := 1)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small00 d).scale (-1))
      (value_factor04 d) (by decide +kernel)
  have h1 := h.term (q' := 32) (c := -1) (ys :=
      [.vertex true [1, 2, 3, 3, 2, 1] 5 0 1, .mass [0, 0] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 10, a product whose last factor is from the run of
`Factor09`. -/
theorem value_family10 (ho : family10.Ok) (d : ℝ) : HasValue d family10.list 32
    (([(-1, [.vertex true [1, 2, 3, 1, 2, 3] 5 0 1, .mass [0, 0] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 1) (hostDots 1) d)).sum := by
  have h := pval_step (f := family10) (c := 2) (q' := -8) (L := Factor09.lay) (r := []) (κ := 1)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small00 d).scale (-1))
      (value_factor09 d) (by decide +kernel)
  have h1 := h.term (q' := 32) (c := -1) (ys :=
      [.vertex true [1, 2, 3, 1, 2, 3] 5 0 1, .mass [0, 0] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 11, a product whose last factor is from the run of
`Factor35`. -/
theorem value_family11 (ho : family11.Ok) (d : ℝ) : HasValue d family11.list 32
    (([(-1, [.vertex true [1, 2, 3, 3, 2, 1] 1 1 0, .mass [0, 0] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 1) (hostDots 1) d)).sum := by
  have h := pval_step (f := family11) (c := 2) (q' := -8) (L := Factor35.lay) (r := []) (κ := 1)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small00 d).scale (-1))
      (value_factor35 d) (by decide +kernel)
  have h1 := h.term (q' := 32) (c := -1) (ys :=
      [.vertex true [1, 2, 3, 3, 2, 1] 1 1 0, .mass [0, 0] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 12, a product whose last factor is from the run of
`Factor39`. -/
theorem value_family12 (ho : family12.Ok) (d : ℝ) : HasValue d family12.list 32
    (([(-1, [.vertex true [1, 2, 3, 1, 2, 3] 1 1 0, .mass [0, 0] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 1) (hostDots 1) d)).sum := by
  have h := pval_step (f := family12) (c := 2) (q' := -8) (L := Factor39.lay) (r := []) (κ := 1)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small00 d).scale (-1))
      (value_factor39 d) (by decide +kernel)
  have h1 := h.term (q' := 32) (c := -1) (ys :=
      [.vertex true [1, 2, 3, 1, 2, 3] 1 1 0, .mass [0, 0] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-! ### The sum of the host -/

/-- The terms of each family; the words in parts are not in this list. -/
def groups : List (List ReadingTerm) :=
  [[(2, [.vertex true [0, 1, 0, 2, 3, 3, 2, 1] 3 0 0])],
   [(2, [.vertex true [1, 0, 0, 2, 3, 3, 2, 1] 3 0 0])],
   [(-1, [.vertex true [1, 2, 3, 3, 2, 1] 5 0 1, .mass [0, 0] 0])],
   [(-1, [.vertex true [1, 2, 3, 1, 2, 3] 5 0 1, .mass [0, 0] 0])],
   [(-1, [.vertex true [1, 2, 3, 3, 2, 1] 1 1 0, .mass [0, 0] 0])],
   [(-1, [.vertex true [1, 2, 3, 1, 2, 3] 1 1 0, .mass [0, 0] 0])]]

/-- The terms of the families are the terms of the set on the host. -/
theorem terms_perm : ((setThreeTerms.filter fun κ => κ.1 = 1).map Prod.snd).Perm
    ((2, [.vertex true [0, 1, 0, 2, 3, 1, 2, 3] 3 0 0]) ::
    (2, [.vertex true [3, 2, 1, 3, 2, 0, 0, 1] 5 0 0]) :: groups.flatten) := by
  decide +kernel

/-- **The terms on the host 1 add up to the stored target.** -/
theorem sum_termLabels (d : ℝ) :
    ((setThreeTerms.filter fun κ => κ.1 = 1).map fun κ => termLabels (hostPhotons κ.1)
        (hostDots κ.1) d κ.2).sum =
      targetOnHost hostLabels setThreeTarget.coefficientsOf (fun _ => [1]) 1 d := by
  have h := val_of_rows (W := 89) (N := 803) (D' := 8) (m := 2) (n := 1545) (fs := fams)
      (l := targetChunks1) (d := d) (q := 32) (Ps :=
      (([(true, [0]), (false, [1]), (false, [2, 3, 4]), (false, [5, 6]), (false, [7])] : List
      (Bool × List ℕ)).map (partLabels d ABACDBCDPart1.gram num 8
      [.photon 0, .photon 1, .photon 2, .photon 3] 2 ABACDBCDPart1.line)) ++
      ((([(true, [0, 1, 2]), (false, [3, 4, 5, 6, 7])] : List (Bool × List ℕ)).map
      (partLabels d ABCABDDCPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
      ABCABDDCPart1.line)) ++ (groups.map fun g => (g.map
      (termLabels (hostPhotons 1) (hostDots 1) d)).sum)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel)
        (by decide +kernel) (by decide +kernel) test_eq (by norm_num) ?_
  · rw [show ((32 : ℚ) / (2 : ℕ) : ℚ) = 16 by decide +kernel] at h
    rw [← host_value setThreeTarget 1 h, host_terms terms_perm]
    simp only [List.sum_append, groups_sum, List.map_cons, List.sum_cons, ← sum_parts_ABACDBCD d,
        ← sum_parts_ABCABDDC d]
  · simp only [fams, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fam_fits run_ABACDBCDPart1.fits run_ABACDBCDPart1.size rfl rfl,
      fam_fits run_ABACDBCDPart2.fits run_ABACDBCDPart2.size rfl rfl,
      fam_fits run_ABACDBCDPart3.fits run_ABACDBCDPart3.size rfl rfl,
      fam_fits run_ABACDBCDPart4.fits run_ABACDBCDPart4.size rfl rfl,
      fam_fits run_ABACDBCDPart5.fits run_ABACDBCDPart5.size rfl rfl,
      fam_fits run_ABCABDDCPart1.fits run_ABCABDDCPart1.size rfl rfl,
      fam_fits run_ABCABDDCPart2.fits run_ABCABDDCPart2.size rfl rfl,
      fam_fits run_ABACDDCB.fits run_ABACDDCB.size rfl rfl,
      fam_fits run_ABBCDDCA.fits run_ABBCDDCA.size rfl rfl,
      fam_fits run_factor04.fits run_factor04.size rfl rfl,
      fam_fits run_factor09.fits run_factor09.size rfl rfl,
      fam_fits run_factor35.fits run_factor35.size rfl rfl,
      fam_fits run_factor39.fits run_factor39.size rfl rfl⟩
  · intro ho
    refine .cons (value_family00 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family01 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family02 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family03 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family04 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family05 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family06 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family07 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family08 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family09 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family10 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family11 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family12 (ho _ (by simp [fams])) d) ?_
    exact .nil

end QED.FourLoop.GroupV.SetThree.Traces.Host1

end
