/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Traces.HostRuns3
public import QED.FourLoop.GroupV.SetThree.Traces.HostSum3
public import QED.FourLoop.GroupV.SetThreeTerms
public import QED.FourLoop.GroupV.SetThree.Target

/-!
# The terms of set 3 on the host 3

The values of the runs (`HostRuns3`) and the sum of the kernel (`HostSum3`) give the sum of the
terms.

* `value_family..`: the value of a family of the sum of the host;
* `terms_perm`: the terms of the families are all terms of the set on the host;
* `sum_termLabels`: **the terms on the host 3 add up to the stored target**.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.FourLoop.LineTrace hiding Point
open QED.FourLoop.LineTrace (Point)
open QED.FourLoop.GroupV.Word hiding Point
open QED.FourLoop.GroupV.TraceLabels

namespace QED.FourLoop.GroupV.SetThree.Traces.Host3

/-! ### The families -/

/-- The value of the family 00, from the run of `ABACDCBDPart1`. -/
theorem value_family00 (ho : family00.Ok) (d : ℝ) : HasValue d family00.list 32
    (partLabels d ABACDCBDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACDCBDPart1.line (true, [0, 1, 2, 3])) := by
  have h := val_step (f := family00) (q := 1) (c := 2) (q' := 32) (Q := 1) (L := ABACDCBDPart1.lay)
      (r := []) (κ := 3) (by constructor <;> decide +kernel) ho (by decide +kernel)
      (TraceLabels.val_one d) (value_ABACDCBDPart1 d) (by decide +kernel)
  rwa [one_mul] at h

/-- The value of the family 01, from the run of `ABACDCBDPart2`. -/
theorem value_family01 (ho : family01.Ok) (d : ℝ) : HasValue d family01.list 32
    (partLabels d ABACDCBDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACDCBDPart1.line (false, [4, 5])) := by
  have h := val_step (f := family01) (q := 1) (c := 2) (q' := 32) (Q := 1) (L := ABACDCBDPart2.lay)
      (r := []) (κ := 3) (by constructor <;> decide +kernel) ho (by decide +kernel)
      (TraceLabels.val_one d) (value_ABACDCBDPart2 d) (by decide +kernel)
  rwa [one_mul] at h

/-- The value of the family 02, from the run of `ABACDCBDPart3`. -/
theorem value_family02 (ho : family02.Ok) (d : ℝ) : HasValue d family02.list 32
    (partLabels d ABACDCBDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACDCBDPart1.line (false, [6, 7])) := by
  have h := val_step (f := family02) (q := 1) (c := 2) (q' := 32) (Q := 1) (L := ABACDCBDPart3.lay)
      (r := []) (κ := 3) (by constructor <;> decide +kernel) ho (by decide +kernel)
      (TraceLabels.val_one d) (value_ABACDCBDPart3 d) (by decide +kernel)
  rwa [one_mul] at h

/-- The value of the family 03, from the run of `ABACCDBD`. -/
theorem value_family03 (ho : family03.Ok) (d : ℝ) : HasValue d family03.list 32
    (([(2, [.vertex true [0, 1, 0, 2, 2, 3, 1, 3] 3 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 3) (hostDots 3) d)).sum := by
  have h := val_step (f := family03) (q := 1) (c := 2) (q' := 32) (Q := 1) (L := ABACCDBD.lay)
      (r := []) (κ := 3) (by constructor <;> decide +kernel) ho (by decide +kernel)
      (TraceLabels.val_one d) (value_ABACCDBD d) (by decide +kernel)
  rwa [one_mul] at h

/-- The value of the family 04, from the run of `ABACCDDB`. -/
theorem value_family04 (ho : family04.Ok) (d : ℝ) : HasValue d family04.list 32
    (([(2, [.vertex true [0, 1, 0, 2, 2, 3, 3, 1] 3 0 0]),
    (2, [.vertex true [0, 1, 0, 2, 2, 3, 3, 1] 5 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 3) (hostDots 3) d)).sum := by
  have h := val_step (f := family04) (q := 1) (c := 2) (q' := 32) (Q := 1) (L := ABACCDDB.lay)
      (r := []) (κ := 3) (by constructor <;> decide +kernel) ho (by decide +kernel)
      (TraceLabels.val_one d) (value_ABACCDDB d) (by decide +kernel)
  rwa [one_mul] at h

/-- The value of the family 05, from the run of `ABACDCDB`. -/
theorem value_family05 (ho : family05.Ok) (d : ℝ) : HasValue d family05.list 32
    (([(2, [.vertex true [0, 1, 0, 2, 3, 2, 3, 1] 3 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 3) (hostDots 3) d)).sum := by
  have h := val_step (f := family05) (q := 1) (c := 2) (q' := 32) (Q := 1) (L := ABACDCDB.lay)
      (r := []) (κ := 3) (by constructor <;> decide +kernel) ho (by decide +kernel)
      (TraceLabels.val_one d) (value_ABACDCDB d) (by decide +kernel)
  rwa [one_mul] at h

/-- The value of the family 06, from the run of `ABBCCDDA`. -/
theorem value_family06 (ho : family06.Ok) (d : ℝ) : HasValue d family06.list 32
    (([(2, [.vertex true [1, 0, 0, 2, 2, 3, 3, 1] 3 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 3) (hostDots 3) d)).sum := by
  have h := val_step (f := family06) (q := 1) (c := 2) (q' := 32) (Q := 1) (L := ABBCCDDA.lay)
      (r := []) (κ := 3) (by constructor <;> decide +kernel) ho (by decide +kernel)
      (TraceLabels.val_one d) (value_ABBCCDDA d) (by decide +kernel)
  rwa [one_mul] at h

/-- The value of the family 07, from the run of `ABBCDCDA`. -/
theorem value_family07 (ho : family07.Ok) (d : ℝ) : HasValue d family07.list 32
    (([(2, [.vertex true [1, 0, 0, 2, 3, 2, 3, 1] 3 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 3) (hostDots 3) d)).sum := by
  have h := val_step (f := family07) (q := 1) (c := 2) (q' := 32) (Q := 1) (L := ABBCDCDA.lay)
      (r := []) (κ := 3) (by constructor <;> decide +kernel) ho (by decide +kernel)
      (TraceLabels.val_one d) (value_ABBCDCDA d) (by decide +kernel)
  rwa [one_mul] at h

/-- The value of the family 08, from the run of `ABCACDDB`. -/
theorem value_family08 (ho : family08.Ok) (d : ℝ) : HasValue d family08.list 32
    (([(2, [.vertex true [3, 1, 2, 3, 2, 0, 0, 1] 5 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 3) (hostDots 3) d)).sum := by
  have h := val_step (f := family08) (q := 1) (c := 2) (q' := 32) (Q := 1) (L := ABCACDDB.lay)
      (r := []) (κ := 3) (by constructor <;> decide +kernel) ho (by decide +kernel)
      (TraceLabels.val_one d) (value_ABCACDDB d) (by decide +kernel)
  rwa [one_mul] at h

/-! ### The sum of the host -/

/-- The terms of each family; the words in parts are not in this list. -/
def groups : List (List ReadingTerm) :=
  [[(2, [.vertex true [0, 1, 0, 2, 2, 3, 1, 3] 3 0 0])],
   [(2, [.vertex true [0, 1, 0, 2, 2, 3, 3, 1] 3 0 0]),
       (2, [.vertex true [0, 1, 0, 2, 2, 3, 3, 1] 5 0 0])],
   [(2, [.vertex true [0, 1, 0, 2, 3, 2, 3, 1] 3 0 0])],
   [(2, [.vertex true [1, 0, 0, 2, 2, 3, 3, 1] 3 0 0])],
   [(2, [.vertex true [1, 0, 0, 2, 3, 2, 3, 1] 3 0 0])],
   [(2, [.vertex true [3, 1, 2, 3, 2, 0, 0, 1] 5 0 0])]]

/-- The terms of the families are the terms of the set on the host. -/
theorem terms_perm : ((setThreeTerms.filter fun κ => κ.1 = 3).map Prod.snd).Perm
    ((2, [.vertex true [0, 1, 0, 2, 3, 2, 1, 3] 3 0 0]) :: groups.flatten) := by
  decide +kernel

/-- **The terms on the host 3 add up to the stored target.** -/
theorem sum_termLabels (d : ℝ) :
    ((setThreeTerms.filter fun κ => κ.1 = 3).map fun κ => termLabels (hostPhotons κ.1)
        (hostDots κ.1) d κ.2).sum =
      targetOnHost hostLabels setThreeTarget.coefficientsOf (fun _ => [1]) 3 d := by
  have h := val_of_rows (W := 92) (N := 829) (D' := 8) (m := 2) (n := 1052) (fs := fams)
      (l := targetChunks3) (d := d) (q := 32) (Ps :=
      (([(true, [0, 1, 2, 3]), (false, [4, 5]), (false, [6, 7])] : List (Bool × List ℕ)).map
      (partLabels d ABACDCBDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
      ABACDCBDPart1.line)) ++ (groups.map fun g => (g.map
      (termLabels (hostPhotons 3) (hostDots 3) d)).sum))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel)
        (by decide +kernel) (by decide +kernel) test_eq (by norm_num) ?_
  · rw [show ((32 : ℚ) / (2 : ℕ) : ℚ) = 16 by decide +kernel] at h
    rw [← host_value setThreeTarget 3 h, host_terms terms_perm]
    simp only [List.sum_append, groups_sum, List.map_cons, List.sum_cons, ← sum_parts_ABACDCBD d]
  · simp only [fams, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fam_fits run_ABACDCBDPart1.fits run_ABACDCBDPart1.size rfl rfl,
      fam_fits run_ABACDCBDPart2.fits run_ABACDCBDPart2.size rfl rfl,
      fam_fits run_ABACDCBDPart3.fits run_ABACDCBDPart3.size rfl rfl,
      fam_fits run_ABACCDBD.fits run_ABACCDBD.size rfl rfl,
      fam_fits run_ABACCDDB.fits run_ABACCDDB.size rfl rfl,
      fam_fits run_ABACDCDB.fits run_ABACDCDB.size rfl rfl,
      fam_fits run_ABBCCDDA.fits run_ABBCCDDA.size rfl rfl,
      fam_fits run_ABBCDCDA.fits run_ABBCDCDA.size rfl rfl,
      fam_fits run_ABCACDDB.fits run_ABCACDDB.size rfl rfl⟩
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
    exact .nil

end QED.FourLoop.GroupV.SetThree.Traces.Host3

end
