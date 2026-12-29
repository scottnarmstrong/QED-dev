/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Traces.HostRuns0
public import QED.FourLoop.GroupV.SetThree.Traces.HostSum0
public import QED.FourLoop.GroupV.SetThreeTerms
public import QED.FourLoop.GroupV.SetThree.Target

/-!
# The terms of set 3 on the host 0

The values of the runs (`HostRuns0`) and the sum of the kernel (`HostSum0`) give the sum of the
terms.

* `value_small..`: the value of a small table, a product of short factors, from its test;
* `value_family..`: the value of a family of the sum of the host;
* `terms_perm`: the terms of the families are all terms of the set on the host;
* `sum_termLabels`: **the terms on the host 0 add up to the stored target**.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.FourLoop.LineTrace hiding Point
open QED.FourLoop.LineTrace (Point)
open QED.FourLoop.GroupV.Word hiding Point
open QED.FourLoop.GroupV.TraceLabels

namespace QED.FourLoop.GroupV.SetThree.Traces.Host0

/-! ### The small tables -/

/-- The value of the small table 00: a product of 1 factor. -/
theorem value_small00 (d : ℝ) : HasProductValue (hostPhotons 0) (hostDots 0) d small00 (1/2)
    [.mass [3, 3] 0] := by
  have h := val_of_sum (W := 11) (N := 35) (D' := 2) (m := 1) (fs := [smallFamily00])
      (tab := small00) (d := d) (q := 1/2) (Ps :=
      [(([.mass [3, 3] 0] : List ReadingFactor).map
      (factorLabels (hostPhotons 0) (hostDots 0) d)).prod])
    (by norm_num) (by norm_num) (by norm_num)
    (fun f hf => by
      obtain rfl := List.mem_singleton.1 hf
      exact fam_fits run_factor01.fits run_factor01.size rfl rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallTest00_eq (by norm_num)
    fun ho => .cons (pval_step (xs := []) (f := smallFamily00) (L := Factor01.lay) (r := [])
        (κ := 0) (by constructor <;> decide +kernel) (ho _ List.mem_cons_self) (by decide +kernel)
        pval_nil (value_factor01 d) (by decide +kernel)) .nil
  rw [List.sum_singleton, show ((1/2 : ℚ) / (1 : ℕ) : ℚ) = 1/2 by norm_num] at h
  exact h

/-- The value of the small table 01: a product of 1 factor. -/
theorem value_small01 (d : ℝ) : HasProductValue (hostPhotons 0) (hostDots 0) d small01 (1/2)
    [.mass [2, 2] 0] := by
  have h := val_of_sum (W := 11) (N := 35) (D' := 2) (m := 1) (fs := [smallFamily01])
      (tab := small01) (d := d) (q := 1/2) (Ps :=
      [(([.mass [2, 2] 0] : List ReadingFactor).map
      (factorLabels (hostPhotons 0) (hostDots 0) d)).prod])
    (by norm_num) (by norm_num) (by norm_num)
    (fun f hf => by
      obtain rfl := List.mem_singleton.1 hf
      exact fam_fits run_factor16.fits run_factor16.size rfl rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallTest01_eq (by norm_num)
    fun ho => .cons (pval_step (xs := []) (f := smallFamily01) (L := Factor16.lay) (r := [])
        (κ := 0) (by constructor <;> decide +kernel) (ho _ List.mem_cons_self) (by decide +kernel)
        pval_nil (value_factor16 d) (by decide +kernel)) .nil
  rw [List.sum_singleton, show ((1/2 : ℚ) / (1 : ℕ) : ℚ) = 1/2 by norm_num] at h
  exact h

/-- The value of the small table 02: a product of 2 factors. -/
theorem value_small02 (d : ℝ) : HasProductValue (hostPhotons 0) (hostDots 0) d small02 (1/4)
    [.mass [2, 2] 0, .mass [3, 3] 0] := by
  have h := val_of_sum (W := 14) (N := 57) (D' := 3) (m := 1) (fs := [smallFamily02])
      (tab := small02) (d := d) (q := 1/4) (Ps :=
      [(([.mass [2, 2] 0, .mass [3, 3] 0] : List ReadingFactor).map
      (factorLabels (hostPhotons 0) (hostDots 0) d)).prod])
    (by norm_num) (by norm_num) (by norm_num)
    (fun f hf => by
      obtain rfl := List.mem_singleton.1 hf
      exact fam_fits run_factor01.fits run_factor01.size rfl rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallTest02_eq (by norm_num)
    fun ho => .cons (pval_step (xs := [.mass [2, 2] 0]) (f := smallFamily02) (L := Factor01.lay)
        (r := []) (κ := 0) (by constructor <;> decide +kernel) (ho _ List.mem_cons_self)
        (by decide +kernel) (value_small01 d) (value_factor01 d) (by decide +kernel)) .nil
  rw [List.sum_singleton, show ((1/4 : ℚ) / (1 : ℕ) : ℚ) = 1/4 by norm_num] at h
  exact h

/-- The value of the small table 03: a product of 1 factor. -/
theorem value_small03 (d : ℝ) : HasProductValue (hostPhotons 0) (hostDots 0) d small03 (1/2)
    [.mass [2, 3, 2, 3] 0] := by
  have h := val_of_sum (W := 21) (N := 85) (D' := 3) (m := 2) (fs := [smallFamily03])
      (tab := small03) (d := d) (q := 1) (Ps :=
      [(([.mass [2, 3, 2, 3] 0] : List ReadingFactor).map
      (factorLabels (hostPhotons 0) (hostDots 0) d)).prod])
    (by norm_num) (by norm_num) (by norm_num)
    (fun f hf => by
      obtain rfl := List.mem_singleton.1 hf
      exact fam_fits run_factor21.fits run_factor21.size rfl rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallTest03_eq (by norm_num)
    fun ho => .cons (pval_step (xs := []) (f := smallFamily03) (L := Factor21.lay) (r := [])
        (κ := 0) (by constructor <;> decide +kernel) (ho _ List.mem_cons_self) (by decide +kernel)
        pval_nil (value_factor21 d) (by decide +kernel)) .nil
  rw [List.sum_singleton, show ((1 : ℚ) / (2 : ℕ) : ℚ) = 1/2 by norm_num] at h
  exact h

/-- The value of the small table 04: a product of 2 factors. -/
theorem value_small04 (d : ℝ) : HasProductValue (hostPhotons 0) (hostDots 0) d small04 (1/32)
    [.mass [3, 3] 0, .vertex true [0, 0] 1 1 1] := by
  have h := val_of_sum (W := 43) (N := 303) (D' := 6) (m := 64) (fs := [smallFamily04])
      (tab := small04) (d := d) (q := 2) (Ps :=
      [(([.mass [3, 3] 0, .vertex true [0, 0] 1 1 1] : List ReadingFactor).map
      (factorLabels (hostPhotons 0) (hostDots 0) d)).prod])
    (by norm_num) (by norm_num) (by norm_num)
    (fun f hf => by
      obtain rfl := List.mem_singleton.1 hf
      exact fam_fits run_factor23.fits run_factor23.size rfl rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallTest04_eq (by norm_num)
    fun ho => .cons (pval_step (xs := [.mass [3, 3] 0]) (f := smallFamily04) (L := Factor23.lay)
        (r := []) (κ := 0) (by constructor <;> decide +kernel) (ho _ List.mem_cons_self)
        (by decide +kernel) (value_small00 d) (value_factor23 d) (by decide +kernel)) .nil
  rw [List.sum_singleton, show ((2 : ℚ) / (64 : ℕ) : ℚ) = 1/32 by norm_num] at h
  exact h

/-- The value of the small table 05: a product of 1 factor. -/
theorem value_small05 (d : ℝ) : HasProductValue (hostPhotons 0) (hostDots 0) d small05 (1/2)
    [.mass [2, 3, 3, 2] 0] := by
  have h := val_of_sum (W := 21) (N := 85) (D' := 3) (m := 2) (fs := [smallFamily05])
      (tab := small05) (d := d) (q := 1) (Ps :=
      [(([.mass [2, 3, 3, 2] 0] : List ReadingFactor).map
      (factorLabels (hostPhotons 0) (hostDots 0) d)).prod])
    (by norm_num) (by norm_num) (by norm_num)
    (fun f hf => by
      obtain rfl := List.mem_singleton.1 hf
      exact fam_fits run_factor25.fits run_factor25.size rfl rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallTest05_eq (by norm_num)
    fun ho => .cons (pval_step (xs := []) (f := smallFamily05) (L := Factor25.lay) (r := [])
        (κ := 0) (by constructor <;> decide +kernel) (ho _ List.mem_cons_self) (by decide +kernel)
        pval_nil (value_factor25 d) (by decide +kernel)) .nil
  rw [List.sum_singleton, show ((1 : ℚ) / (2 : ℕ) : ℚ) = 1/2 by norm_num] at h
  exact h

/-- The value of the small table 06: a product of 2 factors. -/
theorem value_small06 (d : ℝ) : HasProductValue (hostPhotons 0) (hostDots 0) d small06 (1/8)
    [.mass [2, 2] 0, .mass [3, 3] 1] := by
  have h := val_of_sum (W := 15) (N := 61) (D' := 3) (m := 2) (fs := [smallFamily06])
      (tab := small06) (d := d) (q := 1/4) (Ps :=
      [(([.mass [2, 2] 0, .mass [3, 3] 1] : List ReadingFactor).map
      (factorLabels (hostPhotons 0) (hostDots 0) d)).prod])
    (by norm_num) (by norm_num) (by norm_num)
    (fun f hf => by
      obtain rfl := List.mem_singleton.1 hf
      exact fam_fits run_factor27.fits run_factor27.size rfl rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallTest06_eq (by norm_num)
    fun ho => .cons (pval_step (xs := [.mass [2, 2] 0]) (f := smallFamily06) (L := Factor27.lay)
        (r := []) (κ := 0) (by constructor <;> decide +kernel) (ho _ List.mem_cons_self)
        (by decide +kernel) (value_small01 d) (value_factor27 d) (by decide +kernel)) .nil
  rw [List.sum_singleton, show ((1/4 : ℚ) / (2 : ℕ) : ℚ) = 1/8 by norm_num] at h
  exact h

/-- The value of the small table 07: a product of 1 factor. -/
theorem value_small07 (d : ℝ) : HasProductValue (hostPhotons 0) (hostDots 0) d small07 (1/2)
    [.mass [1, 1] 0] := by
  have h := val_of_sum (W := 11) (N := 35) (D' := 2) (m := 1) (fs := [smallFamily07])
      (tab := small07) (d := d) (q := 1/2) (Ps :=
      [(([.mass [1, 1] 0] : List ReadingFactor).map
      (factorLabels (hostPhotons 0) (hostDots 0) d)).prod])
    (by norm_num) (by norm_num) (by norm_num)
    (fun f hf => by
      obtain rfl := List.mem_singleton.1 hf
      exact fam_fits run_factor28.fits run_factor28.size rfl rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallTest07_eq (by norm_num)
    fun ho => .cons (pval_step (xs := []) (f := smallFamily07) (L := Factor28.lay) (r := [])
        (κ := 0) (by constructor <;> decide +kernel) (ho _ List.mem_cons_self) (by decide +kernel)
        pval_nil (value_factor28 d) (by decide +kernel)) .nil
  rw [List.sum_singleton, show ((1/2 : ℚ) / (1 : ℕ) : ℚ) = 1/2 by norm_num] at h
  exact h

/-- The value of the small table 08: a product of 2 factors. -/
theorem value_small08 (d : ℝ) : HasProductValue (hostPhotons 0) (hostDots 0) d small08 (1/8)
    [.mass [1, 1] 0, .mass [2, 2] 1] := by
  have h := val_of_sum (W := 15) (N := 61) (D' := 3) (m := 2) (fs := [smallFamily08])
      (tab := small08) (d := d) (q := 1/4) (Ps :=
      [(([.mass [1, 1] 0, .mass [2, 2] 1] : List ReadingFactor).map
      (factorLabels (hostPhotons 0) (hostDots 0) d)).prod])
    (by norm_num) (by norm_num) (by norm_num)
    (fun f hf => by
      obtain rfl := List.mem_singleton.1 hf
      exact fam_fits run_factor29.fits run_factor29.size rfl rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallTest08_eq (by norm_num)
    fun ho => .cons (pval_step (xs := [.mass [1, 1] 0]) (f := smallFamily08) (L := Factor29.lay)
        (r := []) (κ := 0) (by constructor <;> decide +kernel) (ho _ List.mem_cons_self)
        (by decide +kernel) (value_small07 d) (value_factor29 d) (by decide +kernel)) .nil
  rw [List.sum_singleton, show ((1/4 : ℚ) / (2 : ℕ) : ℚ) = 1/8 by norm_num] at h
  exact h

/-- The value of the small table 09: a product of 3 factors. -/
theorem value_small09 (d : ℝ) : HasProductValue (hostPhotons 0) (hostDots 0) d small09 (1/16)
    [.mass [1, 1] 0, .mass [2, 2] 1, .mass [3, 3] 0] := by
  have h := val_of_sum (W := 18) (N := 91) (D' := 4) (m := 1) (fs := [smallFamily09])
      (tab := small09) (d := d) (q := 1/16) (Ps :=
      [(([.mass [1, 1] 0, .mass [2, 2] 1, .mass [3, 3] 0] : List ReadingFactor).map
      (factorLabels (hostPhotons 0) (hostDots 0) d)).prod])
    (by norm_num) (by norm_num) (by norm_num)
    (fun f hf => by
      obtain rfl := List.mem_singleton.1 hf
      exact fam_fits run_factor01.fits run_factor01.size rfl rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallTest09_eq (by norm_num)
    fun ho => .cons (pval_step (xs := [.mass [1, 1] 0, .mass [2, 2] 1]) (f := smallFamily09)
        (L := Factor01.lay) (r := []) (κ := 0) (by constructor <;> decide +kernel)
        (ho _ List.mem_cons_self) (by decide +kernel) (value_small08 d) (value_factor01 d)
        (by decide +kernel)) .nil
  rw [List.sum_singleton, show ((1/16 : ℚ) / (1 : ℕ) : ℚ) = 1/16 by norm_num] at h
  exact h

/-- The value of the small table 10: a product of 2 factors. -/
theorem value_small10 (d : ℝ) : HasProductValue (hostPhotons 0) (hostDots 0) d small10 (1/4)
    [.mass [1, 1] 0, .mass [2, 2] 0] := by
  have h := val_of_sum (W := 14) (N := 57) (D' := 3) (m := 1) (fs := [smallFamily10])
      (tab := small10) (d := d) (q := 1/4) (Ps :=
      [(([.mass [1, 1] 0, .mass [2, 2] 0] : List ReadingFactor).map
      (factorLabels (hostPhotons 0) (hostDots 0) d)).prod])
    (by norm_num) (by norm_num) (by norm_num)
    (fun f hf => by
      obtain rfl := List.mem_singleton.1 hf
      exact fam_fits run_factor16.fits run_factor16.size rfl rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallTest10_eq (by norm_num)
    fun ho => .cons (pval_step (xs := [.mass [1, 1] 0]) (f := smallFamily10) (L := Factor16.lay)
        (r := []) (κ := 0) (by constructor <;> decide +kernel) (ho _ List.mem_cons_self)
        (by decide +kernel) (value_small07 d) (value_factor16 d) (by decide +kernel)) .nil
  rw [List.sum_singleton, show ((1/4 : ℚ) / (1 : ℕ) : ℚ) = 1/4 by norm_num] at h
  exact h

/-- The value of the small table 11: a product of 3 factors. -/
theorem value_small11 (d : ℝ) : HasProductValue (hostPhotons 0) (hostDots 0) d small11 (1/8)
    [.mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 0] := by
  have h := val_of_sum (W := 18) (N := 91) (D' := 4) (m := 1) (fs := [smallFamily11])
      (tab := small11) (d := d) (q := 1/8) (Ps :=
      [(([.mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 0] : List ReadingFactor).map
      (factorLabels (hostPhotons 0) (hostDots 0) d)).prod])
    (by norm_num) (by norm_num) (by norm_num)
    (fun f hf => by
      obtain rfl := List.mem_singleton.1 hf
      exact fam_fits run_factor01.fits run_factor01.size rfl rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallTest11_eq (by norm_num)
    fun ho => .cons (pval_step (xs := [.mass [1, 1] 0, .mass [2, 2] 0]) (f := smallFamily11)
        (L := Factor01.lay) (r := []) (κ := 0) (by constructor <;> decide +kernel)
        (ho _ List.mem_cons_self) (by decide +kernel) (value_small10 d) (value_factor01 d)
        (by decide +kernel)) .nil
  rw [List.sum_singleton, show ((1/8 : ℚ) / (1 : ℕ) : ℚ) = 1/8 by norm_num] at h
  exact h

/-- The value of the small table 12: a product of 2 factors. -/
theorem value_small12 (d : ℝ) : HasProductValue (hostPhotons 0) (hostDots 0) d small12 (1/32)
    [.mass [1, 1] 0, .vertex true [0, 0] 1 1 1] := by
  have h := val_of_sum (W := 43) (N := 303) (D' := 6) (m := 64) (fs := [smallFamily12])
      (tab := small12) (d := d) (q := 2) (Ps :=
      [(([.mass [1, 1] 0, .vertex true [0, 0] 1 1 1] : List ReadingFactor).map
      (factorLabels (hostPhotons 0) (hostDots 0) d)).prod])
    (by norm_num) (by norm_num) (by norm_num)
    (fun f hf => by
      obtain rfl := List.mem_singleton.1 hf
      exact fam_fits run_factor23.fits run_factor23.size rfl rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallTest12_eq (by norm_num)
    fun ho => .cons (pval_step (xs := [.mass [1, 1] 0]) (f := smallFamily12) (L := Factor23.lay)
        (r := []) (κ := 0) (by constructor <;> decide +kernel) (ho _ List.mem_cons_self)
        (by decide +kernel) (value_small07 d) (value_factor23 d) (by decide +kernel)) .nil
  rw [List.sum_singleton, show ((2 : ℚ) / (64 : ℕ) : ℚ) = 1/32 by norm_num] at h
  exact h

/-- The value of the small table 13: a product of 3 factors. -/
theorem value_small13 (d : ℝ) : HasProductValue (hostPhotons 0) (hostDots 0) d small13 (1/16)
    [.mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 1] := by
  have h := val_of_sum (W := 19) (N := 97) (D' := 4) (m := 2) (fs := [smallFamily13])
      (tab := small13) (d := d) (q := 1/8) (Ps :=
      [(([.mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 1] : List ReadingFactor).map
      (factorLabels (hostPhotons 0) (hostDots 0) d)).prod])
    (by norm_num) (by norm_num) (by norm_num)
    (fun f hf => by
      obtain rfl := List.mem_singleton.1 hf
      exact fam_fits run_factor27.fits run_factor27.size rfl rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallTest13_eq (by norm_num)
    fun ho => .cons (pval_step (xs := [.mass [1, 1] 0, .mass [2, 2] 0]) (f := smallFamily13)
        (L := Factor27.lay) (r := []) (κ := 0) (by constructor <;> decide +kernel)
        (ho _ List.mem_cons_self) (by decide +kernel) (value_small10 d) (value_factor27 d)
        (by decide +kernel)) .nil
  rw [List.sum_singleton, show ((1/8 : ℚ) / (2 : ℕ) : ℚ) = 1/16 by norm_num] at h
  exact h

/-! ### The families -/

/-- The value of the family 00, from the run of `ABACBDCDPart1`. -/
theorem value_family00 (ho : family00.Ok) (d : ℝ) : HasValue d family00.list 64
    (partLabels d ABACBDCDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACBDCDPart1.line (true, [0, 1, 2, 3])) := by
  have h := val_step (f := family00) (q := 1) (c := 2) (q' := 64) (Q := 1) (L := ABACBDCDPart1.lay)
      (r := []) (κ := 0) (by constructor <;> decide +kernel) ho (by decide +kernel)
      (TraceLabels.val_one d) (value_ABACBDCDPart1 d) (by decide +kernel)
  rwa [one_mul] at h

/-- The value of the family 01, from the run of `ABACBDCDPart2`. -/
theorem value_family01 (ho : family01.Ok) (d : ℝ) : HasValue d family01.list 64
    (partLabels d ABACBDCDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACBDCDPart1.line (false, [4, 5, 6, 7])) := by
  have h := val_step (f := family01) (q := 1) (c := 2) (q' := 64) (Q := 1) (L := ABACBDCDPart2.lay)
      (r := []) (κ := 0) (by constructor <;> decide +kernel) ho (by decide +kernel)
      (TraceLabels.val_one d) (value_ABACBDCDPart2 d) (by decide +kernel)
  rwa [one_mul] at h

/-- The value of the family 02, from the run of `ABACBDDC`. -/
theorem value_family02 (ho : family02.Ok) (d : ℝ) : HasValue d family02.list 64
    (([(2, [.vertex true [0, 1, 0, 2, 1, 3, 3, 2] 3 0 0]),
    (2, [.vertex true [0, 1, 0, 2, 1, 3, 3, 2] 5 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := val_step (f := family02) (q := 1) (c := 2) (q' := 64) (Q := 1) (L := ABACBDDC.lay)
      (r := []) (κ := 0) (by constructor <;> decide +kernel) ho (by decide +kernel)
      (TraceLabels.val_one d) (value_ABACBDDC d) (by decide +kernel)
  rwa [one_mul] at h

/-- The value of the family 03, from the run of `ABBCADDC`. -/
theorem value_family03 (ho : family03.Ok) (d : ℝ) : HasValue d family03.list 64
    (([(2, [.vertex true [1, 0, 0, 2, 1, 3, 3, 2] 3 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := val_step (f := family03) (q := 1) (c := 2) (q' := 64) (Q := 1) (L := ABBCADDC.lay)
      (r := []) (κ := 0) (by constructor <;> decide +kernel) ho (by decide +kernel)
      (TraceLabels.val_one d) (value_ABBCADDC d) (by decide +kernel)
  rwa [one_mul] at h

/-- The value of the family 04, a product whose last factor is from the run of
`Factor00`. -/
theorem value_family04 (ho : family04.Ok) (d : ℝ) : HasValue d family04.list 64
    (([(-1, [.vertex true [1, 0, 0, 2, 2, 1] 5 0 1, .mass [3, 3] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family04) (c := 2) (q' := -16) (L := Factor00.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small00 d).scale (-1))
      (value_factor00 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [1, 0, 0, 2, 2, 1] 5 0 1, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 05, a product whose last factor is from the run of
`Factor06`. -/
theorem value_family05 (ho : family05.Ok) (d : ℝ) : HasValue d family05.list 64
    (([(-1, [.vertex true [0, 1, 0, 2, 2, 1] 5 0 1, .mass [3, 3] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family05) (c := 2) (q' := -16) (L := Factor06.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small00 d).scale (-1))
      (value_factor06 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [0, 1, 0, 2, 2, 1] 5 0 1, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 06, a product whose last factor is from the run of
`Factor11`. -/
theorem value_family06 (ho : family06.Ok) (d : ℝ) : HasValue d family06.list 64
    (([(-1, [.vertex true [0, 1, 0, 2, 1, 2] 5 0 1, .mass [3, 3] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family06) (c := 2) (q' := -16) (L := Factor11.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small00 d).scale (-1))
      (value_factor11 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [0, 1, 0, 2, 1, 2] 5 0 1, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 07, a product whose last factor is from the run of
`Factor12`. -/
theorem value_family07 (ho : family07.Ok) (d : ℝ) : HasValue d family07.list 64
    (([(-1, [.vertex true [1, 0, 0, 2, 1, 2] 5 0 1, .mass [3, 3] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family07) (c := 2) (q' := -16) (L := Factor12.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small00 d).scale (-1))
      (value_factor12 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [1, 0, 0, 2, 1, 2] 5 0 1, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 08, a product whose last factor is from the run of
`Factor13`. -/
theorem value_family08 (ho : family08.Ok) (d : ℝ) : HasValue d family08.list 64
    (([(-1, [.vertex true [1, 0, 0, 2, 2, 1] 3 1 0, .mass [3, 3] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family08) (c := 2) (q' := -16) (L := Factor13.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small00 d).scale (-1))
      (value_factor13 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [1, 0, 0, 2, 2, 1] 3 1 0, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 09, a product whose last factor is from the run of
`Factor14`. -/
theorem value_family09 (ho : family09.Ok) (d : ℝ) : HasValue d family09.list 64
    (([(-1, [.vertex true [1, 0, 0, 2, 1, 2] 3 1 0, .mass [3, 3] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family09) (c := 2) (q' := -16) (L := Factor14.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small00 d).scale (-1))
      (value_factor14 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [1, 0, 0, 2, 1, 2] 3 1 0, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 10, a product whose last factor is from the run of
`Factor15`. -/
theorem value_family10 (ho : family10.Ok) (d : ℝ) : HasValue d family10.list 64
    (([(1, [.vertex true [0, 1, 1, 0] 3 1 1, .mass [2, 2] 0, .mass [3, 3] 0])] : List
    ReadingTerm).map (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family10) (c := 4) (q' := 4) (L := Factor15.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) (value_small02 d)
      (value_factor15 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := 1) (ys :=
      [.vertex true [0, 1, 1, 0] 3 1 1, .mass [2, 2] 0, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 11, a product whose last factor is from the run of
`Factor17`. -/
theorem value_family11 (ho : family11.Ok) (d : ℝ) : HasValue d family11.list 64
    (([(-1, [.vertex true [0, 1, 0, 2, 2, 1] 3 1 0, .mass [3, 3] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family11) (c := 2) (q' := -16) (L := Factor17.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small00 d).scale (-1))
      (value_factor17 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [0, 1, 0, 2, 2, 1] 3 1 0, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 12, a product whose last factor is from the run of
`Factor18`. -/
theorem value_family12 (ho : family12.Ok) (d : ℝ) : HasValue d family12.list 64
    (([(-1, [.vertex true [0, 1, 0, 2, 1, 2] 3 1 0, .mass [3, 3] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family12) (c := 2) (q' := -16) (L := Factor18.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small00 d).scale (-1))
      (value_factor18 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [0, 1, 0, 2, 1, 2] 3 1 0, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 13, a product whose last factor is from the run of
`Factor19`. -/
theorem value_family13 (ho : family13.Ok) (d : ℝ) : HasValue d family13.list 64
    (([(1, [.vertex true [0, 1, 0, 1] 3 1 1, .mass [2, 2] 0, .mass [3, 3] 0])] : List
    ReadingTerm).map (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family13) (c := 4) (q' := 4) (L := Factor19.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) (value_small02 d)
      (value_factor19 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := 1) (ys :=
      [.vertex true [0, 1, 0, 1] 3 1 1, .mass [2, 2] 0, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 14, a product whose last factor is from the run of
`Factor20`. -/
theorem value_family14 (ho : family14.Ok) (d : ℝ) : HasValue d family14.list 64
    (([(-1, [.vertex true [0, 1, 1, 0] 1 1 0, .mass [2, 3, 2, 3] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family14) (c := 2) (q' := -16) (L := Factor20.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small03 d).scale (-1))
      (value_factor20 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [0, 1, 1, 0] 1 1 0, .mass [2, 3, 2, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 15, a product whose last factor is from the run of
`Factor22`. -/
theorem value_family15 (ho : family15.Ok) (d : ℝ) : HasValue d family15.list 64
    (([(-1, [.vertex true [0, 1, 0, 1] 1 1 0, .mass [2, 3, 2, 3] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family15) (c := 2) (q' := -16) (L := Factor22.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small03 d).scale (-1))
      (value_factor22 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [0, 1, 0, 1] 1 1 0, .mass [2, 3, 2, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 16, a product whose last factor is from the run of
`Factor24`. -/
theorem value_family16 (ho : family16.Ok) (d : ℝ) : HasValue d family16.list 64
    (([(1, [.vertex true [0, 0] 1 1 1, .mass [1, 2, 1, 2] 0, .mass [3, 3] 0])] : List
    ReadingTerm).map (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family16) (c := 1/4) (q' := 4) (L := Factor24.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) (value_small04 d)
      (value_factor24 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := 1) (ys :=
      [.vertex true [0, 0] 1 1 1, .mass [1, 2, 1, 2] 0, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 17, a product whose last factor is from the run of
`Factor20`. -/
theorem value_family17 (ho : family17.Ok) (d : ℝ) : HasValue d family17.list 64
    (([(-1, [.vertex true [0, 1, 1, 0] 1 1 0, .mass [2, 3, 3, 2] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family17) (c := 2) (q' := -16) (L := Factor20.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small05 d).scale (-1))
      (value_factor20 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [0, 1, 1, 0] 1 1 0, .mass [2, 3, 3, 2] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 18, a product whose last factor is from the run of
`Factor22`. -/
theorem value_family18 (ho : family18.Ok) (d : ℝ) : HasValue d family18.list 64
    (([(-1, [.vertex true [0, 1, 0, 1] 1 1 0, .mass [2, 3, 3, 2] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family18) (c := 2) (q' := -16) (L := Factor22.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small05 d).scale (-1))
      (value_factor22 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [0, 1, 0, 1] 1 1 0, .mass [2, 3, 3, 2] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 19, a product whose last factor is from the run of
`Factor26`. -/
theorem value_family19 (ho : family19.Ok) (d : ℝ) : HasValue d family19.list 64
    (([(1, [.vertex true [0, 0] 1 1 1, .mass [1, 2, 2, 1] 0, .mass [3, 3] 0])] : List
    ReadingTerm).map (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family19) (c := 1/4) (q' := 4) (L := Factor26.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) (value_small04 d)
      (value_factor26 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := 1) (ys :=
      [.vertex true [0, 0] 1 1 1, .mass [1, 2, 2, 1] 0, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 20, a product whose last factor is from the run of
`Factor20`. -/
theorem value_family20 (ho : family20.Ok) (d : ℝ) : HasValue d family20.list 64
    (([(1, [.vertex true [0, 1, 1, 0] 1 1 0, .mass [2, 2] 0, .mass [3, 3] 1])] : List
    ReadingTerm).map (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family20) (c := 2) (q' := 4) (L := Factor20.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) (value_small06 d)
      (value_factor20 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := 1) (ys :=
      [.vertex true [0, 1, 1, 0] 1 1 0, .mass [2, 2] 0, .mass [3, 3] 1]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 21, a product whose last factor is from the run of
`Factor22`. -/
theorem value_family21 (ho : family21.Ok) (d : ℝ) : HasValue d family21.list 64
    (([(1, [.vertex true [0, 1, 0, 1] 1 1 0, .mass [2, 2] 0, .mass [3, 3] 1])] : List
    ReadingTerm).map (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family21) (c := 2) (q' := 4) (L := Factor22.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) (value_small06 d)
      (value_factor22 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := 1) (ys :=
      [.vertex true [0, 1, 0, 1] 1 1 0, .mass [2, 2] 0, .mass [3, 3] 1]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 22, a product whose last factor is from the run of
`Factor23`. -/
theorem value_family22 (ho : family22.Ok) (d : ℝ) : HasValue d family22.list 64
    (([(-1, [.vertex true [0, 0] 1 1 1, .mass [1, 1] 0, .mass [2, 2] 1, .mass [3, 3] 0])] : List
    ReadingTerm).map (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family22) (c := 4) (q' := -1) (L := Factor23.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small09 d).scale (-1))
      (value_factor23 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [0, 0] 1 1 1, .mass [1, 1] 0, .mass [2, 2] 1, .mass [3, 3] 0])
      (by decide +kernel) (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 23, a product whose last factor is from the run of
`Factor30`. -/
theorem value_family23 (ho : family23.Ok) (d : ℝ) : HasValue d family23.list 64
    (([(1, [.vertex true [0, 1, 1, 0] 1 2 0, .mass [2, 2] 0, .mass [3, 3] 0])] : List
    ReadingTerm).map (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family23) (c := 4) (q' := 4) (L := Factor30.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) (value_small02 d)
      (value_factor30 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := 1) (ys :=
      [.vertex true [0, 1, 1, 0] 1 2 0, .mass [2, 2] 0, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 24, a product whose last factor is from the run of
`Factor31`. -/
theorem value_family24 (ho : family24.Ok) (d : ℝ) : HasValue d family24.list 64
    (([(1, [.vertex true [0, 1, 0, 1] 1 2 0, .mass [2, 2] 0, .mass [3, 3] 0])] : List
    ReadingTerm).map (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family24) (c := 4) (q' := 4) (L := Factor31.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) (value_small02 d)
      (value_factor31 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := 1) (ys :=
      [.vertex true [0, 1, 0, 1] 1 2 0, .mass [2, 2] 0, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 25, a product whose last factor is from the run of
`Factor32`. -/
theorem value_family25 (ho : family25.Ok) (d : ℝ) : HasValue d family25.list 64
    (([(-1, [.vertex true [0, 0] 1 2 1, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 0])] : List
    ReadingTerm).map (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family25) (c := 8) (q' := -1) (L := Factor32.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small11 d).scale (-1))
      (value_factor32 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [0, 0] 1 2 1, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 0])
      (by decide +kernel) (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 26, a product whose last factor is from the run of
`Factor33`. -/
theorem value_family26 (ho : family26.Ok) (d : ℝ) : HasValue d family26.list 64
    (([(-1, [.vertex true [1, 0, 0, 2, 2, 1] 1 1 0, .mass [3, 3] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family26) (c := 2) (q' := -16) (L := Factor33.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small00 d).scale (-1))
      (value_factor33 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [1, 0, 0, 2, 2, 1] 1 1 0, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 27, a product whose last factor is from the run of
`Factor36`. -/
theorem value_family27 (ho : family27.Ok) (d : ℝ) : HasValue d family27.list 64
    (([(-1, [.vertex true [1, 0, 0, 2, 1, 2] 1 1 0, .mass [3, 3] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family27) (c := 2) (q' := -16) (L := Factor36.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small00 d).scale (-1))
      (value_factor36 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [1, 0, 0, 2, 1, 2] 1 1 0, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 28, a product whose last factor is from the run of
`Factor41`. -/
theorem value_family28 (ho : family28.Ok) (d : ℝ) : HasValue d family28.list 64
    (([(-1, [.vertex true [0, 1, 0, 2, 1, 2] 1 1 0, .mass [3, 3] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family28) (c := 2) (q' := -16) (L := Factor41.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small00 d).scale (-1))
      (value_factor41 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [0, 1, 0, 2, 1, 2] 1 1 0, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 29, a product whose last factor is from the run of
`Factor42`. -/
theorem value_family29 (ho : family29.Ok) (d : ℝ) : HasValue d family29.list 64
    (([(-1, [.vertex true [0, 1, 0, 2, 2, 1] 1 1 0, .mass [3, 3] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family29) (c := 2) (q' := -16) (L := Factor42.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small00 d).scale (-1))
      (value_factor42 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [0, 1, 0, 2, 2, 1] 1 1 0, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 30, a product whose last factor is from the run of
`Factor43`. -/
theorem value_family30 (ho : family30.Ok) (d : ℝ) : HasValue d family30.list 64
    (([(-1, [.vertex true [1, 0, 0, 2, 2, 1] 3 0 1, .mass [3, 3] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family30) (c := 2) (q' := -16) (L := Factor43.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small00 d).scale (-1))
      (value_factor43 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [1, 0, 0, 2, 2, 1] 3 0 1, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 31, a product whose last factor is from the run of
`Factor44`. -/
theorem value_family31 (ho : family31.Ok) (d : ℝ) : HasValue d family31.list 64
    (([(-1, [.vertex true [0, 1, 0, 2, 2, 1] 3 0 1, .mass [3, 3] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family31) (c := 2) (q' := -16) (L := Factor44.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small00 d).scale (-1))
      (value_factor44 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [0, 1, 0, 2, 2, 1] 3 0 1, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 32, a product whose last factor is from the run of
`Factor45`. -/
theorem value_family32 (ho : family32.Ok) (d : ℝ) : HasValue d family32.list 64
    (([(1, [.vertex true [0, 1, 1, 0] 1 1 1, .mass [2, 2] 0, .mass [3, 3] 0])] : List
    ReadingTerm).map (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family32) (c := 4) (q' := 4) (L := Factor45.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) (value_small02 d)
      (value_factor45 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := 1) (ys :=
      [.vertex true [0, 1, 1, 0] 1 1 1, .mass [2, 2] 0, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 33, a product whose last factor is from the run of
`Factor46`. -/
theorem value_family33 (ho : family33.Ok) (d : ℝ) : HasValue d family33.list 64
    (([(-1, [.vertex true [1, 0, 0, 2, 1, 2] 3 0 1, .mass [3, 3] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family33) (c := 2) (q' := -16) (L := Factor46.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small00 d).scale (-1))
      (value_factor46 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [1, 0, 0, 2, 1, 2] 3 0 1, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 34, a product whose last factor is from the run of
`Factor47`. -/
theorem value_family34 (ho : family34.Ok) (d : ℝ) : HasValue d family34.list 64
    (([(-1, [.vertex true [0, 1, 0, 2, 1, 2] 3 0 1, .mass [3, 3] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family34) (c := 2) (q' := -16) (L := Factor47.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small00 d).scale (-1))
      (value_factor47 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [0, 1, 0, 2, 1, 2] 3 0 1, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 35, a product whose last factor is from the run of
`Factor48`. -/
theorem value_family35 (ho : family35.Ok) (d : ℝ) : HasValue d family35.list 64
    (([(1, [.vertex true [0, 1, 0, 1] 1 1 1, .mass [2, 2] 0, .mass [3, 3] 0])] : List
    ReadingTerm).map (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family35) (c := 4) (q' := 4) (L := Factor48.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) (value_small02 d)
      (value_factor48 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := 1) (ys :=
      [.vertex true [0, 1, 0, 1] 1 1 1, .mass [2, 2] 0, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 36, a product whose last factor is from the run of
`Factor49`. -/
theorem value_family36 (ho : family36.Ok) (d : ℝ) : HasValue d family36.list 64
    (([(-1, [.vertex true [0, 1, 1, 0] 3 0 1, .mass [2, 3, 2, 3] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family36) (c := 2) (q' := -16) (L := Factor49.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small03 d).scale (-1))
      (value_factor49 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [0, 1, 1, 0] 3 0 1, .mass [2, 3, 2, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 37, a product whose last factor is from the run of
`Factor50`. -/
theorem value_family37 (ho : family37.Ok) (d : ℝ) : HasValue d family37.list 64
    (([(-1, [.vertex true [0, 1, 0, 1] 3 0 1, .mass [2, 3, 2, 3] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family37) (c := 2) (q' := -16) (L := Factor50.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small03 d).scale (-1))
      (value_factor50 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [0, 1, 0, 1] 3 0 1, .mass [2, 3, 2, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 38, a product whose last factor is from the run of
`Factor21`. -/
theorem value_family38 (ho : family38.Ok) (d : ℝ) : HasValue d family38.list 64
    (([(1, [.vertex true [0, 0] 1 1 1, .mass [1, 1] 0, .mass [2, 3, 2, 3] 0])] : List
    ReadingTerm).map (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family38) (c := 1/4) (q' := 4) (L := Factor21.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) (value_small12 d)
      (value_factor21 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := 1) (ys :=
      [.vertex true [0, 0] 1 1 1, .mass [1, 1] 0, .mass [2, 3, 2, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 39, a product whose last factor is from the run of
`Factor49`. -/
theorem value_family39 (ho : family39.Ok) (d : ℝ) : HasValue d family39.list 64
    (([(-1, [.vertex true [0, 1, 1, 0] 3 0 1, .mass [2, 3, 3, 2] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family39) (c := 2) (q' := -16) (L := Factor49.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small05 d).scale (-1))
      (value_factor49 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [0, 1, 1, 0] 3 0 1, .mass [2, 3, 3, 2] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 40, a product whose last factor is from the run of
`Factor50`. -/
theorem value_family40 (ho : family40.Ok) (d : ℝ) : HasValue d family40.list 64
    (([(-1, [.vertex true [0, 1, 0, 1] 3 0 1, .mass [2, 3, 3, 2] 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family40) (c := 2) (q' := -16) (L := Factor50.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small05 d).scale (-1))
      (value_factor50 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [0, 1, 0, 1] 3 0 1, .mass [2, 3, 3, 2] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 41, a product whose last factor is from the run of
`Factor25`. -/
theorem value_family41 (ho : family41.Ok) (d : ℝ) : HasValue d family41.list 64
    (([(1, [.vertex true [0, 0] 1 1 1, .mass [1, 1] 0, .mass [2, 3, 3, 2] 0])] : List
    ReadingTerm).map (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family41) (c := 1/4) (q' := 4) (L := Factor25.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) (value_small12 d)
      (value_factor25 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := 1) (ys :=
      [.vertex true [0, 0] 1 1 1, .mass [1, 1] 0, .mass [2, 3, 3, 2] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 42, a product whose last factor is from the run of
`Factor49`. -/
theorem value_family42 (ho : family42.Ok) (d : ℝ) : HasValue d family42.list 64
    (([(1, [.vertex true [0, 1, 1, 0] 3 0 1, .mass [2, 2] 0, .mass [3, 3] 1])] : List
    ReadingTerm).map (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family42) (c := 2) (q' := 4) (L := Factor49.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) (value_small06 d)
      (value_factor49 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := 1) (ys :=
      [.vertex true [0, 1, 1, 0] 3 0 1, .mass [2, 2] 0, .mass [3, 3] 1]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 43, a product whose last factor is from the run of
`Factor50`. -/
theorem value_family43 (ho : family43.Ok) (d : ℝ) : HasValue d family43.list 64
    (([(1, [.vertex true [0, 1, 0, 1] 3 0 1, .mass [2, 2] 0, .mass [3, 3] 1])] : List
    ReadingTerm).map (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family43) (c := 2) (q' := 4) (L := Factor50.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) (value_small06 d)
      (value_factor50 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := 1) (ys :=
      [.vertex true [0, 1, 0, 1] 3 0 1, .mass [2, 2] 0, .mass [3, 3] 1]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 44, a product whose last factor is from the run of
`Factor23`. -/
theorem value_family44 (ho : family44.Ok) (d : ℝ) : HasValue d family44.list 64
    (([(-1, [.vertex true [0, 0] 1 1 1, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 1])] : List
    ReadingTerm).map (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family44) (c := 4) (q' := -1) (L := Factor23.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small13 d).scale (-1))
      (value_factor23 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [0, 0] 1 1 1, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 1])
      (by decide +kernel) (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 45, a product whose last factor is from the run of
`Factor51`. -/
theorem value_family45 (ho : family45.Ok) (d : ℝ) : HasValue d family45.list 64
    (([(1, [.vertex true [0, 1, 1, 0] 3 0 2, .mass [2, 2] 0, .mass [3, 3] 0])] : List
    ReadingTerm).map (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family45) (c := 4) (q' := 4) (L := Factor51.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) (value_small02 d)
      (value_factor51 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := 1) (ys :=
      [.vertex true [0, 1, 1, 0] 3 0 2, .mass [2, 2] 0, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 46, a product whose last factor is from the run of
`Factor52`. -/
theorem value_family46 (ho : family46.Ok) (d : ℝ) : HasValue d family46.list 64
    (([(1, [.vertex true [0, 1, 0, 1] 3 0 2, .mass [2, 2] 0, .mass [3, 3] 0])] : List
    ReadingTerm).map (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family46) (c := 4) (q' := 4) (L := Factor52.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) (value_small02 d)
      (value_factor52 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := 1) (ys :=
      [.vertex true [0, 1, 0, 1] 3 0 2, .mass [2, 2] 0, .mass [3, 3] 0]) (by decide +kernel)
      (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-- The value of the family 47, a product whose last factor is from the run of
`Factor53`. -/
theorem value_family47 (ho : family47.Ok) (d : ℝ) : HasValue d family47.list 64
    (([(-1, [.vertex true [0, 0] 1 1 2, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 0])] : List
    ReadingTerm).map (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := pval_step (f := family47) (c := 8) (q' := -1) (L := Factor53.lay) (r := []) (κ := 0)
      (by constructor <;> decide +kernel) ho (by decide +kernel) ((value_small11 d).scale (-1))
      (value_factor53 d) (by decide +kernel)
  have h1 := h.term (q' := 64) (c := -1) (ys :=
      [.vertex true [0, 0] 1 1 2, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 0])
      (by decide +kernel) (by decide +kernel)
  rwa [List.map_singleton, List.sum_singleton]

/-! ### The sum of the host -/

/-- The terms of each family; the words in parts are not in this list. -/
def groups : List (List ReadingTerm) :=
  [[(2, [.vertex true [0, 1, 0, 2, 1, 3, 3, 2] 3 0 0]),
      (2, [.vertex true [0, 1, 0, 2, 1, 3, 3, 2] 5 0 0])],
   [(2, [.vertex true [1, 0, 0, 2, 1, 3, 3, 2] 3 0 0])],
   [(-1, [.vertex true [1, 0, 0, 2, 2, 1] 5 0 1, .mass [3, 3] 0])],
   [(-1, [.vertex true [0, 1, 0, 2, 2, 1] 5 0 1, .mass [3, 3] 0])],
   [(-1, [.vertex true [0, 1, 0, 2, 1, 2] 5 0 1, .mass [3, 3] 0])],
   [(-1, [.vertex true [1, 0, 0, 2, 1, 2] 5 0 1, .mass [3, 3] 0])],
   [(-1, [.vertex true [1, 0, 0, 2, 2, 1] 3 1 0, .mass [3, 3] 0])],
   [(-1, [.vertex true [1, 0, 0, 2, 1, 2] 3 1 0, .mass [3, 3] 0])],
   [(1, [.vertex true [0, 1, 1, 0] 3 1 1, .mass [2, 2] 0, .mass [3, 3] 0])],
   [(-1, [.vertex true [0, 1, 0, 2, 2, 1] 3 1 0, .mass [3, 3] 0])],
   [(-1, [.vertex true [0, 1, 0, 2, 1, 2] 3 1 0, .mass [3, 3] 0])],
   [(1, [.vertex true [0, 1, 0, 1] 3 1 1, .mass [2, 2] 0, .mass [3, 3] 0])],
   [(-1, [.vertex true [0, 1, 1, 0] 1 1 0, .mass [2, 3, 2, 3] 0])],
   [(-1, [.vertex true [0, 1, 0, 1] 1 1 0, .mass [2, 3, 2, 3] 0])],
   [(1, [.vertex true [0, 0] 1 1 1, .mass [1, 2, 1, 2] 0, .mass [3, 3] 0])],
   [(-1, [.vertex true [0, 1, 1, 0] 1 1 0, .mass [2, 3, 3, 2] 0])],
   [(-1, [.vertex true [0, 1, 0, 1] 1 1 0, .mass [2, 3, 3, 2] 0])],
   [(1, [.vertex true [0, 0] 1 1 1, .mass [1, 2, 2, 1] 0, .mass [3, 3] 0])],
   [(1, [.vertex true [0, 1, 1, 0] 1 1 0, .mass [2, 2] 0, .mass [3, 3] 1])],
   [(1, [.vertex true [0, 1, 0, 1] 1 1 0, .mass [2, 2] 0, .mass [3, 3] 1])],
   [(-1, [.vertex true [0, 0] 1 1 1, .mass [1, 1] 0, .mass [2, 2] 1, .mass [3, 3] 0])],
   [(1, [.vertex true [0, 1, 1, 0] 1 2 0, .mass [2, 2] 0, .mass [3, 3] 0])],
   [(1, [.vertex true [0, 1, 0, 1] 1 2 0, .mass [2, 2] 0, .mass [3, 3] 0])],
   [(-1, [.vertex true [0, 0] 1 2 1, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 0])],
   [(-1, [.vertex true [1, 0, 0, 2, 2, 1] 1 1 0, .mass [3, 3] 0])],
   [(-1, [.vertex true [1, 0, 0, 2, 1, 2] 1 1 0, .mass [3, 3] 0])],
   [(-1, [.vertex true [0, 1, 0, 2, 1, 2] 1 1 0, .mass [3, 3] 0])],
   [(-1, [.vertex true [0, 1, 0, 2, 2, 1] 1 1 0, .mass [3, 3] 0])],
   [(-1, [.vertex true [1, 0, 0, 2, 2, 1] 3 0 1, .mass [3, 3] 0])],
   [(-1, [.vertex true [0, 1, 0, 2, 2, 1] 3 0 1, .mass [3, 3] 0])],
   [(1, [.vertex true [0, 1, 1, 0] 1 1 1, .mass [2, 2] 0, .mass [3, 3] 0])],
   [(-1, [.vertex true [1, 0, 0, 2, 1, 2] 3 0 1, .mass [3, 3] 0])],
   [(-1, [.vertex true [0, 1, 0, 2, 1, 2] 3 0 1, .mass [3, 3] 0])],
   [(1, [.vertex true [0, 1, 0, 1] 1 1 1, .mass [2, 2] 0, .mass [3, 3] 0])],
   [(-1, [.vertex true [0, 1, 1, 0] 3 0 1, .mass [2, 3, 2, 3] 0])],
   [(-1, [.vertex true [0, 1, 0, 1] 3 0 1, .mass [2, 3, 2, 3] 0])],
   [(1, [.vertex true [0, 0] 1 1 1, .mass [1, 1] 0, .mass [2, 3, 2, 3] 0])],
   [(-1, [.vertex true [0, 1, 1, 0] 3 0 1, .mass [2, 3, 3, 2] 0])],
   [(-1, [.vertex true [0, 1, 0, 1] 3 0 1, .mass [2, 3, 3, 2] 0])],
   [(1, [.vertex true [0, 0] 1 1 1, .mass [1, 1] 0, .mass [2, 3, 3, 2] 0])],
   [(1, [.vertex true [0, 1, 1, 0] 3 0 1, .mass [2, 2] 0, .mass [3, 3] 1])],
   [(1, [.vertex true [0, 1, 0, 1] 3 0 1, .mass [2, 2] 0, .mass [3, 3] 1])],
   [(-1, [.vertex true [0, 0] 1 1 1, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 1])],
   [(1, [.vertex true [0, 1, 1, 0] 3 0 2, .mass [2, 2] 0, .mass [3, 3] 0])],
   [(1, [.vertex true [0, 1, 0, 1] 3 0 2, .mass [2, 2] 0, .mass [3, 3] 0])],
   [(-1, [.vertex true [0, 0] 1 1 2, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 0])]]

/-- The terms of the families are the terms of the set on the host. -/
theorem terms_perm : ((setThreeTerms.filter fun κ => κ.1 = 0).map Prod.snd).Perm
    ((2, [.vertex true [0, 1, 0, 2, 1, 3, 2, 3] 3 0 0]) :: groups.flatten) := by
  decide +kernel

/-- **The terms on the host 0 add up to the stored target.** -/
theorem sum_termLabels (d : ℝ) :
    ((setThreeTerms.filter fun κ => κ.1 = 0).map fun κ => termLabels (hostPhotons κ.1)
        (hostDots κ.1) d κ.2).sum =
      targetOnHost hostLabels setThreeTarget.coefficientsOf (fun _ => [1]) 0 d := by
  have h := val_of_rows (W := 93) (N := 839) (D' := 8) (m := 4) (n := 1542) (fs := fams)
      (l := targetChunks0) (d := d) (q := 64) (Ps :=
      (([(true, [0, 1, 2, 3]), (false, [4, 5, 6, 7])] : List (Bool × List ℕ)).map
      (partLabels d ABACBDCDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
      ABACBDCDPart1.line)) ++ (groups.map fun g => (g.map
      (termLabels (hostPhotons 0) (hostDots 0) d)).sum))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel)
        (by decide +kernel) (by decide +kernel) test_eq (by norm_num) ?_
  · rw [show ((64 : ℚ) / (4 : ℕ) : ℚ) = 16 by decide +kernel] at h
    rw [← host_value setThreeTarget 0 h, host_terms terms_perm]
    simp only [List.sum_append, groups_sum, List.map_cons, List.sum_cons, ← sum_parts_ABACBDCD d]
  · simp only [fams, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fam_fits run_ABACBDCDPart1.fits run_ABACBDCDPart1.size rfl rfl,
      fam_fits run_ABACBDCDPart2.fits run_ABACBDCDPart2.size rfl rfl,
      fam_fits run_ABACBDDC.fits run_ABACBDDC.size rfl rfl,
      fam_fits run_ABBCADDC.fits run_ABBCADDC.size rfl rfl,
      fam_fits run_factor00.fits run_factor00.size rfl rfl,
      fam_fits run_factor06.fits run_factor06.size rfl rfl,
      fam_fits run_factor11.fits run_factor11.size rfl rfl,
      fam_fits run_factor12.fits run_factor12.size rfl rfl,
      fam_fits run_factor13.fits run_factor13.size rfl rfl,
      fam_fits run_factor14.fits run_factor14.size rfl rfl,
      fam_fits run_factor15.fits run_factor15.size rfl rfl,
      fam_fits run_factor17.fits run_factor17.size rfl rfl,
      fam_fits run_factor18.fits run_factor18.size rfl rfl,
      fam_fits run_factor19.fits run_factor19.size rfl rfl,
      fam_fits run_factor20.fits run_factor20.size rfl rfl,
      fam_fits run_factor22.fits run_factor22.size rfl rfl,
      fam_fits run_factor24.fits run_factor24.size rfl rfl,
      fam_fits run_factor20.fits run_factor20.size rfl rfl,
      fam_fits run_factor22.fits run_factor22.size rfl rfl,
      fam_fits run_factor26.fits run_factor26.size rfl rfl,
      fam_fits run_factor20.fits run_factor20.size rfl rfl,
      fam_fits run_factor22.fits run_factor22.size rfl rfl,
      fam_fits run_factor23.fits run_factor23.size rfl rfl,
      fam_fits run_factor30.fits run_factor30.size rfl rfl,
      fam_fits run_factor31.fits run_factor31.size rfl rfl,
      fam_fits run_factor32.fits run_factor32.size rfl rfl,
      fam_fits run_factor33.fits run_factor33.size rfl rfl,
      fam_fits run_factor36.fits run_factor36.size rfl rfl,
      fam_fits run_factor41.fits run_factor41.size rfl rfl,
      fam_fits run_factor42.fits run_factor42.size rfl rfl,
      fam_fits run_factor43.fits run_factor43.size rfl rfl,
      fam_fits run_factor44.fits run_factor44.size rfl rfl,
      fam_fits run_factor45.fits run_factor45.size rfl rfl,
      fam_fits run_factor46.fits run_factor46.size rfl rfl,
      fam_fits run_factor47.fits run_factor47.size rfl rfl,
      fam_fits run_factor48.fits run_factor48.size rfl rfl,
      fam_fits run_factor49.fits run_factor49.size rfl rfl,
      fam_fits run_factor50.fits run_factor50.size rfl rfl,
      fam_fits run_factor21.fits run_factor21.size rfl rfl,
      fam_fits run_factor49.fits run_factor49.size rfl rfl,
      fam_fits run_factor50.fits run_factor50.size rfl rfl,
      fam_fits run_factor25.fits run_factor25.size rfl rfl,
      fam_fits run_factor49.fits run_factor49.size rfl rfl,
      fam_fits run_factor50.fits run_factor50.size rfl rfl,
      fam_fits run_factor23.fits run_factor23.size rfl rfl,
      fam_fits run_factor51.fits run_factor51.size rfl rfl,
      fam_fits run_factor52.fits run_factor52.size rfl rfl,
      fam_fits run_factor53.fits run_factor53.size rfl rfl⟩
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
    refine .cons (value_family13 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family14 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family15 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family16 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family17 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family18 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family19 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family20 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family21 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family22 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family23 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family24 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family25 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family26 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family27 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family28 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family29 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family30 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family31 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family32 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family33 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family34 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family35 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family36 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family37 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family38 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family39 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family40 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family41 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family42 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family43 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family44 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family45 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family46 (ho _ (by simp [fams])) d) ?_
    refine .cons (value_family47 (ho _ (by simp [fams])) d) ?_
    exact .nil

end QED.FourLoop.GroupV.SetThree.Traces.Host0

end
