/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.Join
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACCDBD
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACCDDB
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDCBDPart1
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDCBDPart2
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDCBDPart3
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDCDB
public import QED.FourLoop.GroupV.SetThree.Traces.WordABBCCDDA
public import QED.FourLoop.GroupV.SetThree.Traces.WordABBCDCDA
public import QED.FourLoop.GroupV.SetThree.Traces.WordABCACDDB

/-!
# The runs for the host 3 of set 3

The terms of set 3 on the host 3 come from 9 runs of the kernel: 6 whole words and 3 parts of words.
Here each run gives the value of a factor or of a sum of terms on the host.

* `run_...`: the result of a run in the form `FactorRun`, `WordRun` or `PartRun`;
* `fits_...`, `lines_...`, `agree_...`: finite tests: the lines of the run are the words of the
  factor or of the terms, and its numbers of the lines are those of the host;
* `value_...`: **the value of a run**, as a factor, as a sum of terms, or as a part of a term;
* `sum_parts_...`: the parts of a word add up to its term.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.FourLoop.LineTrace hiding Point
open QED.FourLoop.LineTrace (Point)
open QED.FourLoop.GroupV.Word hiding Point
open QED.FourLoop.GroupV.TraceLabels

namespace QED.FourLoop.GroupV.SetThree.Traces.Host3

/-! ### The host -/

/-- The scalar products of the momenta on the host 3, as linear forms in half the labels. -/
def gram : Gram := gramOf [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (7, -1)],
   [(3, 1), (7, 1), (8, -1), (14, 1)],
   [(4, 1), (11, -1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (7, 1)],
   [(12, -1)],
   [(13, -1)]],
  [[(2, 1), (7, -1)],
   [(5, 1), (6, -1), (7, 1)],
   [(2, -2)],
   [(14, -1)],
   [(7, 1), (10, -1), (11, 1)]],
  [[(3, 1), (7, 1), (8, -1), (14, 1)],
   [(12, -1)],
   [(14, -1)],
   [(3, -2)],
   [(7, -1), (8, 1), (9, -1), (10, 1)]],
  [[(4, 1), (11, -1)],
   [(13, -1)],
   [(7, 1), (10, -1), (11, 1)],
   [(7, -1), (8, 1), (9, -1), (10, 1)],
   [(4, -2)]]]

/-- The scalar products are those of the stored host. -/
theorem rowOk_gram : rowOk gram (prob.sec 3) (scal 3) 14 = true := by decide +kernel

/-- The numbers of the lines. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([([(0, 1), (1, 1)], 4),
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (2, 1)], 6),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (2, 1), (3, 1), (4, 1)], 8),
  ([(0, 1), (2, 1), (4, 1)], 9),
  ([(0, 1), (4, 1)], 10)].lookup v).getD 0

/-- The conditions on the scalar products and on the numbers of the lines. -/
theorem matches_of {num : List (ℕ × ℤ) → ℕ}
    (h : ∀ j : Fin 7, num ((0, 1) :: ((List.range 4).filter fun i =>
      ∃ h : i < 4, (⟨i, h⟩ : Photon) ∈ hostPhotons 3 j).map fun i => (i + 1, 1)) = 4 + j.val)
    (d : ℝ) : Matches (hostPhotons 3) (hostDots 3) (dataAt (scalar d) runUnits gram) num d :=
  matches_of_test (by decide +kernel) rowOk_gram (gramOf_zero (by decide) (by decide)) h d

/-- The conditions `Matches` for the numbers `num`. -/
theorem matches_num (d : ℝ) :
    Matches (hostPhotons 3) (hostDots 3) (dataAt (scalar d) runUnits gram) num d :=
  matches_of (by decide +kernel) d

/-- Different lines of the host have different photons. -/
theorem injective : Function.Injective (hostPhotons 3) := (hostPhotons_spec 3).1

/-! ### The whole words -/

/-- The result of the run of `ABACCDBD`. -/
theorem run_ABACCDBD : WordRun ABACCDBD.gram ABACCDBD.num ABACCDBD.places [4, 5, 6, 7, 6, 9, 10]
    ABACCDBD.lay ABACCDBD.target :=
  ⟨ABACCDBD.side.fits, by have := ABACCDBD.side.size; omega, ABACCDBD.reading_places⟩

/-- All words of the terms have eight lines, and these are lines of the host. -/
theorem fits_ABACCDBD : ∀ k ∈ ([(2, [0, 1, 0, 2, 2, 3, 1, 3], 3)] : List (ℤ × List Photon × ℕ)),
    FactorFits (hostPhotons 3) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3] :=
    fun k hk => factorFits_of_test (List.all_eq_true.1
    (show ([(2, [0, 1, 0, 2, 2, 3, 1, 3], 3)] : List (ℤ × List Photon × ℕ)).all
    (fun k => factorTest (hostPhotons 3) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3]) = true by decide +kernel) k hk)

/-- The lines of the run are the words of the terms. -/
theorem lines_ABACCDBD : ABACCDBD.places.Perm
    (([(2, [0, 1, 0, 2, 2, 3, 1, 3], 3)] : List (ℤ × List Photon × ℕ)).flatMap fun k => linesOf k.1
    (.vertex true k.2.1 k.2.2 0 0)) := by
  decide +kernel

/-- The run and the host have the same numbers of the lines. -/
theorem agree_ABACCDBD : (ABACCDBD.places.all fun y => agree ABACCDBD.num num y.2) = true := by
  decide +kernel

/-- The value of the run of `ABACCDBD` as a sum of terms. -/
theorem value_ABACCDBD (d : ℝ) : RunHasValue d ABACCDBD.lay ABACCDBD.target
    (baseExponents [0, 1, 2, 3] [4, 5, 6, 7, 6, 9, 10]) 2
    (([(2, [.vertex true [0, 1, 0, 2, 2, 3, 1, 3] 3 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 3) (hostDots 3) d)).sum := by
  have h := words_run (matches_num d) injective fits_ABACCDBD lines_ABACCDBD agree_ABACCDBD
      (ph := [0, 1, 2, 3]) (bs := [4, 5, 6, 7, 6, 9, 10]) (by decide +kernel) run_ABACCDBD
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([4, 5, 6, 7, 6, 9, 10] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The result of the run of `ABACCDDB`. -/
theorem run_ABACCDDB : WordRun ABACCDDB.gram ABACCDDB.num ABACCDDB.places [4, 5, 6, 7, 6, 9, 6]
    ABACCDDB.lay ABACCDDB.target :=
  ⟨ABACCDDB.side.fits, by have := ABACCDDB.side.size; omega, ABACCDDB.reading_places⟩

/-- All words of the terms have eight lines, and these are lines of the host. -/
theorem fits_ABACCDDB : ∀ k ∈ ([(2, [0, 1, 0, 2, 2, 3, 3, 1], 3),
    (2, [0, 1, 0, 2, 2, 3, 3, 1], 5)] : List (ℤ × List Photon × ℕ)), FactorFits (hostPhotons 3)
    (.vertex true k.2.1 k.2.2 0 0) 8 [.photon 0, .photon 1, .photon 2, .photon 3] :=
    fun k hk => factorFits_of_test (List.all_eq_true.1
    (show ([(2, [0, 1, 0, 2, 2, 3, 3, 1], 3), (2, [0, 1, 0, 2, 2, 3, 3, 1], 5)] : List
    (ℤ × List Photon × ℕ)).all (fun k => factorTest (hostPhotons 3) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3]) = true by decide +kernel) k hk)

/-- The lines of the run are the words of the terms. -/
theorem lines_ABACCDDB : ABACCDDB.places.Perm
    (([(2, [0, 1, 0, 2, 2, 3, 3, 1], 3), (2, [0, 1, 0, 2, 2, 3, 3, 1], 5)] : List
    (ℤ × List Photon × ℕ)).flatMap fun k => linesOf k.1 (.vertex true k.2.1 k.2.2 0 0)) := by
  decide +kernel

/-- The run and the host have the same numbers of the lines. -/
theorem agree_ABACCDDB : (ABACCDDB.places.all fun y => agree ABACCDDB.num num y.2) = true := by
  decide +kernel

/-- The value of the run of `ABACCDDB` as a sum of terms. -/
theorem value_ABACCDDB (d : ℝ) : RunHasValue d ABACCDDB.lay ABACCDDB.target
    (baseExponents [0, 1, 2, 3] [4, 5, 6, 7, 6, 9, 6]) 2
    (([(2, [.vertex true [0, 1, 0, 2, 2, 3, 3, 1] 3 0 0]),
    (2, [.vertex true [0, 1, 0, 2, 2, 3, 3, 1] 5 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 3) (hostDots 3) d)).sum := by
  have h := words_run (matches_num d) injective fits_ABACCDDB lines_ABACCDDB agree_ABACCDDB
      (ph := [0, 1, 2, 3]) (bs := [4, 5, 6, 7, 6, 9, 6]) (by decide +kernel) run_ABACCDDB
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([4, 5, 6, 7, 6, 9, 6] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The result of the run of `ABACDCDB`. -/
theorem run_ABACDCDB : WordRun ABACDCDB.gram ABACDCDB.num ABACDCDB.places [4, 5, 6, 7, 8, 9, 6]
    ABACDCDB.lay ABACDCDB.target :=
  ⟨ABACDCDB.side.fits, by have := ABACDCDB.side.size; omega, ABACDCDB.reading_places⟩

/-- All words of the terms have eight lines, and these are lines of the host. -/
theorem fits_ABACDCDB : ∀ k ∈ ([(2, [0, 1, 0, 2, 3, 2, 3, 1], 3)] : List (ℤ × List Photon × ℕ)),
    FactorFits (hostPhotons 3) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3] :=
    fun k hk => factorFits_of_test (List.all_eq_true.1
    (show ([(2, [0, 1, 0, 2, 3, 2, 3, 1], 3)] : List (ℤ × List Photon × ℕ)).all
    (fun k => factorTest (hostPhotons 3) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3]) = true by decide +kernel) k hk)

/-- The lines of the run are the words of the terms. -/
theorem lines_ABACDCDB : ABACDCDB.places.Perm
    (([(2, [0, 1, 0, 2, 3, 2, 3, 1], 3)] : List (ℤ × List Photon × ℕ)).flatMap fun k => linesOf k.1
    (.vertex true k.2.1 k.2.2 0 0)) := by
  decide +kernel

/-- The run and the host have the same numbers of the lines. -/
theorem agree_ABACDCDB : (ABACDCDB.places.all fun y => agree ABACDCDB.num num y.2) = true := by
  decide +kernel

/-- The value of the run of `ABACDCDB` as a sum of terms. -/
theorem value_ABACDCDB (d : ℝ) : RunHasValue d ABACDCDB.lay ABACDCDB.target
    (baseExponents [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 6]) 2
    (([(2, [.vertex true [0, 1, 0, 2, 3, 2, 3, 1] 3 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 3) (hostDots 3) d)).sum := by
  have h := words_run (matches_num d) injective fits_ABACDCDB lines_ABACDCDB agree_ABACDCDB
      (ph := [0, 1, 2, 3]) (bs := [4, 5, 6, 7, 8, 9, 6]) (by decide +kernel) run_ABACDCDB
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([4, 5, 6, 7, 8, 9, 6] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The result of the run of `ABBCCDDA`. -/
theorem run_ABBCCDDA : WordRun ABBCCDDA.gram ABBCCDDA.num ABBCCDDA.places [6, 5, 6, 7, 6, 9, 6]
    ABBCCDDA.lay ABBCCDDA.target :=
  ⟨ABBCCDDA.side.fits, by have := ABBCCDDA.side.size; omega, ABBCCDDA.reading_places⟩

/-- All words of the terms have eight lines, and these are lines of the host. -/
theorem fits_ABBCCDDA : ∀ k ∈ ([(2, [1, 0, 0, 2, 2, 3, 3, 1], 3)] : List (ℤ × List Photon × ℕ)),
    FactorFits (hostPhotons 3) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3] :=
    fun k hk => factorFits_of_test (List.all_eq_true.1
    (show ([(2, [1, 0, 0, 2, 2, 3, 3, 1], 3)] : List (ℤ × List Photon × ℕ)).all
    (fun k => factorTest (hostPhotons 3) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3]) = true by decide +kernel) k hk)

/-- The lines of the run are the words of the terms. -/
theorem lines_ABBCCDDA : ABBCCDDA.places.Perm
    (([(2, [1, 0, 0, 2, 2, 3, 3, 1], 3)] : List (ℤ × List Photon × ℕ)).flatMap fun k => linesOf k.1
    (.vertex true k.2.1 k.2.2 0 0)) := by
  decide +kernel

/-- The run and the host have the same numbers of the lines. -/
theorem agree_ABBCCDDA : (ABBCCDDA.places.all fun y => agree ABBCCDDA.num num y.2) = true := by
  decide +kernel

/-- The value of the run of `ABBCCDDA` as a sum of terms. -/
theorem value_ABBCCDDA (d : ℝ) : RunHasValue d ABBCCDDA.lay ABBCCDDA.target
    (baseExponents [0, 1, 2, 3] [6, 5, 6, 7, 6, 9, 6]) 2
    (([(2, [.vertex true [1, 0, 0, 2, 2, 3, 3, 1] 3 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 3) (hostDots 3) d)).sum := by
  have h := words_run (matches_num d) injective fits_ABBCCDDA lines_ABBCCDDA agree_ABBCCDDA
      (ph := [0, 1, 2, 3]) (bs := [6, 5, 6, 7, 6, 9, 6]) (by decide +kernel) run_ABBCCDDA
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([6, 5, 6, 7, 6, 9, 6] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The result of the run of `ABBCDCDA`. -/
theorem run_ABBCDCDA : WordRun ABBCDCDA.gram ABBCDCDA.num ABBCDCDA.places [6, 5, 6, 7, 8, 9, 6]
    ABBCDCDA.lay ABBCDCDA.target :=
  ⟨ABBCDCDA.side.fits, by have := ABBCDCDA.side.size; omega, ABBCDCDA.reading_places⟩

/-- All words of the terms have eight lines, and these are lines of the host. -/
theorem fits_ABBCDCDA : ∀ k ∈ ([(2, [1, 0, 0, 2, 3, 2, 3, 1], 3)] : List (ℤ × List Photon × ℕ)),
    FactorFits (hostPhotons 3) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3] :=
    fun k hk => factorFits_of_test (List.all_eq_true.1
    (show ([(2, [1, 0, 0, 2, 3, 2, 3, 1], 3)] : List (ℤ × List Photon × ℕ)).all
    (fun k => factorTest (hostPhotons 3) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3]) = true by decide +kernel) k hk)

/-- The lines of the run are the words of the terms. -/
theorem lines_ABBCDCDA : ABBCDCDA.places.Perm
    (([(2, [1, 0, 0, 2, 3, 2, 3, 1], 3)] : List (ℤ × List Photon × ℕ)).flatMap fun k => linesOf k.1
    (.vertex true k.2.1 k.2.2 0 0)) := by
  decide +kernel

/-- The run and the host have the same numbers of the lines. -/
theorem agree_ABBCDCDA : (ABBCDCDA.places.all fun y => agree ABBCDCDA.num num y.2) = true := by
  decide +kernel

/-- The value of the run of `ABBCDCDA` as a sum of terms. -/
theorem value_ABBCDCDA (d : ℝ) : RunHasValue d ABBCDCDA.lay ABBCDCDA.target
    (baseExponents [0, 1, 2, 3] [6, 5, 6, 7, 8, 9, 6]) 2
    (([(2, [.vertex true [1, 0, 0, 2, 3, 2, 3, 1] 3 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 3) (hostDots 3) d)).sum := by
  have h := words_run (matches_num d) injective fits_ABBCDCDA lines_ABBCDCDA agree_ABBCDCDA
      (ph := [0, 1, 2, 3]) (bs := [6, 5, 6, 7, 8, 9, 6]) (by decide +kernel) run_ABBCDCDA
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([6, 5, 6, 7, 8, 9, 6] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The result of the run of `ABCACDDB`. -/
theorem run_ABCACDDB : WordRun ABCACDDB.gram ABCACDDB.num ABCACDDB.places [10, 9, 8, 7, 6, 5, 6]
    ABCACDDB.lay ABCACDDB.target :=
  ⟨ABCACDDB.side.fits, by have := ABCACDDB.side.size; omega, ABCACDDB.reading_places⟩

/-- All words of the terms have eight lines, and these are lines of the host. -/
theorem fits_ABCACDDB : ∀ k ∈ ([(2, [3, 1, 2, 3, 2, 0, 0, 1], 5)] : List (ℤ × List Photon × ℕ)),
    FactorFits (hostPhotons 3) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3] :=
    fun k hk => factorFits_of_test (List.all_eq_true.1
    (show ([(2, [3, 1, 2, 3, 2, 0, 0, 1], 5)] : List (ℤ × List Photon × ℕ)).all
    (fun k => factorTest (hostPhotons 3) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3]) = true by decide +kernel) k hk)

/-- The lines of the run are the words of the terms. -/
theorem lines_ABCACDDB : ABCACDDB.places.Perm
    (([(2, [3, 1, 2, 3, 2, 0, 0, 1], 5)] : List (ℤ × List Photon × ℕ)).flatMap fun k => linesOf k.1
    (.vertex true k.2.1 k.2.2 0 0)) := by
  decide +kernel

/-- The run and the host have the same numbers of the lines. -/
theorem agree_ABCACDDB : (ABCACDDB.places.all fun y => agree ABCACDDB.num num y.2) = true := by
  decide +kernel

/-- The value of the run of `ABCACDDB` as a sum of terms. -/
theorem value_ABCACDDB (d : ℝ) : RunHasValue d ABCACDDB.lay ABCACDDB.target
    (baseExponents [0, 1, 2, 3] [10, 9, 8, 7, 6, 5, 6]) 2
    (([(2, [.vertex true [3, 1, 2, 3, 2, 0, 0, 1] 5 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 3) (hostDots 3) d)).sum := by
  have h := words_run (matches_num d) injective fits_ABCACDDB lines_ABCACDDB agree_ABCACDDB
      (ph := [0, 1, 2, 3]) (bs := [10, 9, 8, 7, 6, 5, 6]) (by decide +kernel) run_ABCACDDB
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([10, 9, 8, 7, 6, 5, 6] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-! ### The words in parts -/

/-- The result of the run of `ABACDCBDPart1`. -/
theorem run_ABACDCBDPart1 : PartRun ABACDCBDPart1.gram ABACDCBDPart1.num 2 ABACDCBDPart1.line
    (true, [0, 1, 2, 3]) [4, 5, 6, 7, 8, 9, 10] ABACDCBDPart1.lay ABACDCBDPart1.target :=
  ⟨ABACDCBDPart1.side.fits, by have := ABACDCBDPart1.side.size; omega, ABACDCBDPart1.part_value⟩

/-- The value of the run of `ABACDCBDPart1` as a part of a term. -/
theorem value_ABACDCBDPart1 (d : ℝ) : RunHasValue d ABACDCBDPart1.lay ABACDCBDPart1.target
    (baseExponents [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10]) 2
    (partLabels d ABACDCBDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACDCBDPart1.line (true, [0, 1, 2, 3])) := by
  have h := part_run (d := d) (n := 8) (v₀ := [.photon 0, .photon 1, .photon 2, .photon 3])
      (ph := [0, 1, 2, 3]) (bs := [4, 5, 6, 7, 8, 9, 10]) (by decide +kernel)
      (run_ABACDCBDPart1.num (num := num) (by decide +kernel) (by decide +kernel))
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([4, 5, 6, 7, 8, 9, 10] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The result of the run of `ABACDCBDPart2`. -/
theorem run_ABACDCBDPart2 : PartRun ABACDCBDPart2.gram ABACDCBDPart2.num 2 ABACDCBDPart2.line
    (false, [4, 5]) [4, 5, 6, 7, 8, 9, 10] ABACDCBDPart2.lay ABACDCBDPart2.target :=
  ⟨ABACDCBDPart2.side.fits, by have := ABACDCBDPart2.side.size; omega, ABACDCBDPart2.part_value⟩

/-- The value of the run of `ABACDCBDPart2` as a part of a term. -/
theorem value_ABACDCBDPart2 (d : ℝ) : RunHasValue d ABACDCBDPart2.lay ABACDCBDPart2.target
    (baseExponents [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10]) 2
    (partLabels d ABACDCBDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACDCBDPart1.line (false, [4, 5])) := by
  have h := part_run (d := d) (n := 8) (v₀ := [.photon 0, .photon 1, .photon 2, .photon 3])
      (ph := [0, 1, 2, 3]) (bs := [4, 5, 6, 7, 8, 9, 10]) (by decide +kernel)
      (run_ABACDCBDPart2.num (num := num) (by decide +kernel) (by decide +kernel))
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([4, 5, 6, 7, 8, 9, 10] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The result of the run of `ABACDCBDPart3`. -/
theorem run_ABACDCBDPart3 : PartRun ABACDCBDPart3.gram ABACDCBDPart3.num 2 ABACDCBDPart3.line
    (false, [6, 7]) [4, 5, 6, 7, 8, 9, 10] ABACDCBDPart3.lay ABACDCBDPart3.target :=
  ⟨ABACDCBDPart3.side.fits, by have := ABACDCBDPart3.side.size; omega, ABACDCBDPart3.part_value⟩

/-- The value of the run of `ABACDCBDPart3` as a part of a term. -/
theorem value_ABACDCBDPart3 (d : ℝ) : RunHasValue d ABACDCBDPart3.lay ABACDCBDPart3.target
    (baseExponents [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10]) 2
    (partLabels d ABACDCBDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACDCBDPart1.line (false, [6, 7])) := by
  have h := part_run (d := d) (n := 8) (v₀ := [.photon 0, .photon 1, .photon 2, .photon 3])
      (ph := [0, 1, 2, 3]) (bs := [4, 5, 6, 7, 8, 9, 10]) (by decide +kernel)
      (run_ABACDCBDPart3.num (num := num) (by decide +kernel) (by decide +kernel))
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([4, 5, 6, 7, 8, 9, 10] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The parts of the word `ABACDCBD` add up to its term. -/
theorem sum_parts_ABACDCBD (d : ℝ) :
    (([(true, [0, 1, 2, 3]), (false, [4, 5]), (false, [6, 7])] : List (Bool × List ℕ)).map
    (partLabels d ABACDCBDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACDCBDPart1.line)).sum = termLabels (hostPhotons 3) (hostDots 3) d
    (2, [.vertex true [0, 1, 0, 2, 3, 2, 1, 3] 3 0 0]) :=
  parts_sum (matches_num d) injective (factorFits_of_test (by decide +kernel)) (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.GroupV.SetThree.Traces.Host3

end
