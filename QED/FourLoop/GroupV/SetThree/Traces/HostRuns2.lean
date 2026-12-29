/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.Join
public import QED.FourLoop.GroupV.SetThree.Traces.Factors01
public import QED.FourLoop.GroupV.SetThree.Traces.Factors02
public import QED.FourLoop.GroupV.SetThree.Traces.Factors03
public import QED.FourLoop.GroupV.SetThree.Traces.Factors05
public import QED.FourLoop.GroupV.SetThree.Traces.Factors11
public import QED.FourLoop.GroupV.SetThree.Traces.Factors12
public import QED.FourLoop.GroupV.SetThree.Traces.Factors13
public import QED.FourLoop.GroupV.SetThree.Traces.Factors15
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDBDCPart1
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDBDCPart2
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDBDCPart3
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDDBC
public import QED.FourLoop.GroupV.SetThree.Traces.WordABCBADDC
public import QED.FourLoop.GroupV.SetThree.Traces.WordABCCADDB

/-!
# The runs for the host 2 of set 3

The terms of set 3 on the host 2 come from 15 runs of the kernel: 9 factors, 3 whole words and 3
parts of words. Here each run gives the value of a factor or of a sum of terms on the host.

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

namespace QED.FourLoop.GroupV.SetThree.Traces.Host2

/-! ### The host -/

/-- The scalar products of the momenta on the host 2, as linear forms in half the labels. -/
def gram : Gram := gramOf [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (7, -1)],
   [(3, 1), (11, -1)],
   [(4, 1), (10, -1), (11, 1), (13, 1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (7, 1)],
   [(12, -1)],
   [(14, -1)]],
  [[(2, 1), (7, -1)],
   [(5, 1), (6, -1), (7, 1)],
   [(2, -2)],
   [(7, 1), (8, -1), (11, 1)],
   [(8, 1), (9, -1), (10, 1), (11, -1)]],
  [[(3, 1), (11, -1)],
   [(12, -1)],
   [(7, 1), (8, -1), (11, 1)],
   [(3, -2)],
   [(13, -1)]],
  [[(4, 1), (10, -1), (11, 1), (13, 1)],
   [(14, -1)],
   [(8, 1), (9, -1), (10, 1), (11, -1)],
   [(13, -1)],
   [(4, -2)]]]

/-- The scalar products are those of the stored host. -/
theorem rowOk_gram : rowOk gram (prob.sec 2) (scal 2) 14 = true := by decide +kernel

/-- The numbers of the lines. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([([(0, 1), (1, 1)], 4),
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (2, 1)], 6),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (2, 1), (3, 1), (4, 1)], 8),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (3, 1)], 10)].lookup v).getD 0

/-- The conditions on the scalar products and on the numbers of the lines. -/
theorem matches_of {num : List (ℕ × ℤ) → ℕ}
    (h : ∀ j : Fin 7, num ((0, 1) :: ((List.range 4).filter fun i =>
      ∃ h : i < 4, (⟨i, h⟩ : Photon) ∈ hostPhotons 2 j).map fun i => (i + 1, 1)) = 4 + j.val)
    (d : ℝ) : Matches (hostPhotons 2) (hostDots 2) (dataAt (scalar d) runUnits gram) num d :=
  matches_of_test (by decide +kernel) rowOk_gram (gramOf_zero (by decide) (by decide)) h d

/-- The conditions `Matches` for the numbers `num`. -/
theorem matches_num (d : ℝ) :
    Matches (hostPhotons 2) (hostDots 2) (dataAt (scalar d) runUnits gram) num d :=
  matches_of (by decide +kernel) d

/-- Different lines of the host have different photons. -/
theorem injective : Function.Injective (hostPhotons 2) := (hostPhotons_spec 2).1

/-! ### The factors -/

/-- The result of the run of `Factor03`. -/
theorem run_factor03 : FactorRun Factor03.gram Factor03.num Factor03.places [4] Factor03.lay
    Factor03.target :=
  ⟨Factor03.side.fits, by have := Factor03.side.size; omega, Factor03.value_places⟩

/-- All words of the factor have 1 line, and these are lines of the host. -/
theorem fits_factor03 : FactorFits (hostPhotons 2) (.mass [0, 0] 0) 1 [.photon 0] :=
    factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor03 : Factor03.places.Perm (linesOf 1 (.mass [0, 0] 0)) := by decide +kernel

/-- The value of the run of `Factor03` as a factor of a term. -/
theorem value_factor03 (d : ℝ) : RunHasValue d Factor03.lay Factor03.target (baseExponents [0] [4])
    (1/4) (factorLabels (hostPhotons 2) (hostDots 2) d (.mass [0, 0] 0)) := by
  have h := factor_run (matches_of (num := Factor03.num) (by decide +kernel) d) injective
      fits_factor03 lines_factor03 (ph := [0]) (bs := [4]) (by decide +kernel) run_factor03
  rwa [show (2 ^ ReadingFactor.twos (.mass [0, 0] 0) 1 / (4 * 2 ^ ([4] : List ℕ).length) : ℚ) =
      1/4 by decide +kernel] at h

/-- The result of the run of `Factor02`. -/
theorem run_factor02 : FactorRun Factor02.gram Factor02.num Factor02.places [10, 7, 8, 9, 10, 10]
    Factor02.lay Factor02.target :=
  ⟨Factor02.side.fits, by have := Factor02.side.size; omega, Factor02.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor02 : FactorFits (hostPhotons 2) (.vertex true [2, 1, 3, 1, 3, 2] 5 0 1) 7
    [.photon 1, .photon 2, .photon 3] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor02 : Factor02.places.Perm
    (linesOf 1 (.vertex true [2, 1, 3, 1, 3, 2] 5 0 1)) := by
  decide +kernel

/-- The value of the run of `Factor02` as a factor of a term. -/
theorem value_factor02 (d : ℝ) : RunHasValue d Factor02.lay Factor02.target
    (baseExponents [1, 2, 3] [10, 7, 8, 9, 10, 10]) 2
    (factorLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 5 0 1)) := by
  have h := factor_run (matches_of (num := Factor02.num) (by decide +kernel) d) injective
      fits_factor02 lines_factor02 (ph := [1, 2, 3]) (bs := [10, 7, 8, 9, 10, 10])
      (by decide +kernel) run_factor02
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [2, 1, 3, 1, 3, 2] 5 0 1) 7 /
      (4 * 2 ^ ([10, 7, 8, 9, 10, 10] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor07`. -/
theorem run_factor07 : FactorRun Factor07.gram Factor07.num Factor07.places [6, 7, 8, 9, 10, 10]
    Factor07.lay Factor07.target :=
  ⟨Factor07.side.fits, by have := Factor07.side.size; omega, Factor07.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor07 : FactorFits (hostPhotons 2) (.vertex true [1, 2, 3, 1, 3, 2] 5 0 1) 7
    [.photon 1, .photon 2, .photon 3] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor07 : Factor07.places.Perm
    (linesOf 1 (.vertex true [1, 2, 3, 1, 3, 2] 5 0 1)) := by
  decide +kernel

/-- The value of the run of `Factor07` as a factor of a term. -/
theorem value_factor07 (d : ℝ) : RunHasValue d Factor07.lay Factor07.target
    (baseExponents [1, 2, 3] [6, 7, 8, 9, 10, 10]) 2
    (factorLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 5 0 1)) := by
  have h := factor_run (matches_of (num := Factor07.num) (by decide +kernel) d) injective
      fits_factor07 lines_factor07 (ph := [1, 2, 3]) (bs := [6, 7, 8, 9, 10, 10])
      (by decide +kernel) run_factor07
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [1, 2, 3, 1, 3, 2] 5 0 1) 7 /
      (4 * 2 ^ ([6, 7, 8, 9, 10, 10] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor08`. -/
theorem run_factor08 : FactorRun Factor08.gram Factor08.num Factor08.places [6, 7, 8, 7, 10, 10]
    Factor08.lay Factor08.target :=
  ⟨Factor08.side.fits, by have := Factor08.side.size; omega, Factor08.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor08 : FactorFits (hostPhotons 2) (.vertex true [1, 2, 3, 3, 1, 2] 5 0 1) 7
    [.photon 1, .photon 2, .photon 3] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor08 : Factor08.places.Perm
    (linesOf 1 (.vertex true [1, 2, 3, 3, 1, 2] 5 0 1)) := by
  decide +kernel

/-- The value of the run of `Factor08` as a factor of a term. -/
theorem value_factor08 (d : ℝ) : RunHasValue d Factor08.lay Factor08.target
    (baseExponents [1, 2, 3] [6, 7, 8, 7, 10, 10]) 2
    (factorLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 5 0 1)) := by
  have h := factor_run (matches_of (num := Factor08.num) (by decide +kernel) d) injective
      fits_factor08 lines_factor08 (ph := [1, 2, 3]) (bs := [6, 7, 8, 7, 10, 10])
      (by decide +kernel) run_factor08
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [1, 2, 3, 3, 1, 2] 5 0 1) 7 /
      (4 * 2 ^ ([6, 7, 8, 7, 10, 10] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor10`. -/
theorem run_factor10 : FactorRun Factor10.gram Factor10.num Factor10.places [10, 9, 8, 7, 6, 6]
    Factor10.lay Factor10.target :=
  ⟨Factor10.side.fits, by have := Factor10.side.size; omega, Factor10.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor10 : FactorFits (hostPhotons 2) (.vertex true [2, 3, 1, 3, 2, 1] 5 0 1) 7
    [.photon 1, .photon 2, .photon 3] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor10 : Factor10.places.Perm
    (linesOf 1 (.vertex true [2, 3, 1, 3, 2, 1] 5 0 1)) := by
  decide +kernel

/-- The value of the run of `Factor10` as a factor of a term. -/
theorem value_factor10 (d : ℝ) : RunHasValue d Factor10.lay Factor10.target
    (baseExponents [1, 2, 3] [10, 9, 8, 7, 6, 6]) 2
    (factorLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 5 0 1)) := by
  have h := factor_run (matches_of (num := Factor10.num) (by decide +kernel) d) injective
      fits_factor10 lines_factor10 (ph := [1, 2, 3]) (bs := [10, 9, 8, 7, 6, 6]) (by decide +kernel)
      run_factor10
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [2, 3, 1, 3, 2, 1] 5 0 1) 7 /
      (4 * 2 ^ ([10, 9, 8, 7, 6, 6] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor34`. -/
theorem run_factor34 : FactorRun Factor34.gram Factor34.num Factor34.places [10, 9, 8, 7, 10, 10]
    Factor34.lay Factor34.target :=
  ⟨Factor34.side.fits, by have := Factor34.side.size; omega, Factor34.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor34 : FactorFits (hostPhotons 2) (.vertex true [2, 1, 3, 1, 3, 2] 1 1 0) 7
    [.photon 1, .photon 2, .photon 3] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor34 : Factor34.places.Perm
    (linesOf 1 (.vertex true [2, 1, 3, 1, 3, 2] 1 1 0)) := by
  decide +kernel

/-- The value of the run of `Factor34` as a factor of a term. -/
theorem value_factor34 (d : ℝ) : RunHasValue d Factor34.lay Factor34.target
    (baseExponents [1, 2, 3] [10, 9, 8, 7, 10, 10]) 2
    (factorLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 1 1 0)) := by
  have h := factor_run (matches_of (num := Factor34.num) (by decide +kernel) d) injective
      fits_factor34 lines_factor34 (ph := [1, 2, 3]) (bs := [10, 9, 8, 7, 10, 10])
      (by decide +kernel) run_factor34
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [2, 1, 3, 1, 3, 2] 1 1 0) 7 /
      (4 * 2 ^ ([10, 9, 8, 7, 10, 10] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor37`. -/
theorem run_factor37 : FactorRun Factor37.gram Factor37.num Factor37.places [6, 7, 8, 9, 10, 10]
    Factor37.lay Factor37.target :=
  ⟨Factor37.side.fits, by have := Factor37.side.size; omega, Factor37.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor37 : FactorFits (hostPhotons 2) (.vertex true [2, 3, 1, 3, 2, 1] 1 1 0) 7
    [.photon 1, .photon 2, .photon 3] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor37 : Factor37.places.Perm
    (linesOf 1 (.vertex true [2, 3, 1, 3, 2, 1] 1 1 0)) := by
  decide +kernel

/-- The value of the run of `Factor37` as a factor of a term. -/
theorem value_factor37 (d : ℝ) : RunHasValue d Factor37.lay Factor37.target
    (baseExponents [1, 2, 3] [6, 7, 8, 9, 10, 10]) 2
    (factorLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 1 1 0)) := by
  have h := factor_run (matches_of (num := Factor37.num) (by decide +kernel) d) injective
      fits_factor37 lines_factor37 (ph := [1, 2, 3]) (bs := [6, 7, 8, 9, 10, 10])
      (by decide +kernel) run_factor37
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [2, 3, 1, 3, 2, 1] 1 1 0) 7 /
      (4 * 2 ^ ([6, 7, 8, 9, 10, 10] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor38`. -/
theorem run_factor38 : FactorRun Factor38.gram Factor38.num Factor38.places [10, 7, 8, 7, 6, 6]
    Factor38.lay Factor38.target :=
  ⟨Factor38.side.fits, by have := Factor38.side.size; omega, Factor38.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor38 : FactorFits (hostPhotons 2) (.vertex true [1, 2, 3, 3, 1, 2] 1 1 0) 7
    [.photon 1, .photon 2, .photon 3] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor38 : Factor38.places.Perm
    (linesOf 1 (.vertex true [1, 2, 3, 3, 1, 2] 1 1 0)) := by
  decide +kernel

/-- The value of the run of `Factor38` as a factor of a term. -/
theorem value_factor38 (d : ℝ) : RunHasValue d Factor38.lay Factor38.target
    (baseExponents [1, 2, 3] [10, 7, 8, 7, 6, 6]) 2
    (factorLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 1 1 0)) := by
  have h := factor_run (matches_of (num := Factor38.num) (by decide +kernel) d) injective
      fits_factor38 lines_factor38 (ph := [1, 2, 3]) (bs := [10, 7, 8, 7, 6, 6]) (by decide +kernel)
      run_factor38
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [1, 2, 3, 3, 1, 2] 1 1 0) 7 /
      (4 * 2 ^ ([10, 7, 8, 7, 6, 6] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor40`. -/
theorem run_factor40 : FactorRun Factor40.gram Factor40.num Factor40.places [10, 9, 8, 7, 6, 6]
    Factor40.lay Factor40.target :=
  ⟨Factor40.side.fits, by have := Factor40.side.size; omega, Factor40.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor40 : FactorFits (hostPhotons 2) (.vertex true [1, 2, 3, 1, 3, 2] 1 1 0) 7
    [.photon 1, .photon 2, .photon 3] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor40 : Factor40.places.Perm
    (linesOf 1 (.vertex true [1, 2, 3, 1, 3, 2] 1 1 0)) := by
  decide +kernel

/-- The value of the run of `Factor40` as a factor of a term. -/
theorem value_factor40 (d : ℝ) : RunHasValue d Factor40.lay Factor40.target
    (baseExponents [1, 2, 3] [10, 9, 8, 7, 6, 6]) 2
    (factorLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 1 1 0)) := by
  have h := factor_run (matches_of (num := Factor40.num) (by decide +kernel) d) injective
      fits_factor40 lines_factor40 (ph := [1, 2, 3]) (bs := [10, 9, 8, 7, 6, 6]) (by decide +kernel)
      run_factor40
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [1, 2, 3, 1, 3, 2] 1 1 0) 7 /
      (4 * 2 ^ ([10, 9, 8, 7, 6, 6] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-! ### The whole words -/

/-- The result of the run of `ABACDDBC`. -/
theorem run_ABACDDBC : WordRun ABACDDBC.gram ABACDDBC.num ABACDDBC.places [4, 5, 6, 7, 8, 7, 10]
    ABACDDBC.lay ABACDDBC.target :=
  ⟨ABACDDBC.side.fits, by have := ABACDDBC.side.size; omega, ABACDDBC.reading_places⟩

/-- All words of the terms have eight lines, and these are lines of the host. -/
theorem fits_ABACDDBC : ∀ k ∈ ([(2, [0, 1, 0, 2, 3, 3, 1, 2], 3)] : List (ℤ × List Photon × ℕ)),
    FactorFits (hostPhotons 2) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3] :=
    fun k hk => factorFits_of_test (List.all_eq_true.1
    (show ([(2, [0, 1, 0, 2, 3, 3, 1, 2], 3)] : List (ℤ × List Photon × ℕ)).all
    (fun k => factorTest (hostPhotons 2) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3]) = true by decide +kernel) k hk)

/-- The lines of the run are the words of the terms. -/
theorem lines_ABACDDBC : ABACDDBC.places.Perm
    (([(2, [0, 1, 0, 2, 3, 3, 1, 2], 3)] : List (ℤ × List Photon × ℕ)).flatMap fun k => linesOf k.1
    (.vertex true k.2.1 k.2.2 0 0)) := by
  decide +kernel

/-- The run and the host have the same numbers of the lines. -/
theorem agree_ABACDDBC : (ABACDDBC.places.all fun y => agree ABACDDBC.num num y.2) = true := by
  decide +kernel

/-- The value of the run of `ABACDDBC` as a sum of terms. -/
theorem value_ABACDDBC (d : ℝ) : RunHasValue d ABACDDBC.lay ABACDDBC.target
    (baseExponents [0, 1, 2, 3] [4, 5, 6, 7, 8, 7, 10]) 2
    (([(2, [.vertex true [0, 1, 0, 2, 3, 3, 1, 2] 3 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 2) (hostDots 2) d)).sum := by
  have h := words_run (matches_num d) injective fits_ABACDDBC lines_ABACDDBC agree_ABACDDBC
      (ph := [0, 1, 2, 3]) (bs := [4, 5, 6, 7, 8, 7, 10]) (by decide +kernel) run_ABACDDBC
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([4, 5, 6, 7, 8, 7, 10] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The result of the run of `ABCBADDC`. -/
theorem run_ABCBADDC : WordRun ABCBADDC.gram ABCBADDC.num ABCBADDC.places [10, 9, 8, 7, 6, 5, 6]
    ABCBADDC.lay ABCBADDC.target :=
  ⟨ABCBADDC.side.fits, by have := ABCBADDC.side.size; omega, ABCBADDC.reading_places⟩

/-- All words of the terms have eight lines, and these are lines of the host. -/
theorem fits_ABCBADDC : ∀ k ∈ ([(2, [2, 3, 1, 3, 2, 0, 0, 1], 5)] : List (ℤ × List Photon × ℕ)),
    FactorFits (hostPhotons 2) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3] :=
    fun k hk => factorFits_of_test (List.all_eq_true.1
    (show ([(2, [2, 3, 1, 3, 2, 0, 0, 1], 5)] : List (ℤ × List Photon × ℕ)).all
    (fun k => factorTest (hostPhotons 2) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3]) = true by decide +kernel) k hk)

/-- The lines of the run are the words of the terms. -/
theorem lines_ABCBADDC : ABCBADDC.places.Perm
    (([(2, [2, 3, 1, 3, 2, 0, 0, 1], 5)] : List (ℤ × List Photon × ℕ)).flatMap fun k => linesOf k.1
    (.vertex true k.2.1 k.2.2 0 0)) := by
  decide +kernel

/-- The run and the host have the same numbers of the lines. -/
theorem agree_ABCBADDC : (ABCBADDC.places.all fun y => agree ABCBADDC.num num y.2) = true := by
  decide +kernel

/-- The value of the run of `ABCBADDC` as a sum of terms. -/
theorem value_ABCBADDC (d : ℝ) : RunHasValue d ABCBADDC.lay ABCBADDC.target
    (baseExponents [0, 1, 2, 3] [10, 9, 8, 7, 6, 5, 6]) 2
    (([(2, [.vertex true [2, 3, 1, 3, 2, 0, 0, 1] 5 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 2) (hostDots 2) d)).sum := by
  have h := words_run (matches_num d) injective fits_ABCBADDC lines_ABCBADDC agree_ABCBADDC
      (ph := [0, 1, 2, 3]) (bs := [10, 9, 8, 7, 6, 5, 6]) (by decide +kernel) run_ABCBADDC
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([10, 9, 8, 7, 6, 5, 6] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The result of the run of `ABCCADDB`. -/
theorem run_ABCCADDB : WordRun ABCCADDB.gram ABCCADDB.num ABCCADDB.places [10, 7, 8, 7, 6, 5, 6]
    ABCCADDB.lay ABCCADDB.target :=
  ⟨ABCCADDB.side.fits, by have := ABCCADDB.side.size; omega, ABCCADDB.reading_places⟩

/-- All words of the terms have eight lines, and these are lines of the host. -/
theorem fits_ABCCADDB : ∀ k ∈ ([(2, [2, 1, 3, 3, 2, 0, 0, 1], 5)] : List (ℤ × List Photon × ℕ)),
    FactorFits (hostPhotons 2) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3] :=
    fun k hk => factorFits_of_test (List.all_eq_true.1
    (show ([(2, [2, 1, 3, 3, 2, 0, 0, 1], 5)] : List (ℤ × List Photon × ℕ)).all
    (fun k => factorTest (hostPhotons 2) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3]) = true by decide +kernel) k hk)

/-- The lines of the run are the words of the terms. -/
theorem lines_ABCCADDB : ABCCADDB.places.Perm
    (([(2, [2, 1, 3, 3, 2, 0, 0, 1], 5)] : List (ℤ × List Photon × ℕ)).flatMap fun k => linesOf k.1
    (.vertex true k.2.1 k.2.2 0 0)) := by
  decide +kernel

/-- The run and the host have the same numbers of the lines. -/
theorem agree_ABCCADDB : (ABCCADDB.places.all fun y => agree ABCCADDB.num num y.2) = true := by
  decide +kernel

/-- The value of the run of `ABCCADDB` as a sum of terms. -/
theorem value_ABCCADDB (d : ℝ) : RunHasValue d ABCCADDB.lay ABCCADDB.target
    (baseExponents [0, 1, 2, 3] [10, 7, 8, 7, 6, 5, 6]) 2
    (([(2, [.vertex true [2, 1, 3, 3, 2, 0, 0, 1] 5 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 2) (hostDots 2) d)).sum := by
  have h := words_run (matches_num d) injective fits_ABCCADDB lines_ABCCADDB agree_ABCCADDB
      (ph := [0, 1, 2, 3]) (bs := [10, 7, 8, 7, 6, 5, 6]) (by decide +kernel) run_ABCCADDB
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([10, 7, 8, 7, 6, 5, 6] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-! ### The words in parts -/

/-- The result of the run of `ABACDBDCPart1`. -/
theorem run_ABACDBDCPart1 : PartRun ABACDBDCPart1.gram ABACDBDCPart1.num 2 ABACDBDCPart1.line
    (true, [0, 1, 2, 3]) [4, 5, 6, 7, 8, 9, 10] ABACDBDCPart1.lay ABACDBDCPart1.target :=
  ⟨ABACDBDCPart1.side.fits, by have := ABACDBDCPart1.side.size; omega, ABACDBDCPart1.part_value⟩

/-- The value of the run of `ABACDBDCPart1` as a part of a term. -/
theorem value_ABACDBDCPart1 (d : ℝ) : RunHasValue d ABACDBDCPart1.lay ABACDBDCPart1.target
    (baseExponents [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10]) 2
    (partLabels d ABACDBDCPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACDBDCPart1.line (true, [0, 1, 2, 3])) := by
  have h := part_run (d := d) (n := 8) (v₀ := [.photon 0, .photon 1, .photon 2, .photon 3])
      (ph := [0, 1, 2, 3]) (bs := [4, 5, 6, 7, 8, 9, 10]) (by decide +kernel)
      (run_ABACDBDCPart1.num (num := num) (by decide +kernel) (by decide +kernel))
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([4, 5, 6, 7, 8, 9, 10] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The result of the run of `ABACDBDCPart2`. -/
theorem run_ABACDBDCPart2 : PartRun ABACDBDCPart2.gram ABACDBDCPart2.num 2 ABACDBDCPart2.line
    (false, [4, 5]) [4, 5, 6, 7, 8, 9, 10] ABACDBDCPart2.lay ABACDBDCPart2.target :=
  ⟨ABACDBDCPart2.side.fits, by have := ABACDBDCPart2.side.size; omega, ABACDBDCPart2.part_value⟩

/-- The value of the run of `ABACDBDCPart2` as a part of a term. -/
theorem value_ABACDBDCPart2 (d : ℝ) : RunHasValue d ABACDBDCPart2.lay ABACDBDCPart2.target
    (baseExponents [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10]) 2
    (partLabels d ABACDBDCPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACDBDCPart1.line (false, [4, 5])) := by
  have h := part_run (d := d) (n := 8) (v₀ := [.photon 0, .photon 1, .photon 2, .photon 3])
      (ph := [0, 1, 2, 3]) (bs := [4, 5, 6, 7, 8, 9, 10]) (by decide +kernel)
      (run_ABACDBDCPart2.num (num := num) (by decide +kernel) (by decide +kernel))
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([4, 5, 6, 7, 8, 9, 10] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The result of the run of `ABACDBDCPart3`. -/
theorem run_ABACDBDCPart3 : PartRun ABACDBDCPart3.gram ABACDBDCPart3.num 2 ABACDBDCPart3.line
    (false, [6, 7]) [4, 5, 6, 7, 8, 9, 10] ABACDBDCPart3.lay ABACDBDCPart3.target :=
  ⟨ABACDBDCPart3.side.fits, by have := ABACDBDCPart3.side.size; omega, ABACDBDCPart3.part_value⟩

/-- The value of the run of `ABACDBDCPart3` as a part of a term. -/
theorem value_ABACDBDCPart3 (d : ℝ) : RunHasValue d ABACDBDCPart3.lay ABACDBDCPart3.target
    (baseExponents [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10]) 2
    (partLabels d ABACDBDCPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACDBDCPart1.line (false, [6, 7])) := by
  have h := part_run (d := d) (n := 8) (v₀ := [.photon 0, .photon 1, .photon 2, .photon 3])
      (ph := [0, 1, 2, 3]) (bs := [4, 5, 6, 7, 8, 9, 10]) (by decide +kernel)
      (run_ABACDBDCPart3.num (num := num) (by decide +kernel) (by decide +kernel))
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([4, 5, 6, 7, 8, 9, 10] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The parts of the word `ABACDBDC` add up to its term. -/
theorem sum_parts_ABACDBDC (d : ℝ) :
    (([(true, [0, 1, 2, 3]), (false, [4, 5]), (false, [6, 7])] : List (Bool × List ℕ)).map
    (partLabels d ABACDBDCPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACDBDCPart1.line)).sum = termLabels (hostPhotons 2) (hostDots 2) d
    (2, [.vertex true [0, 1, 0, 2, 3, 1, 3, 2] 3 0 0]) :=
  parts_sum (matches_num d) injective (factorFits_of_test (by decide +kernel)) (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.GroupV.SetThree.Traces.Host2

end
