/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.Join
public import QED.FourLoop.GroupV.SetThree.Traces.Factors01
public import QED.FourLoop.GroupV.SetThree.Traces.Factors02
public import QED.FourLoop.GroupV.SetThree.Traces.Factors06
public import QED.FourLoop.GroupV.SetThree.Traces.Factors07
public import QED.FourLoop.GroupV.SetThree.Traces.Factors08
public import QED.FourLoop.GroupV.SetThree.Traces.Factors09
public import QED.FourLoop.GroupV.SetThree.Traces.Factors10
public import QED.FourLoop.GroupV.SetThree.Traces.Factors11
public import QED.FourLoop.GroupV.SetThree.Traces.Factors12
public import QED.FourLoop.GroupV.SetThree.Traces.Factors16
public import QED.FourLoop.GroupV.SetThree.Traces.Factors17
public import QED.FourLoop.GroupV.SetThree.Traces.Factors18
public import QED.FourLoop.GroupV.SetThree.Traces.Factors19
public import QED.FourLoop.GroupV.SetThree.Traces.Factors20
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACBDCDPart1
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACBDCDPart2
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACBDDC
public import QED.FourLoop.GroupV.SetThree.Traces.WordABBCADDC

/-!
# The runs for the host 0 of set 3

The terms of set 3 on the host 0 come from 44 runs of the kernel: 40 factors, 2 whole words and 2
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

namespace QED.FourLoop.GroupV.SetThree.Traces.Host0

/-! ### The host -/

/-- The scalar products of the momenta on the host 0, as linear forms in half the labels. -/
def gram : Gram := gramOf [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (7, -1)],
   [(3, 1), (9, -1)],
   [(4, 1), (11, -1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (7, 1)],
   [(12, -1)],
   [(13, -1)]],
  [[(2, 1), (7, -1)],
   [(5, 1), (6, -1), (7, 1)],
   [(2, -2)],
   [(7, 1), (8, -1), (9, 1)],
   [(14, -1)]],
  [[(3, 1), (9, -1)],
   [(12, -1)],
   [(7, 1), (8, -1), (9, 1)],
   [(3, -2)],
   [(9, 1), (10, -1), (11, 1)]],
  [[(4, 1), (11, -1)],
   [(13, -1)],
   [(14, -1)],
   [(9, 1), (10, -1), (11, 1)],
   [(4, -2)]]]

/-- The scalar products are those of the stored host. -/
theorem rowOk_gram : rowOk gram (prob.sec 0) (scal 0) 14 = true := by decide +kernel

/-- The numbers of the lines. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([([(0, 1), (1, 1)], 4),
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (2, 1)], 6),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (3, 1)], 8),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (4, 1)], 10)].lookup v).getD 0

/-- The conditions on the scalar products and on the numbers of the lines. -/
theorem matches_of {num : List (ℕ × ℤ) → ℕ}
    (h : ∀ j : Fin 7, num ((0, 1) :: ((List.range 4).filter fun i =>
      ∃ h : i < 4, (⟨i, h⟩ : Photon) ∈ hostPhotons 0 j).map fun i => (i + 1, 1)) = 4 + j.val)
    (d : ℝ) : Matches (hostPhotons 0) (hostDots 0) (dataAt (scalar d) runUnits gram) num d :=
  matches_of_test (by decide +kernel) rowOk_gram (gramOf_zero (by decide) (by decide)) h d

/-- The conditions `Matches` for the numbers `num`. -/
theorem matches_num (d : ℝ) :
    Matches (hostPhotons 0) (hostDots 0) (dataAt (scalar d) runUnits gram) num d :=
  matches_of (by decide +kernel) d

/-- Different lines of the host have different photons. -/
theorem injective : Function.Injective (hostPhotons 0) := (hostPhotons_spec 0).1

/-! ### The factors -/

/-- The result of the run of `Factor01`. -/
theorem run_factor01 : FactorRun Factor01.gram Factor01.num Factor01.places [10] Factor01.lay
    Factor01.target :=
  ⟨Factor01.side.fits, by have := Factor01.side.size; omega, Factor01.value_places⟩

/-- All words of the factor have 1 line, and these are lines of the host. -/
theorem fits_factor01 : FactorFits (hostPhotons 0) (.mass [3, 3] 0) 1 [.photon 3] :=
    factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor01 : Factor01.places.Perm (linesOf 1 (.mass [3, 3] 0)) := by decide +kernel

/-- The value of the run of `Factor01` as a factor of a term. -/
theorem value_factor01 (d : ℝ) : RunHasValue d Factor01.lay Factor01.target (baseExponents [3] [10])
    (1/4) (factorLabels (hostPhotons 0) (hostDots 0) d (.mass [3, 3] 0)) := by
  have h := factor_run (matches_of (num := Factor01.num) (by decide +kernel) d) injective
      fits_factor01 lines_factor01 (ph := [3]) (bs := [10]) (by decide +kernel) run_factor01
  rwa [show (2 ^ ReadingFactor.twos (.mass [3, 3] 0) 1 / (4 * 2 ^ ([10] : List ℕ).length) : ℚ) =
      1/4 by decide +kernel] at h

/-- The result of the run of `Factor16`. -/
theorem run_factor16 : FactorRun Factor16.gram Factor16.num Factor16.places [8] Factor16.lay
    Factor16.target :=
  ⟨Factor16.side.fits, by have := Factor16.side.size; omega, Factor16.value_places⟩

/-- All words of the factor have 1 line, and these are lines of the host. -/
theorem fits_factor16 : FactorFits (hostPhotons 0) (.mass [2, 2] 0) 1 [.photon 2] :=
    factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor16 : Factor16.places.Perm (linesOf 1 (.mass [2, 2] 0)) := by decide +kernel

/-- The value of the run of `Factor16` as a factor of a term. -/
theorem value_factor16 (d : ℝ) : RunHasValue d Factor16.lay Factor16.target (baseExponents [2] [8])
    (1/4) (factorLabels (hostPhotons 0) (hostDots 0) d (.mass [2, 2] 0)) := by
  have h := factor_run (matches_of (num := Factor16.num) (by decide +kernel) d) injective
      fits_factor16 lines_factor16 (ph := [2]) (bs := [8]) (by decide +kernel) run_factor16
  rwa [show (2 ^ ReadingFactor.twos (.mass [2, 2] 0) 1 / (4 * 2 ^ ([8] : List ℕ).length) : ℚ) =
      1/4 by decide +kernel] at h

/-- The result of the run of `Factor21`. -/
theorem run_factor21 : FactorRun Factor21.gram Factor21.num Factor21.places [8, 9, 10] Factor21.lay
    Factor21.target :=
  ⟨Factor21.side.fits, by have := Factor21.side.size; omega, Factor21.value_places⟩

/-- All words of the factor have 3 lines, and these are lines of the host. -/
theorem fits_factor21 : FactorFits (hostPhotons 0) (.mass [2, 3, 2, 3] 0) 3
    [.photon 2, .photon 3] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor21 : Factor21.places.Perm (linesOf 1 (.mass [2, 3, 2, 3] 0)) := by
  decide +kernel

/-- The value of the run of `Factor21` as a factor of a term. -/
theorem value_factor21 (d : ℝ) : RunHasValue d Factor21.lay Factor21.target
    (baseExponents [2, 3] [8, 9, 10]) (1/4) (factorLabels (hostPhotons 0) (hostDots 0) d
    (.mass [2, 3, 2, 3] 0)) := by
  have h := factor_run (matches_of (num := Factor21.num) (by decide +kernel) d) injective
      fits_factor21 lines_factor21 (ph := [2, 3]) (bs := [8, 9, 10]) (by decide +kernel)
      run_factor21
  rwa [show (2 ^ ReadingFactor.twos (.mass [2, 3, 2, 3] 0) 3 /
      (4 * 2 ^ ([8, 9, 10] : List ℕ).length) : ℚ) = 1/4 by decide +kernel] at h

/-- The result of the run of `Factor23`. -/
theorem run_factor23 : FactorRun Factor23.gram Factor23.num Factor23.places [4, 4] Factor23.lay
    Factor23.target :=
  ⟨Factor23.side.fits, by have := Factor23.side.size; omega, Factor23.value_places⟩

/-- All words of the factor have 4 lines, and these are lines of the host. -/
theorem fits_factor23 : FactorFits (hostPhotons 0) (.vertex true [0, 0] 1 1 1) 4 [.photon 0] :=
    factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor23 : Factor23.places.Perm (linesOf 1 (.vertex true [0, 0] 1 1 1)) := by
  decide +kernel

/-- The value of the run of `Factor23` as a factor of a term. -/
theorem value_factor23 (d : ℝ) : RunHasValue d Factor23.lay Factor23.target
    (baseExponents [0] [4, 4]) 4 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [0, 0] 1 1 1)) := by
  have h := factor_run (matches_of (num := Factor23.num) (by decide +kernel) d) injective
      fits_factor23 lines_factor23 (ph := [0]) (bs := [4, 4]) (by decide +kernel) run_factor23
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 0] 1 1 1) 4 /
      (4 * 2 ^ ([4, 4] : List ℕ).length) : ℚ) = 4 by decide +kernel] at h

/-- The result of the run of `Factor25`. -/
theorem run_factor25 : FactorRun Factor25.gram Factor25.num Factor25.places [8, 9, 8] Factor25.lay
    Factor25.target :=
  ⟨Factor25.side.fits, by have := Factor25.side.size; omega, Factor25.value_places⟩

/-- All words of the factor have 3 lines, and these are lines of the host. -/
theorem fits_factor25 : FactorFits (hostPhotons 0) (.mass [2, 3, 3, 2] 0) 3
    [.photon 2, .photon 3] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor25 : Factor25.places.Perm (linesOf 1 (.mass [2, 3, 3, 2] 0)) := by
  decide +kernel

/-- The value of the run of `Factor25` as a factor of a term. -/
theorem value_factor25 (d : ℝ) : RunHasValue d Factor25.lay Factor25.target
    (baseExponents [2, 3] [8, 9, 8]) (1/4) (factorLabels (hostPhotons 0) (hostDots 0) d
    (.mass [2, 3, 3, 2] 0)) := by
  have h := factor_run (matches_of (num := Factor25.num) (by decide +kernel) d) injective
      fits_factor25 lines_factor25 (ph := [2, 3]) (bs := [8, 9, 8]) (by decide +kernel) run_factor25
  rwa [show (2 ^ ReadingFactor.twos (.mass [2, 3, 3, 2] 0) 3 /
      (4 * 2 ^ ([8, 9, 8] : List ℕ).length) : ℚ) = 1/4 by decide +kernel] at h

/-- The result of the run of `Factor27`. -/
theorem run_factor27 : FactorRun Factor27.gram Factor27.num Factor27.places [10] Factor27.lay
    Factor27.target :=
  ⟨Factor27.side.fits, by have := Factor27.side.size; omega, Factor27.value_places⟩

/-- All words of the factor have 2 lines, and these are lines of the host. -/
theorem fits_factor27 : FactorFits (hostPhotons 0) (.mass [3, 3] 1) 2 [.photon 3] :=
    factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor27 : Factor27.places.Perm (linesOf 1 (.mass [3, 3] 1)) := by decide +kernel

/-- The value of the run of `Factor27` as a factor of a term. -/
theorem value_factor27 (d : ℝ) : RunHasValue d Factor27.lay Factor27.target (baseExponents [3] [10])
    (1/2) (factorLabels (hostPhotons 0) (hostDots 0) d (.mass [3, 3] 1)) := by
  have h := factor_run (matches_of (num := Factor27.num) (by decide +kernel) d) injective
      fits_factor27 lines_factor27 (ph := [3]) (bs := [10]) (by decide +kernel) run_factor27
  rwa [show (2 ^ ReadingFactor.twos (.mass [3, 3] 1) 2 / (4 * 2 ^ ([10] : List ℕ).length) : ℚ) =
      1/2 by decide +kernel] at h

/-- The result of the run of `Factor28`. -/
theorem run_factor28 : FactorRun Factor28.gram Factor28.num Factor28.places [6] Factor28.lay
    Factor28.target :=
  ⟨Factor28.side.fits, by have := Factor28.side.size; omega, Factor28.value_places⟩

/-- All words of the factor have 1 line, and these are lines of the host. -/
theorem fits_factor28 : FactorFits (hostPhotons 0) (.mass [1, 1] 0) 1 [.photon 1] :=
    factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor28 : Factor28.places.Perm (linesOf 1 (.mass [1, 1] 0)) := by decide +kernel

/-- The value of the run of `Factor28` as a factor of a term. -/
theorem value_factor28 (d : ℝ) : RunHasValue d Factor28.lay Factor28.target (baseExponents [1] [6])
    (1/4) (factorLabels (hostPhotons 0) (hostDots 0) d (.mass [1, 1] 0)) := by
  have h := factor_run (matches_of (num := Factor28.num) (by decide +kernel) d) injective
      fits_factor28 lines_factor28 (ph := [1]) (bs := [6]) (by decide +kernel) run_factor28
  rwa [show (2 ^ ReadingFactor.twos (.mass [1, 1] 0) 1 / (4 * 2 ^ ([6] : List ℕ).length) : ℚ) =
      1/4 by decide +kernel] at h

/-- The result of the run of `Factor29`. -/
theorem run_factor29 : FactorRun Factor29.gram Factor29.num Factor29.places [8] Factor29.lay
    Factor29.target :=
  ⟨Factor29.side.fits, by have := Factor29.side.size; omega, Factor29.value_places⟩

/-- All words of the factor have 2 lines, and these are lines of the host. -/
theorem fits_factor29 : FactorFits (hostPhotons 0) (.mass [2, 2] 1) 2 [.photon 2] :=
    factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor29 : Factor29.places.Perm (linesOf 1 (.mass [2, 2] 1)) := by decide +kernel

/-- The value of the run of `Factor29` as a factor of a term. -/
theorem value_factor29 (d : ℝ) : RunHasValue d Factor29.lay Factor29.target (baseExponents [2] [8])
    (1/2) (factorLabels (hostPhotons 0) (hostDots 0) d (.mass [2, 2] 1)) := by
  have h := factor_run (matches_of (num := Factor29.num) (by decide +kernel) d) injective
      fits_factor29 lines_factor29 (ph := [2]) (bs := [8]) (by decide +kernel) run_factor29
  rwa [show (2 ^ ReadingFactor.twos (.mass [2, 2] 1) 2 / (4 * 2 ^ ([8] : List ℕ).length) : ℚ) =
      1/2 by decide +kernel] at h

/-- The result of the run of `Factor00`. -/
theorem run_factor00 : FactorRun Factor00.gram Factor00.num Factor00.places [6, 5, 6, 7, 6, 6]
    Factor00.lay Factor00.target :=
  ⟨Factor00.side.fits, by have := Factor00.side.size; omega, Factor00.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor00 : FactorFits (hostPhotons 0) (.vertex true [1, 0, 0, 2, 2, 1] 5 0 1) 7
    [.photon 0, .photon 1, .photon 2] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor00 : Factor00.places.Perm
    (linesOf 1 (.vertex true [1, 0, 0, 2, 2, 1] 5 0 1)) := by
  decide +kernel

/-- The value of the run of `Factor00` as a factor of a term. -/
theorem value_factor00 (d : ℝ) : RunHasValue d Factor00.lay Factor00.target
    (baseExponents [0, 1, 2] [6, 5, 6, 7, 6, 6]) 2
    (factorLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 5 0 1)) := by
  have h := factor_run (matches_of (num := Factor00.num) (by decide +kernel) d) injective
      fits_factor00 lines_factor00 (ph := [0, 1, 2]) (bs := [6, 5, 6, 7, 6, 6]) (by decide +kernel)
      run_factor00
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [1, 0, 0, 2, 2, 1] 5 0 1) 7 /
      (4 * 2 ^ ([6, 5, 6, 7, 6, 6] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor06`. -/
theorem run_factor06 : FactorRun Factor06.gram Factor06.num Factor06.places [4, 5, 6, 7, 6, 6]
    Factor06.lay Factor06.target :=
  ⟨Factor06.side.fits, by have := Factor06.side.size; omega, Factor06.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor06 : FactorFits (hostPhotons 0) (.vertex true [0, 1, 0, 2, 2, 1] 5 0 1) 7
    [.photon 0, .photon 1, .photon 2] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor06 : Factor06.places.Perm
    (linesOf 1 (.vertex true [0, 1, 0, 2, 2, 1] 5 0 1)) := by
  decide +kernel

/-- The value of the run of `Factor06` as a factor of a term. -/
theorem value_factor06 (d : ℝ) : RunHasValue d Factor06.lay Factor06.target
    (baseExponents [0, 1, 2] [4, 5, 6, 7, 6, 6]) 2
    (factorLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 5 0 1)) := by
  have h := factor_run (matches_of (num := Factor06.num) (by decide +kernel) d) injective
      fits_factor06 lines_factor06 (ph := [0, 1, 2]) (bs := [4, 5, 6, 7, 6, 6]) (by decide +kernel)
      run_factor06
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 1, 0, 2, 2, 1] 5 0 1) 7 /
      (4 * 2 ^ ([4, 5, 6, 7, 6, 6] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor11`. -/
theorem run_factor11 : FactorRun Factor11.gram Factor11.num Factor11.places [4, 5, 6, 7, 8, 8]
    Factor11.lay Factor11.target :=
  ⟨Factor11.side.fits, by have := Factor11.side.size; omega, Factor11.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor11 : FactorFits (hostPhotons 0) (.vertex true [0, 1, 0, 2, 1, 2] 5 0 1) 7
    [.photon 0, .photon 1, .photon 2] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor11 : Factor11.places.Perm
    (linesOf 1 (.vertex true [0, 1, 0, 2, 1, 2] 5 0 1)) := by
  decide +kernel

/-- The value of the run of `Factor11` as a factor of a term. -/
theorem value_factor11 (d : ℝ) : RunHasValue d Factor11.lay Factor11.target
    (baseExponents [0, 1, 2] [4, 5, 6, 7, 8, 8]) 2
    (factorLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 5 0 1)) := by
  have h := factor_run (matches_of (num := Factor11.num) (by decide +kernel) d) injective
      fits_factor11 lines_factor11 (ph := [0, 1, 2]) (bs := [4, 5, 6, 7, 8, 8]) (by decide +kernel)
      run_factor11
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 1, 0, 2, 1, 2] 5 0 1) 7 /
      (4 * 2 ^ ([4, 5, 6, 7, 8, 8] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor12`. -/
theorem run_factor12 : FactorRun Factor12.gram Factor12.num Factor12.places [6, 5, 6, 7, 8, 8]
    Factor12.lay Factor12.target :=
  ⟨Factor12.side.fits, by have := Factor12.side.size; omega, Factor12.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor12 : FactorFits (hostPhotons 0) (.vertex true [1, 0, 0, 2, 1, 2] 5 0 1) 7
    [.photon 0, .photon 1, .photon 2] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor12 : Factor12.places.Perm
    (linesOf 1 (.vertex true [1, 0, 0, 2, 1, 2] 5 0 1)) := by
  decide +kernel

/-- The value of the run of `Factor12` as a factor of a term. -/
theorem value_factor12 (d : ℝ) : RunHasValue d Factor12.lay Factor12.target
    (baseExponents [0, 1, 2] [6, 5, 6, 7, 8, 8]) 2
    (factorLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 5 0 1)) := by
  have h := factor_run (matches_of (num := Factor12.num) (by decide +kernel) d) injective
      fits_factor12 lines_factor12 (ph := [0, 1, 2]) (bs := [6, 5, 6, 7, 8, 8]) (by decide +kernel)
      run_factor12
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [1, 0, 0, 2, 1, 2] 5 0 1) 7 /
      (4 * 2 ^ ([6, 5, 6, 7, 8, 8] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor13`. -/
theorem run_factor13 : FactorRun Factor13.gram Factor13.num Factor13.places [6, 5, 6, 6, 7, 6]
    Factor13.lay Factor13.target :=
  ⟨Factor13.side.fits, by have := Factor13.side.size; omega, Factor13.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor13 : FactorFits (hostPhotons 0) (.vertex true [1, 0, 0, 2, 2, 1] 3 1 0) 7
    [.photon 0, .photon 1, .photon 2] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor13 : Factor13.places.Perm
    (linesOf 1 (.vertex true [1, 0, 0, 2, 2, 1] 3 1 0)) := by
  decide +kernel

/-- The value of the run of `Factor13` as a factor of a term. -/
theorem value_factor13 (d : ℝ) : RunHasValue d Factor13.lay Factor13.target
    (baseExponents [0, 1, 2] [6, 5, 6, 6, 7, 6]) 2
    (factorLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 3 1 0)) := by
  have h := factor_run (matches_of (num := Factor13.num) (by decide +kernel) d) injective
      fits_factor13 lines_factor13 (ph := [0, 1, 2]) (bs := [6, 5, 6, 6, 7, 6]) (by decide +kernel)
      run_factor13
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [1, 0, 0, 2, 2, 1] 3 1 0) 7 /
      (4 * 2 ^ ([6, 5, 6, 6, 7, 6] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor14`. -/
theorem run_factor14 : FactorRun Factor14.gram Factor14.num Factor14.places [6, 5, 6, 6, 7, 8]
    Factor14.lay Factor14.target :=
  ⟨Factor14.side.fits, by have := Factor14.side.size; omega, Factor14.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor14 : FactorFits (hostPhotons 0) (.vertex true [1, 0, 0, 2, 1, 2] 3 1 0) 7
    [.photon 0, .photon 1, .photon 2] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor14 : Factor14.places.Perm
    (linesOf 1 (.vertex true [1, 0, 0, 2, 1, 2] 3 1 0)) := by
  decide +kernel

/-- The value of the run of `Factor14` as a factor of a term. -/
theorem value_factor14 (d : ℝ) : RunHasValue d Factor14.lay Factor14.target
    (baseExponents [0, 1, 2] [6, 5, 6, 6, 7, 8]) 2
    (factorLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 3 1 0)) := by
  have h := factor_run (matches_of (num := Factor14.num) (by decide +kernel) d) injective
      fits_factor14 lines_factor14 (ph := [0, 1, 2]) (bs := [6, 5, 6, 6, 7, 8]) (by decide +kernel)
      run_factor14
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [1, 0, 0, 2, 1, 2] 3 1 0) 7 /
      (4 * 2 ^ ([6, 5, 6, 6, 7, 8] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor15`. -/
theorem run_factor15 : FactorRun Factor15.gram Factor15.num Factor15.places [4, 5, 4, 4]
    Factor15.lay Factor15.target :=
  ⟨Factor15.side.fits, by have := Factor15.side.size; omega, Factor15.value_places⟩

/-- All words of the factor have 6 lines, and these are lines of the host. -/
theorem fits_factor15 : FactorFits (hostPhotons 0) (.vertex true [0, 1, 1, 0] 3 1 1) 6
    [.photon 0, .photon 1] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor15 : Factor15.places.Perm (linesOf 1 (.vertex true [0, 1, 1, 0] 3 1 1)) := by
  decide +kernel

/-- The value of the run of `Factor15` as a factor of a term. -/
theorem value_factor15 (d : ℝ) : RunHasValue d Factor15.lay Factor15.target
    (baseExponents [0, 1] [4, 5, 4, 4]) 4 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [0, 1, 1, 0] 3 1 1)) := by
  have h := factor_run (matches_of (num := Factor15.num) (by decide +kernel) d) injective
      fits_factor15 lines_factor15 (ph := [0, 1]) (bs := [4, 5, 4, 4]) (by decide +kernel)
      run_factor15
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 1, 1, 0] 3 1 1) 6 /
      (4 * 2 ^ ([4, 5, 4, 4] : List ℕ).length) : ℚ) = 4 by decide +kernel] at h

/-- The result of the run of `Factor17`. -/
theorem run_factor17 : FactorRun Factor17.gram Factor17.num Factor17.places [4, 5, 6, 6, 7, 6]
    Factor17.lay Factor17.target :=
  ⟨Factor17.side.fits, by have := Factor17.side.size; omega, Factor17.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor17 : FactorFits (hostPhotons 0) (.vertex true [0, 1, 0, 2, 2, 1] 3 1 0) 7
    [.photon 0, .photon 1, .photon 2] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor17 : Factor17.places.Perm
    (linesOf 1 (.vertex true [0, 1, 0, 2, 2, 1] 3 1 0)) := by
  decide +kernel

/-- The value of the run of `Factor17` as a factor of a term. -/
theorem value_factor17 (d : ℝ) : RunHasValue d Factor17.lay Factor17.target
    (baseExponents [0, 1, 2] [4, 5, 6, 6, 7, 6]) 2
    (factorLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 3 1 0)) := by
  have h := factor_run (matches_of (num := Factor17.num) (by decide +kernel) d) injective
      fits_factor17 lines_factor17 (ph := [0, 1, 2]) (bs := [4, 5, 6, 6, 7, 6]) (by decide +kernel)
      run_factor17
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 1, 0, 2, 2, 1] 3 1 0) 7 /
      (4 * 2 ^ ([4, 5, 6, 6, 7, 6] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor18`. -/
theorem run_factor18 : FactorRun Factor18.gram Factor18.num Factor18.places [4, 5, 6, 6, 7, 8]
    Factor18.lay Factor18.target :=
  ⟨Factor18.side.fits, by have := Factor18.side.size; omega, Factor18.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor18 : FactorFits (hostPhotons 0) (.vertex true [0, 1, 0, 2, 1, 2] 3 1 0) 7
    [.photon 0, .photon 1, .photon 2] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor18 : Factor18.places.Perm
    (linesOf 1 (.vertex true [0, 1, 0, 2, 1, 2] 3 1 0)) := by
  decide +kernel

/-- The value of the run of `Factor18` as a factor of a term. -/
theorem value_factor18 (d : ℝ) : RunHasValue d Factor18.lay Factor18.target
    (baseExponents [0, 1, 2] [4, 5, 6, 6, 7, 8]) 2
    (factorLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 3 1 0)) := by
  have h := factor_run (matches_of (num := Factor18.num) (by decide +kernel) d) injective
      fits_factor18 lines_factor18 (ph := [0, 1, 2]) (bs := [4, 5, 6, 6, 7, 8]) (by decide +kernel)
      run_factor18
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 1, 0, 2, 1, 2] 3 1 0) 7 /
      (4 * 2 ^ ([4, 5, 6, 6, 7, 8] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor19`. -/
theorem run_factor19 : FactorRun Factor19.gram Factor19.num Factor19.places [4, 5, 6, 6]
    Factor19.lay Factor19.target :=
  ⟨Factor19.side.fits, by have := Factor19.side.size; omega, Factor19.value_places⟩

/-- All words of the factor have 6 lines, and these are lines of the host. -/
theorem fits_factor19 : FactorFits (hostPhotons 0) (.vertex true [0, 1, 0, 1] 3 1 1) 6
    [.photon 0, .photon 1] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor19 : Factor19.places.Perm (linesOf 1 (.vertex true [0, 1, 0, 1] 3 1 1)) := by
  decide +kernel

/-- The value of the run of `Factor19` as a factor of a term. -/
theorem value_factor19 (d : ℝ) : RunHasValue d Factor19.lay Factor19.target
    (baseExponents [0, 1] [4, 5, 6, 6]) 4 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [0, 1, 0, 1] 3 1 1)) := by
  have h := factor_run (matches_of (num := Factor19.num) (by decide +kernel) d) injective
      fits_factor19 lines_factor19 (ph := [0, 1]) (bs := [4, 5, 6, 6]) (by decide +kernel)
      run_factor19
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 1, 0, 1] 3 1 1) 6 /
      (4 * 2 ^ ([4, 5, 6, 6] : List ℕ).length) : ℚ) = 4 by decide +kernel] at h

/-- The result of the run of `Factor20`. -/
theorem run_factor20 : FactorRun Factor20.gram Factor20.num Factor20.places [4, 5, 4, 4]
    Factor20.lay Factor20.target :=
  ⟨Factor20.side.fits, by have := Factor20.side.size; omega, Factor20.value_places⟩

/-- All words of the factor have 5 lines, and these are lines of the host. -/
theorem fits_factor20 : FactorFits (hostPhotons 0) (.vertex true [0, 1, 1, 0] 1 1 0) 5
    [.photon 0, .photon 1] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor20 : Factor20.places.Perm (linesOf 1 (.vertex true [0, 1, 1, 0] 1 1 0)) := by
  decide +kernel

/-- The value of the run of `Factor20` as a factor of a term. -/
theorem value_factor20 (d : ℝ) : RunHasValue d Factor20.lay Factor20.target
    (baseExponents [0, 1] [4, 5, 4, 4]) 2 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [0, 1, 1, 0] 1 1 0)) := by
  have h := factor_run (matches_of (num := Factor20.num) (by decide +kernel) d) injective
      fits_factor20 lines_factor20 (ph := [0, 1]) (bs := [4, 5, 4, 4]) (by decide +kernel)
      run_factor20
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 1, 1, 0] 1 1 0) 5 /
      (4 * 2 ^ ([4, 5, 4, 4] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor22`. -/
theorem run_factor22 : FactorRun Factor22.gram Factor22.num Factor22.places [6, 5, 4, 4]
    Factor22.lay Factor22.target :=
  ⟨Factor22.side.fits, by have := Factor22.side.size; omega, Factor22.value_places⟩

/-- All words of the factor have 5 lines, and these are lines of the host. -/
theorem fits_factor22 : FactorFits (hostPhotons 0) (.vertex true [0, 1, 0, 1] 1 1 0) 5
    [.photon 0, .photon 1] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor22 : Factor22.places.Perm (linesOf 1 (.vertex true [0, 1, 0, 1] 1 1 0)) := by
  decide +kernel

/-- The value of the run of `Factor22` as a factor of a term. -/
theorem value_factor22 (d : ℝ) : RunHasValue d Factor22.lay Factor22.target
    (baseExponents [0, 1] [6, 5, 4, 4]) 2 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [0, 1, 0, 1] 1 1 0)) := by
  have h := factor_run (matches_of (num := Factor22.num) (by decide +kernel) d) injective
      fits_factor22 lines_factor22 (ph := [0, 1]) (bs := [6, 5, 4, 4]) (by decide +kernel)
      run_factor22
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 1, 0, 1] 1 1 0) 5 /
      (4 * 2 ^ ([6, 5, 4, 4] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor24`. -/
theorem run_factor24 : FactorRun Factor24.gram Factor24.num Factor24.places [6, 7, 8] Factor24.lay
    Factor24.target :=
  ⟨Factor24.side.fits, by have := Factor24.side.size; omega, Factor24.value_places⟩

/-- All words of the factor have 3 lines, and these are lines of the host. -/
theorem fits_factor24 : FactorFits (hostPhotons 0) (.mass [1, 2, 1, 2] 0) 3
    [.photon 1, .photon 2] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor24 : Factor24.places.Perm (linesOf 1 (.mass [1, 2, 1, 2] 0)) := by
  decide +kernel

/-- The value of the run of `Factor24` as a factor of a term. -/
theorem value_factor24 (d : ℝ) : RunHasValue d Factor24.lay Factor24.target
    (baseExponents [1, 2] [6, 7, 8]) (1/4) (factorLabels (hostPhotons 0) (hostDots 0) d
    (.mass [1, 2, 1, 2] 0)) := by
  have h := factor_run (matches_of (num := Factor24.num) (by decide +kernel) d) injective
      fits_factor24 lines_factor24 (ph := [1, 2]) (bs := [6, 7, 8]) (by decide +kernel) run_factor24
  rwa [show (2 ^ ReadingFactor.twos (.mass [1, 2, 1, 2] 0) 3 /
      (4 * 2 ^ ([6, 7, 8] : List ℕ).length) : ℚ) = 1/4 by decide +kernel] at h

/-- The result of the run of `Factor26`. -/
theorem run_factor26 : FactorRun Factor26.gram Factor26.num Factor26.places [6, 7, 6] Factor26.lay
    Factor26.target :=
  ⟨Factor26.side.fits, by have := Factor26.side.size; omega, Factor26.value_places⟩

/-- All words of the factor have 3 lines, and these are lines of the host. -/
theorem fits_factor26 : FactorFits (hostPhotons 0) (.mass [1, 2, 2, 1] 0) 3
    [.photon 1, .photon 2] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor26 : Factor26.places.Perm (linesOf 1 (.mass [1, 2, 2, 1] 0)) := by
  decide +kernel

/-- The value of the run of `Factor26` as a factor of a term. -/
theorem value_factor26 (d : ℝ) : RunHasValue d Factor26.lay Factor26.target
    (baseExponents [1, 2] [6, 7, 6]) (1/4) (factorLabels (hostPhotons 0) (hostDots 0) d
    (.mass [1, 2, 2, 1] 0)) := by
  have h := factor_run (matches_of (num := Factor26.num) (by decide +kernel) d) injective
      fits_factor26 lines_factor26 (ph := [1, 2]) (bs := [6, 7, 6]) (by decide +kernel) run_factor26
  rwa [show (2 ^ ReadingFactor.twos (.mass [1, 2, 2, 1] 0) 3 /
      (4 * 2 ^ ([6, 7, 6] : List ℕ).length) : ℚ) = 1/4 by decide +kernel] at h

/-- The result of the run of `Factor30`. -/
theorem run_factor30 : FactorRun Factor30.gram Factor30.num Factor30.places [4, 5, 4, 4]
    Factor30.lay Factor30.target :=
  ⟨Factor30.side.fits, by have := Factor30.side.size; omega, Factor30.value_places⟩

/-- All words of the factor have 6 lines, and these are lines of the host. -/
theorem fits_factor30 : FactorFits (hostPhotons 0) (.vertex true [0, 1, 1, 0] 1 2 0) 6
    [.photon 0, .photon 1] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor30 : Factor30.places.Perm (linesOf 1 (.vertex true [0, 1, 1, 0] 1 2 0)) := by
  decide +kernel

/-- The value of the run of `Factor30` as a factor of a term. -/
theorem value_factor30 (d : ℝ) : RunHasValue d Factor30.lay Factor30.target
    (baseExponents [0, 1] [4, 5, 4, 4]) 4 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [0, 1, 1, 0] 1 2 0)) := by
  have h := factor_run (matches_of (num := Factor30.num) (by decide +kernel) d) injective
      fits_factor30 lines_factor30 (ph := [0, 1]) (bs := [4, 5, 4, 4]) (by decide +kernel)
      run_factor30
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 1, 1, 0] 1 2 0) 6 /
      (4 * 2 ^ ([4, 5, 4, 4] : List ℕ).length) : ℚ) = 4 by decide +kernel] at h

/-- The result of the run of `Factor31`. -/
theorem run_factor31 : FactorRun Factor31.gram Factor31.num Factor31.places [6, 5, 4, 4]
    Factor31.lay Factor31.target :=
  ⟨Factor31.side.fits, by have := Factor31.side.size; omega, Factor31.value_places⟩

/-- All words of the factor have 6 lines, and these are lines of the host. -/
theorem fits_factor31 : FactorFits (hostPhotons 0) (.vertex true [0, 1, 0, 1] 1 2 0) 6
    [.photon 0, .photon 1] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor31 : Factor31.places.Perm (linesOf 1 (.vertex true [0, 1, 0, 1] 1 2 0)) := by
  decide +kernel

/-- The value of the run of `Factor31` as a factor of a term. -/
theorem value_factor31 (d : ℝ) : RunHasValue d Factor31.lay Factor31.target
    (baseExponents [0, 1] [6, 5, 4, 4]) 4 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [0, 1, 0, 1] 1 2 0)) := by
  have h := factor_run (matches_of (num := Factor31.num) (by decide +kernel) d) injective
      fits_factor31 lines_factor31 (ph := [0, 1]) (bs := [6, 5, 4, 4]) (by decide +kernel)
      run_factor31
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 1, 0, 1] 1 2 0) 6 /
      (4 * 2 ^ ([6, 5, 4, 4] : List ℕ).length) : ℚ) = 4 by decide +kernel] at h

/-- The result of the run of `Factor32`. -/
theorem run_factor32 : FactorRun Factor32.gram Factor32.num Factor32.places [4, 4] Factor32.lay
    Factor32.target :=
  ⟨Factor32.side.fits, by have := Factor32.side.size; omega, Factor32.value_places⟩

/-- All words of the factor have 5 lines, and these are lines of the host. -/
theorem fits_factor32 : FactorFits (hostPhotons 0) (.vertex true [0, 0] 1 2 1) 5 [.photon 0] :=
    factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor32 : Factor32.places.Perm (linesOf 1 (.vertex true [0, 0] 1 2 1)) := by
  decide +kernel

/-- The value of the run of `Factor32` as a factor of a term. -/
theorem value_factor32 (d : ℝ) : RunHasValue d Factor32.lay Factor32.target
    (baseExponents [0] [4, 4]) 8 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [0, 0] 1 2 1)) := by
  have h := factor_run (matches_of (num := Factor32.num) (by decide +kernel) d) injective
      fits_factor32 lines_factor32 (ph := [0]) (bs := [4, 4]) (by decide +kernel) run_factor32
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 0] 1 2 1) 5 /
      (4 * 2 ^ ([4, 4] : List ℕ).length) : ℚ) = 8 by decide +kernel] at h

/-- The result of the run of `Factor33`. -/
theorem run_factor33 : FactorRun Factor33.gram Factor33.num Factor33.places [6, 7, 6, 5, 6, 6]
    Factor33.lay Factor33.target :=
  ⟨Factor33.side.fits, by have := Factor33.side.size; omega, Factor33.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor33 : FactorFits (hostPhotons 0) (.vertex true [1, 0, 0, 2, 2, 1] 1 1 0) 7
    [.photon 0, .photon 1, .photon 2] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor33 : Factor33.places.Perm
    (linesOf 1 (.vertex true [1, 0, 0, 2, 2, 1] 1 1 0)) := by
  decide +kernel

/-- The value of the run of `Factor33` as a factor of a term. -/
theorem value_factor33 (d : ℝ) : RunHasValue d Factor33.lay Factor33.target
    (baseExponents [0, 1, 2] [6, 7, 6, 5, 6, 6]) 2
    (factorLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 1 1 0)) := by
  have h := factor_run (matches_of (num := Factor33.num) (by decide +kernel) d) injective
      fits_factor33 lines_factor33 (ph := [0, 1, 2]) (bs := [6, 7, 6, 5, 6, 6]) (by decide +kernel)
      run_factor33
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [1, 0, 0, 2, 2, 1] 1 1 0) 7 /
      (4 * 2 ^ ([6, 7, 6, 5, 6, 6] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor36`. -/
theorem run_factor36 : FactorRun Factor36.gram Factor36.num Factor36.places [8, 7, 6, 5, 6, 6]
    Factor36.lay Factor36.target :=
  ⟨Factor36.side.fits, by have := Factor36.side.size; omega, Factor36.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor36 : FactorFits (hostPhotons 0) (.vertex true [1, 0, 0, 2, 1, 2] 1 1 0) 7
    [.photon 0, .photon 1, .photon 2] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor36 : Factor36.places.Perm
    (linesOf 1 (.vertex true [1, 0, 0, 2, 1, 2] 1 1 0)) := by
  decide +kernel

/-- The value of the run of `Factor36` as a factor of a term. -/
theorem value_factor36 (d : ℝ) : RunHasValue d Factor36.lay Factor36.target
    (baseExponents [0, 1, 2] [8, 7, 6, 5, 6, 6]) 2
    (factorLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 1 1 0)) := by
  have h := factor_run (matches_of (num := Factor36.num) (by decide +kernel) d) injective
      fits_factor36 lines_factor36 (ph := [0, 1, 2]) (bs := [8, 7, 6, 5, 6, 6]) (by decide +kernel)
      run_factor36
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [1, 0, 0, 2, 1, 2] 1 1 0) 7 /
      (4 * 2 ^ ([8, 7, 6, 5, 6, 6] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor41`. -/
theorem run_factor41 : FactorRun Factor41.gram Factor41.num Factor41.places [8, 7, 6, 5, 4, 4]
    Factor41.lay Factor41.target :=
  ⟨Factor41.side.fits, by have := Factor41.side.size; omega, Factor41.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor41 : FactorFits (hostPhotons 0) (.vertex true [0, 1, 0, 2, 1, 2] 1 1 0) 7
    [.photon 0, .photon 1, .photon 2] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor41 : Factor41.places.Perm
    (linesOf 1 (.vertex true [0, 1, 0, 2, 1, 2] 1 1 0)) := by
  decide +kernel

/-- The value of the run of `Factor41` as a factor of a term. -/
theorem value_factor41 (d : ℝ) : RunHasValue d Factor41.lay Factor41.target
    (baseExponents [0, 1, 2] [8, 7, 6, 5, 4, 4]) 2
    (factorLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 1 1 0)) := by
  have h := factor_run (matches_of (num := Factor41.num) (by decide +kernel) d) injective
      fits_factor41 lines_factor41 (ph := [0, 1, 2]) (bs := [8, 7, 6, 5, 4, 4]) (by decide +kernel)
      run_factor41
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 1, 0, 2, 1, 2] 1 1 0) 7 /
      (4 * 2 ^ ([8, 7, 6, 5, 4, 4] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor42`. -/
theorem run_factor42 : FactorRun Factor42.gram Factor42.num Factor42.places [6, 7, 6, 5, 4, 4]
    Factor42.lay Factor42.target :=
  ⟨Factor42.side.fits, by have := Factor42.side.size; omega, Factor42.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor42 : FactorFits (hostPhotons 0) (.vertex true [0, 1, 0, 2, 2, 1] 1 1 0) 7
    [.photon 0, .photon 1, .photon 2] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor42 : Factor42.places.Perm
    (linesOf 1 (.vertex true [0, 1, 0, 2, 2, 1] 1 1 0)) := by
  decide +kernel

/-- The value of the run of `Factor42` as a factor of a term. -/
theorem value_factor42 (d : ℝ) : RunHasValue d Factor42.lay Factor42.target
    (baseExponents [0, 1, 2] [6, 7, 6, 5, 4, 4]) 2
    (factorLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 1 1 0)) := by
  have h := factor_run (matches_of (num := Factor42.num) (by decide +kernel) d) injective
      fits_factor42 lines_factor42 (ph := [0, 1, 2]) (bs := [6, 7, 6, 5, 4, 4]) (by decide +kernel)
      run_factor42
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 1, 0, 2, 2, 1] 1 1 0) 7 /
      (4 * 2 ^ ([6, 7, 6, 5, 4, 4] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor43`. -/
theorem run_factor43 : FactorRun Factor43.gram Factor43.num Factor43.places [6, 5, 6, 6, 7, 6]
    Factor43.lay Factor43.target :=
  ⟨Factor43.side.fits, by have := Factor43.side.size; omega, Factor43.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor43 : FactorFits (hostPhotons 0) (.vertex true [1, 0, 0, 2, 2, 1] 3 0 1) 7
    [.photon 0, .photon 1, .photon 2] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor43 : Factor43.places.Perm
    (linesOf 1 (.vertex true [1, 0, 0, 2, 2, 1] 3 0 1)) := by
  decide +kernel

/-- The value of the run of `Factor43` as a factor of a term. -/
theorem value_factor43 (d : ℝ) : RunHasValue d Factor43.lay Factor43.target
    (baseExponents [0, 1, 2] [6, 5, 6, 6, 7, 6]) 2
    (factorLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 3 0 1)) := by
  have h := factor_run (matches_of (num := Factor43.num) (by decide +kernel) d) injective
      fits_factor43 lines_factor43 (ph := [0, 1, 2]) (bs := [6, 5, 6, 6, 7, 6]) (by decide +kernel)
      run_factor43
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [1, 0, 0, 2, 2, 1] 3 0 1) 7 /
      (4 * 2 ^ ([6, 5, 6, 6, 7, 6] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor44`. -/
theorem run_factor44 : FactorRun Factor44.gram Factor44.num Factor44.places [4, 5, 6, 6, 7, 6]
    Factor44.lay Factor44.target :=
  ⟨Factor44.side.fits, by have := Factor44.side.size; omega, Factor44.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor44 : FactorFits (hostPhotons 0) (.vertex true [0, 1, 0, 2, 2, 1] 3 0 1) 7
    [.photon 0, .photon 1, .photon 2] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor44 : Factor44.places.Perm
    (linesOf 1 (.vertex true [0, 1, 0, 2, 2, 1] 3 0 1)) := by
  decide +kernel

/-- The value of the run of `Factor44` as a factor of a term. -/
theorem value_factor44 (d : ℝ) : RunHasValue d Factor44.lay Factor44.target
    (baseExponents [0, 1, 2] [4, 5, 6, 6, 7, 6]) 2
    (factorLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 3 0 1)) := by
  have h := factor_run (matches_of (num := Factor44.num) (by decide +kernel) d) injective
      fits_factor44 lines_factor44 (ph := [0, 1, 2]) (bs := [4, 5, 6, 6, 7, 6]) (by decide +kernel)
      run_factor44
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 1, 0, 2, 2, 1] 3 0 1) 7 /
      (4 * 2 ^ ([4, 5, 6, 6, 7, 6] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor45`. -/
theorem run_factor45 : FactorRun Factor45.gram Factor45.num Factor45.places [4, 5, 4, 4]
    Factor45.lay Factor45.target :=
  ⟨Factor45.side.fits, by have := Factor45.side.size; omega, Factor45.value_places⟩

/-- All words of the factor have 6 lines, and these are lines of the host. -/
theorem fits_factor45 : FactorFits (hostPhotons 0) (.vertex true [0, 1, 1, 0] 1 1 1) 6
    [.photon 0, .photon 1] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor45 : Factor45.places.Perm (linesOf 1 (.vertex true [0, 1, 1, 0] 1 1 1)) := by
  decide +kernel

/-- The value of the run of `Factor45` as a factor of a term. -/
theorem value_factor45 (d : ℝ) : RunHasValue d Factor45.lay Factor45.target
    (baseExponents [0, 1] [4, 5, 4, 4]) 4 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [0, 1, 1, 0] 1 1 1)) := by
  have h := factor_run (matches_of (num := Factor45.num) (by decide +kernel) d) injective
      fits_factor45 lines_factor45 (ph := [0, 1]) (bs := [4, 5, 4, 4]) (by decide +kernel)
      run_factor45
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 1, 1, 0] 1 1 1) 6 /
      (4 * 2 ^ ([4, 5, 4, 4] : List ℕ).length) : ℚ) = 4 by decide +kernel] at h

/-- The result of the run of `Factor46`. -/
theorem run_factor46 : FactorRun Factor46.gram Factor46.num Factor46.places [6, 5, 6, 6, 7, 8]
    Factor46.lay Factor46.target :=
  ⟨Factor46.side.fits, by have := Factor46.side.size; omega, Factor46.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor46 : FactorFits (hostPhotons 0) (.vertex true [1, 0, 0, 2, 1, 2] 3 0 1) 7
    [.photon 0, .photon 1, .photon 2] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor46 : Factor46.places.Perm
    (linesOf 1 (.vertex true [1, 0, 0, 2, 1, 2] 3 0 1)) := by
  decide +kernel

/-- The value of the run of `Factor46` as a factor of a term. -/
theorem value_factor46 (d : ℝ) : RunHasValue d Factor46.lay Factor46.target
    (baseExponents [0, 1, 2] [6, 5, 6, 6, 7, 8]) 2
    (factorLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 3 0 1)) := by
  have h := factor_run (matches_of (num := Factor46.num) (by decide +kernel) d) injective
      fits_factor46 lines_factor46 (ph := [0, 1, 2]) (bs := [6, 5, 6, 6, 7, 8]) (by decide +kernel)
      run_factor46
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [1, 0, 0, 2, 1, 2] 3 0 1) 7 /
      (4 * 2 ^ ([6, 5, 6, 6, 7, 8] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor47`. -/
theorem run_factor47 : FactorRun Factor47.gram Factor47.num Factor47.places [4, 5, 6, 6, 7, 8]
    Factor47.lay Factor47.target :=
  ⟨Factor47.side.fits, by have := Factor47.side.size; omega, Factor47.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor47 : FactorFits (hostPhotons 0) (.vertex true [0, 1, 0, 2, 1, 2] 3 0 1) 7
    [.photon 0, .photon 1, .photon 2] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor47 : Factor47.places.Perm
    (linesOf 1 (.vertex true [0, 1, 0, 2, 1, 2] 3 0 1)) := by
  decide +kernel

/-- The value of the run of `Factor47` as a factor of a term. -/
theorem value_factor47 (d : ℝ) : RunHasValue d Factor47.lay Factor47.target
    (baseExponents [0, 1, 2] [4, 5, 6, 6, 7, 8]) 2
    (factorLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 3 0 1)) := by
  have h := factor_run (matches_of (num := Factor47.num) (by decide +kernel) d) injective
      fits_factor47 lines_factor47 (ph := [0, 1, 2]) (bs := [4, 5, 6, 6, 7, 8]) (by decide +kernel)
      run_factor47
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 1, 0, 2, 1, 2] 3 0 1) 7 /
      (4 * 2 ^ ([4, 5, 6, 6, 7, 8] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor48`. -/
theorem run_factor48 : FactorRun Factor48.gram Factor48.num Factor48.places [6, 5, 4, 4]
    Factor48.lay Factor48.target :=
  ⟨Factor48.side.fits, by have := Factor48.side.size; omega, Factor48.value_places⟩

/-- All words of the factor have 6 lines, and these are lines of the host. -/
theorem fits_factor48 : FactorFits (hostPhotons 0) (.vertex true [0, 1, 0, 1] 1 1 1) 6
    [.photon 0, .photon 1] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor48 : Factor48.places.Perm (linesOf 1 (.vertex true [0, 1, 0, 1] 1 1 1)) := by
  decide +kernel

/-- The value of the run of `Factor48` as a factor of a term. -/
theorem value_factor48 (d : ℝ) : RunHasValue d Factor48.lay Factor48.target
    (baseExponents [0, 1] [6, 5, 4, 4]) 4 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [0, 1, 0, 1] 1 1 1)) := by
  have h := factor_run (matches_of (num := Factor48.num) (by decide +kernel) d) injective
      fits_factor48 lines_factor48 (ph := [0, 1]) (bs := [6, 5, 4, 4]) (by decide +kernel)
      run_factor48
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 1, 0, 1] 1 1 1) 6 /
      (4 * 2 ^ ([6, 5, 4, 4] : List ℕ).length) : ℚ) = 4 by decide +kernel] at h

/-- The result of the run of `Factor49`. -/
theorem run_factor49 : FactorRun Factor49.gram Factor49.num Factor49.places [4, 5, 4, 4]
    Factor49.lay Factor49.target :=
  ⟨Factor49.side.fits, by have := Factor49.side.size; omega, Factor49.value_places⟩

/-- All words of the factor have 5 lines, and these are lines of the host. -/
theorem fits_factor49 : FactorFits (hostPhotons 0) (.vertex true [0, 1, 1, 0] 3 0 1) 5
    [.photon 0, .photon 1] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor49 : Factor49.places.Perm (linesOf 1 (.vertex true [0, 1, 1, 0] 3 0 1)) := by
  decide +kernel

/-- The value of the run of `Factor49` as a factor of a term. -/
theorem value_factor49 (d : ℝ) : RunHasValue d Factor49.lay Factor49.target
    (baseExponents [0, 1] [4, 5, 4, 4]) 2 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [0, 1, 1, 0] 3 0 1)) := by
  have h := factor_run (matches_of (num := Factor49.num) (by decide +kernel) d) injective
      fits_factor49 lines_factor49 (ph := [0, 1]) (bs := [4, 5, 4, 4]) (by decide +kernel)
      run_factor49
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 1, 1, 0] 3 0 1) 5 /
      (4 * 2 ^ ([4, 5, 4, 4] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor50`. -/
theorem run_factor50 : FactorRun Factor50.gram Factor50.num Factor50.places [4, 5, 6, 6]
    Factor50.lay Factor50.target :=
  ⟨Factor50.side.fits, by have := Factor50.side.size; omega, Factor50.value_places⟩

/-- All words of the factor have 5 lines, and these are lines of the host. -/
theorem fits_factor50 : FactorFits (hostPhotons 0) (.vertex true [0, 1, 0, 1] 3 0 1) 5
    [.photon 0, .photon 1] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor50 : Factor50.places.Perm (linesOf 1 (.vertex true [0, 1, 0, 1] 3 0 1)) := by
  decide +kernel

/-- The value of the run of `Factor50` as a factor of a term. -/
theorem value_factor50 (d : ℝ) : RunHasValue d Factor50.lay Factor50.target
    (baseExponents [0, 1] [4, 5, 6, 6]) 2 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [0, 1, 0, 1] 3 0 1)) := by
  have h := factor_run (matches_of (num := Factor50.num) (by decide +kernel) d) injective
      fits_factor50 lines_factor50 (ph := [0, 1]) (bs := [4, 5, 6, 6]) (by decide +kernel)
      run_factor50
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 1, 0, 1] 3 0 1) 5 /
      (4 * 2 ^ ([4, 5, 6, 6] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor51`. -/
theorem run_factor51 : FactorRun Factor51.gram Factor51.num Factor51.places [4, 5, 4, 4]
    Factor51.lay Factor51.target :=
  ⟨Factor51.side.fits, by have := Factor51.side.size; omega, Factor51.value_places⟩

/-- All words of the factor have 6 lines, and these are lines of the host. -/
theorem fits_factor51 : FactorFits (hostPhotons 0) (.vertex true [0, 1, 1, 0] 3 0 2) 6
    [.photon 0, .photon 1] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor51 : Factor51.places.Perm (linesOf 1 (.vertex true [0, 1, 1, 0] 3 0 2)) := by
  decide +kernel

/-- The value of the run of `Factor51` as a factor of a term. -/
theorem value_factor51 (d : ℝ) : RunHasValue d Factor51.lay Factor51.target
    (baseExponents [0, 1] [4, 5, 4, 4]) 4 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [0, 1, 1, 0] 3 0 2)) := by
  have h := factor_run (matches_of (num := Factor51.num) (by decide +kernel) d) injective
      fits_factor51 lines_factor51 (ph := [0, 1]) (bs := [4, 5, 4, 4]) (by decide +kernel)
      run_factor51
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 1, 1, 0] 3 0 2) 6 /
      (4 * 2 ^ ([4, 5, 4, 4] : List ℕ).length) : ℚ) = 4 by decide +kernel] at h

/-- The result of the run of `Factor52`. -/
theorem run_factor52 : FactorRun Factor52.gram Factor52.num Factor52.places [4, 5, 6, 6]
    Factor52.lay Factor52.target :=
  ⟨Factor52.side.fits, by have := Factor52.side.size; omega, Factor52.value_places⟩

/-- All words of the factor have 6 lines, and these are lines of the host. -/
theorem fits_factor52 : FactorFits (hostPhotons 0) (.vertex true [0, 1, 0, 1] 3 0 2) 6
    [.photon 0, .photon 1] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor52 : Factor52.places.Perm (linesOf 1 (.vertex true [0, 1, 0, 1] 3 0 2)) := by
  decide +kernel

/-- The value of the run of `Factor52` as a factor of a term. -/
theorem value_factor52 (d : ℝ) : RunHasValue d Factor52.lay Factor52.target
    (baseExponents [0, 1] [4, 5, 6, 6]) 4 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [0, 1, 0, 1] 3 0 2)) := by
  have h := factor_run (matches_of (num := Factor52.num) (by decide +kernel) d) injective
      fits_factor52 lines_factor52 (ph := [0, 1]) (bs := [4, 5, 6, 6]) (by decide +kernel)
      run_factor52
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 1, 0, 1] 3 0 2) 6 /
      (4 * 2 ^ ([4, 5, 6, 6] : List ℕ).length) : ℚ) = 4 by decide +kernel] at h

/-- The result of the run of `Factor53`. -/
theorem run_factor53 : FactorRun Factor53.gram Factor53.num Factor53.places [4, 4] Factor53.lay
    Factor53.target :=
  ⟨Factor53.side.fits, by have := Factor53.side.size; omega, Factor53.value_places⟩

/-- All words of the factor have 5 lines, and these are lines of the host. -/
theorem fits_factor53 : FactorFits (hostPhotons 0) (.vertex true [0, 0] 1 1 2) 5 [.photon 0] :=
    factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor53 : Factor53.places.Perm (linesOf 1 (.vertex true [0, 0] 1 1 2)) := by
  decide +kernel

/-- The value of the run of `Factor53` as a factor of a term. -/
theorem value_factor53 (d : ℝ) : RunHasValue d Factor53.lay Factor53.target
    (baseExponents [0] [4, 4]) 8 (factorLabels (hostPhotons 0) (hostDots 0) d
    (.vertex true [0, 0] 1 1 2)) := by
  have h := factor_run (matches_of (num := Factor53.num) (by decide +kernel) d) injective
      fits_factor53 lines_factor53 (ph := [0]) (bs := [4, 4]) (by decide +kernel) run_factor53
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [0, 0] 1 1 2) 5 /
      (4 * 2 ^ ([4, 4] : List ℕ).length) : ℚ) = 8 by decide +kernel] at h

/-! ### The whole words -/

/-- The result of the run of `ABACBDDC`. -/
theorem run_ABACBDDC : WordRun ABACBDDC.gram ABACBDDC.num ABACBDDC.places [4, 5, 6, 7, 8, 9, 8]
    ABACBDDC.lay ABACBDDC.target :=
  ⟨ABACBDDC.side.fits, by have := ABACBDDC.side.size; omega, ABACBDDC.reading_places⟩

/-- All words of the terms have eight lines, and these are lines of the host. -/
theorem fits_ABACBDDC : ∀ k ∈ ([(2, [0, 1, 0, 2, 1, 3, 3, 2], 3),
    (2, [0, 1, 0, 2, 1, 3, 3, 2], 5)] : List (ℤ × List Photon × ℕ)), FactorFits (hostPhotons 0)
    (.vertex true k.2.1 k.2.2 0 0) 8 [.photon 0, .photon 1, .photon 2, .photon 3] :=
    fun k hk => factorFits_of_test (List.all_eq_true.1
    (show ([(2, [0, 1, 0, 2, 1, 3, 3, 2], 3), (2, [0, 1, 0, 2, 1, 3, 3, 2], 5)] : List
    (ℤ × List Photon × ℕ)).all (fun k => factorTest (hostPhotons 0) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3]) = true by decide +kernel) k hk)

/-- The lines of the run are the words of the terms. -/
theorem lines_ABACBDDC : ABACBDDC.places.Perm
    (([(2, [0, 1, 0, 2, 1, 3, 3, 2], 3), (2, [0, 1, 0, 2, 1, 3, 3, 2], 5)] : List
    (ℤ × List Photon × ℕ)).flatMap fun k => linesOf k.1 (.vertex true k.2.1 k.2.2 0 0)) := by
  decide +kernel

/-- The run and the host have the same numbers of the lines. -/
theorem agree_ABACBDDC : (ABACBDDC.places.all fun y => agree ABACBDDC.num num y.2) = true := by
  decide +kernel

/-- The value of the run of `ABACBDDC` as a sum of terms. -/
theorem value_ABACBDDC (d : ℝ) : RunHasValue d ABACBDDC.lay ABACBDDC.target
    (baseExponents [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 8]) 2
    (([(2, [.vertex true [0, 1, 0, 2, 1, 3, 3, 2] 3 0 0]),
    (2, [.vertex true [0, 1, 0, 2, 1, 3, 3, 2] 5 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := words_run (matches_num d) injective fits_ABACBDDC lines_ABACBDDC agree_ABACBDDC
      (ph := [0, 1, 2, 3]) (bs := [4, 5, 6, 7, 8, 9, 8]) (by decide +kernel) run_ABACBDDC
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([4, 5, 6, 7, 8, 9, 8] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The result of the run of `ABBCADDC`. -/
theorem run_ABBCADDC : WordRun ABBCADDC.gram ABBCADDC.num ABBCADDC.places [6, 5, 6, 7, 8, 9, 8]
    ABBCADDC.lay ABBCADDC.target :=
  ⟨ABBCADDC.side.fits, by have := ABBCADDC.side.size; omega, ABBCADDC.reading_places⟩

/-- All words of the terms have eight lines, and these are lines of the host. -/
theorem fits_ABBCADDC : ∀ k ∈ ([(2, [1, 0, 0, 2, 1, 3, 3, 2], 3)] : List (ℤ × List Photon × ℕ)),
    FactorFits (hostPhotons 0) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3] :=
    fun k hk => factorFits_of_test (List.all_eq_true.1
    (show ([(2, [1, 0, 0, 2, 1, 3, 3, 2], 3)] : List (ℤ × List Photon × ℕ)).all
    (fun k => factorTest (hostPhotons 0) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3]) = true by decide +kernel) k hk)

/-- The lines of the run are the words of the terms. -/
theorem lines_ABBCADDC : ABBCADDC.places.Perm
    (([(2, [1, 0, 0, 2, 1, 3, 3, 2], 3)] : List (ℤ × List Photon × ℕ)).flatMap fun k => linesOf k.1
    (.vertex true k.2.1 k.2.2 0 0)) := by
  decide +kernel

/-- The run and the host have the same numbers of the lines. -/
theorem agree_ABBCADDC : (ABBCADDC.places.all fun y => agree ABBCADDC.num num y.2) = true := by
  decide +kernel

/-- The value of the run of `ABBCADDC` as a sum of terms. -/
theorem value_ABBCADDC (d : ℝ) : RunHasValue d ABBCADDC.lay ABBCADDC.target
    (baseExponents [0, 1, 2, 3] [6, 5, 6, 7, 8, 9, 8]) 2
    (([(2, [.vertex true [1, 0, 0, 2, 1, 3, 3, 2] 3 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 0) (hostDots 0) d)).sum := by
  have h := words_run (matches_num d) injective fits_ABBCADDC lines_ABBCADDC agree_ABBCADDC
      (ph := [0, 1, 2, 3]) (bs := [6, 5, 6, 7, 8, 9, 8]) (by decide +kernel) run_ABBCADDC
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([6, 5, 6, 7, 8, 9, 8] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-! ### The words in parts -/

/-- The result of the run of `ABACBDCDPart1`. -/
theorem run_ABACBDCDPart1 : PartRun ABACBDCDPart1.gram ABACBDCDPart1.num 2 ABACBDCDPart1.line
    (true, [0, 1, 2, 3]) [4, 5, 6, 7, 8, 9, 10] ABACBDCDPart1.lay ABACBDCDPart1.target :=
  ⟨ABACBDCDPart1.side.fits, by have := ABACBDCDPart1.side.size; omega, ABACBDCDPart1.part_value⟩

/-- The value of the run of `ABACBDCDPart1` as a part of a term. -/
theorem value_ABACBDCDPart1 (d : ℝ) : RunHasValue d ABACBDCDPart1.lay ABACBDCDPart1.target
    (baseExponents [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10]) 2
    (partLabels d ABACBDCDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACBDCDPart1.line (true, [0, 1, 2, 3])) := by
  have h := part_run (d := d) (n := 8) (v₀ := [.photon 0, .photon 1, .photon 2, .photon 3])
      (ph := [0, 1, 2, 3]) (bs := [4, 5, 6, 7, 8, 9, 10]) (by decide +kernel)
      (run_ABACBDCDPart1.num (num := num) (by decide +kernel) (by decide +kernel))
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([4, 5, 6, 7, 8, 9, 10] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The result of the run of `ABACBDCDPart2`. -/
theorem run_ABACBDCDPart2 : PartRun ABACBDCDPart2.gram ABACBDCDPart2.num 2 ABACBDCDPart2.line
    (false, [4, 5, 6, 7]) [4, 5, 6, 7, 8, 9, 10] ABACBDCDPart2.lay ABACBDCDPart2.target :=
  ⟨ABACBDCDPart2.side.fits, by have := ABACBDCDPart2.side.size; omega, ABACBDCDPart2.part_value⟩

/-- The value of the run of `ABACBDCDPart2` as a part of a term. -/
theorem value_ABACBDCDPart2 (d : ℝ) : RunHasValue d ABACBDCDPart2.lay ABACBDCDPart2.target
    (baseExponents [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10]) 2
    (partLabels d ABACBDCDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACBDCDPart1.line (false, [4, 5, 6, 7])) := by
  have h := part_run (d := d) (n := 8) (v₀ := [.photon 0, .photon 1, .photon 2, .photon 3])
      (ph := [0, 1, 2, 3]) (bs := [4, 5, 6, 7, 8, 9, 10]) (by decide +kernel)
      (run_ABACBDCDPart2.num (num := num) (by decide +kernel) (by decide +kernel))
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([4, 5, 6, 7, 8, 9, 10] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The parts of the word `ABACBDCD` add up to its term. -/
theorem sum_parts_ABACBDCD (d : ℝ) :
    (([(true, [0, 1, 2, 3]), (false, [4, 5, 6, 7])] : List (Bool × List ℕ)).map
    (partLabels d ABACBDCDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACBDCDPart1.line)).sum = termLabels (hostPhotons 0) (hostDots 0) d
    (2, [.vertex true [0, 1, 0, 2, 1, 3, 2, 3] 3 0 0]) :=
  parts_sum (matches_num d) injective (factorFits_of_test (by decide +kernel)) (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.GroupV.SetThree.Traces.Host0

end
