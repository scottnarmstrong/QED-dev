/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.Join
public import QED.FourLoop.GroupV.SetThree.Traces.Factors01
public import QED.FourLoop.GroupV.SetThree.Traces.Factors04
public import QED.FourLoop.GroupV.SetThree.Traces.Factors11
public import QED.FourLoop.GroupV.SetThree.Traces.Factors14
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDBCDPart1
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDBCDPart2
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDBCDPart3
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDBCDPart4
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDBCDPart5
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDDCB
public import QED.FourLoop.GroupV.SetThree.Traces.WordABBCDDCA
public import QED.FourLoop.GroupV.SetThree.Traces.WordABCABDDCPart1
public import QED.FourLoop.GroupV.SetThree.Traces.WordABCABDDCPart2

/-!
# The runs for the host 1 of set 3

The terms of set 3 on the host 1 come from 14 runs of the kernel: 5 factors, 2 whole words and 7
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

namespace QED.FourLoop.GroupV.SetThree.Traces.Host1

/-! ### The host -/

/-- The scalar products of the momenta on the host 1, as linear forms in half the labels. -/
def gram : Gram := gramOf [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (7, -1)],
   [(3, 1), (10, -1), (11, 1), (13, 1)],
   [(4, 1), (11, -1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (7, 1)],
   [(12, -1)],
   [(14, -1)]],
  [[(2, 1), (7, -1)],
   [(5, 1), (6, -1), (7, 1)],
   [(2, -2)],
   [(7, 1), (8, -1), (10, 1), (11, -1), (13, -1)],
   [(8, 1), (9, -1), (11, 1), (13, 1)]],
  [[(3, 1), (10, -1), (11, 1), (13, 1)],
   [(12, -1)],
   [(7, 1), (8, -1), (10, 1), (11, -1), (13, -1)],
   [(3, -2)],
   [(13, -1)]],
  [[(4, 1), (11, -1)],
   [(14, -1)],
   [(8, 1), (9, -1), (11, 1), (13, 1)],
   [(13, -1)],
   [(4, -2)]]]

/-- The scalar products are those of the stored host. -/
theorem rowOk_gram : rowOk gram (prob.sec 1) (scal 1) 14 = true := by decide +kernel

/-- The numbers of the lines. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([([(0, 1), (1, 1)], 4),
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (2, 1)], 6),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (2, 1), (3, 1), (4, 1)], 8),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (4, 1)], 10)].lookup v).getD 0

/-- The conditions on the scalar products and on the numbers of the lines. -/
theorem matches_of {num : List (ℕ × ℤ) → ℕ}
    (h : ∀ j : Fin 7, num ((0, 1) :: ((List.range 4).filter fun i =>
      ∃ h : i < 4, (⟨i, h⟩ : Photon) ∈ hostPhotons 1 j).map fun i => (i + 1, 1)) = 4 + j.val)
    (d : ℝ) : Matches (hostPhotons 1) (hostDots 1) (dataAt (scalar d) runUnits gram) num d :=
  matches_of_test (by decide +kernel) rowOk_gram (gramOf_zero (by decide) (by decide)) h d

/-- The conditions `Matches` for the numbers `num`. -/
theorem matches_num (d : ℝ) :
    Matches (hostPhotons 1) (hostDots 1) (dataAt (scalar d) runUnits gram) num d :=
  matches_of (by decide +kernel) d

/-- Different lines of the host have different photons. -/
theorem injective : Function.Injective (hostPhotons 1) := (hostPhotons_spec 1).1

/-! ### The factors -/

/-- The result of the run of `Factor05`. -/
theorem run_factor05 : FactorRun Factor05.gram Factor05.num Factor05.places [4] Factor05.lay
    Factor05.target :=
  ⟨Factor05.side.fits, by have := Factor05.side.size; omega, Factor05.value_places⟩

/-- All words of the factor have 1 line, and these are lines of the host. -/
theorem fits_factor05 : FactorFits (hostPhotons 1) (.mass [0, 0] 0) 1 [.photon 0] :=
    factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor05 : Factor05.places.Perm (linesOf 1 (.mass [0, 0] 0)) := by decide +kernel

/-- The value of the run of `Factor05` as a factor of a term. -/
theorem value_factor05 (d : ℝ) : RunHasValue d Factor05.lay Factor05.target (baseExponents [0] [4])
    (1/4) (factorLabels (hostPhotons 1) (hostDots 1) d (.mass [0, 0] 0)) := by
  have h := factor_run (matches_of (num := Factor05.num) (by decide +kernel) d) injective
      fits_factor05 lines_factor05 (ph := [0]) (bs := [4]) (by decide +kernel) run_factor05
  rwa [show (2 ^ ReadingFactor.twos (.mass [0, 0] 0) 1 / (4 * 2 ^ ([4] : List ℕ).length) : ℚ) =
      1/4 by decide +kernel] at h

/-- The result of the run of `Factor04`. -/
theorem run_factor04 : FactorRun Factor04.gram Factor04.num Factor04.places [6, 7, 8, 7, 6, 6]
    Factor04.lay Factor04.target :=
  ⟨Factor04.side.fits, by have := Factor04.side.size; omega, Factor04.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor04 : FactorFits (hostPhotons 1) (.vertex true [1, 2, 3, 3, 2, 1] 5 0 1) 7
    [.photon 1, .photon 2, .photon 3] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor04 : Factor04.places.Perm
    (linesOf 1 (.vertex true [1, 2, 3, 3, 2, 1] 5 0 1)) := by
  decide +kernel

/-- The value of the run of `Factor04` as a factor of a term. -/
theorem value_factor04 (d : ℝ) : RunHasValue d Factor04.lay Factor04.target
    (baseExponents [1, 2, 3] [6, 7, 8, 7, 6, 6]) 2
    (factorLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 5 0 1)) := by
  have h := factor_run (matches_of (num := Factor04.num) (by decide +kernel) d) injective
      fits_factor04 lines_factor04 (ph := [1, 2, 3]) (bs := [6, 7, 8, 7, 6, 6]) (by decide +kernel)
      run_factor04
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [1, 2, 3, 3, 2, 1] 5 0 1) 7 /
      (4 * 2 ^ ([6, 7, 8, 7, 6, 6] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor09`. -/
theorem run_factor09 : FactorRun Factor09.gram Factor09.num Factor09.places [6, 7, 8, 9, 10, 10]
    Factor09.lay Factor09.target :=
  ⟨Factor09.side.fits, by have := Factor09.side.size; omega, Factor09.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor09 : FactorFits (hostPhotons 1) (.vertex true [1, 2, 3, 1, 2, 3] 5 0 1) 7
    [.photon 1, .photon 2, .photon 3] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor09 : Factor09.places.Perm
    (linesOf 1 (.vertex true [1, 2, 3, 1, 2, 3] 5 0 1)) := by
  decide +kernel

/-- The value of the run of `Factor09` as a factor of a term. -/
theorem value_factor09 (d : ℝ) : RunHasValue d Factor09.lay Factor09.target
    (baseExponents [1, 2, 3] [6, 7, 8, 9, 10, 10]) 2
    (factorLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 5 0 1)) := by
  have h := factor_run (matches_of (num := Factor09.num) (by decide +kernel) d) injective
      fits_factor09 lines_factor09 (ph := [1, 2, 3]) (bs := [6, 7, 8, 9, 10, 10])
      (by decide +kernel) run_factor09
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [1, 2, 3, 1, 2, 3] 5 0 1) 7 /
      (4 * 2 ^ ([6, 7, 8, 9, 10, 10] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor35`. -/
theorem run_factor35 : FactorRun Factor35.gram Factor35.num Factor35.places [6, 7, 8, 7, 6, 6]
    Factor35.lay Factor35.target :=
  ⟨Factor35.side.fits, by have := Factor35.side.size; omega, Factor35.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor35 : FactorFits (hostPhotons 1) (.vertex true [1, 2, 3, 3, 2, 1] 1 1 0) 7
    [.photon 1, .photon 2, .photon 3] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor35 : Factor35.places.Perm
    (linesOf 1 (.vertex true [1, 2, 3, 3, 2, 1] 1 1 0)) := by
  decide +kernel

/-- The value of the run of `Factor35` as a factor of a term. -/
theorem value_factor35 (d : ℝ) : RunHasValue d Factor35.lay Factor35.target
    (baseExponents [1, 2, 3] [6, 7, 8, 7, 6, 6]) 2
    (factorLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 1 1 0)) := by
  have h := factor_run (matches_of (num := Factor35.num) (by decide +kernel) d) injective
      fits_factor35 lines_factor35 (ph := [1, 2, 3]) (bs := [6, 7, 8, 7, 6, 6]) (by decide +kernel)
      run_factor35
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [1, 2, 3, 3, 2, 1] 1 1 0) 7 /
      (4 * 2 ^ ([6, 7, 8, 7, 6, 6] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-- The result of the run of `Factor39`. -/
theorem run_factor39 : FactorRun Factor39.gram Factor39.num Factor39.places [10, 9, 8, 7, 6, 6]
    Factor39.lay Factor39.target :=
  ⟨Factor39.side.fits, by have := Factor39.side.size; omega, Factor39.value_places⟩

/-- All words of the factor have 7 lines, and these are lines of the host. -/
theorem fits_factor39 : FactorFits (hostPhotons 1) (.vertex true [1, 2, 3, 1, 2, 3] 1 1 0) 7
    [.photon 1, .photon 2, .photon 3] := factorFits_of_test (by decide +kernel)

/-- The lines of the run are the words of the factor. -/
theorem lines_factor39 : Factor39.places.Perm
    (linesOf 1 (.vertex true [1, 2, 3, 1, 2, 3] 1 1 0)) := by
  decide +kernel

/-- The value of the run of `Factor39` as a factor of a term. -/
theorem value_factor39 (d : ℝ) : RunHasValue d Factor39.lay Factor39.target
    (baseExponents [1, 2, 3] [10, 9, 8, 7, 6, 6]) 2
    (factorLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 1 1 0)) := by
  have h := factor_run (matches_of (num := Factor39.num) (by decide +kernel) d) injective
      fits_factor39 lines_factor39 (ph := [1, 2, 3]) (bs := [10, 9, 8, 7, 6, 6]) (by decide +kernel)
      run_factor39
  rwa [show (2 ^ ReadingFactor.twos (.vertex true [1, 2, 3, 1, 2, 3] 1 1 0) 7 /
      (4 * 2 ^ ([10, 9, 8, 7, 6, 6] : List ℕ).length) : ℚ) = 2 by decide +kernel] at h

/-! ### The whole words -/

/-- The result of the run of `ABACDDCB`. -/
theorem run_ABACDDCB : WordRun ABACDDCB.gram ABACDDCB.num ABACDDCB.places [4, 5, 6, 7, 8, 7, 6]
    ABACDDCB.lay ABACDDCB.target :=
  ⟨ABACDDCB.side.fits, by have := ABACDDCB.side.size; omega, ABACDDCB.reading_places⟩

/-- All words of the terms have eight lines, and these are lines of the host. -/
theorem fits_ABACDDCB : ∀ k ∈ ([(2, [0, 1, 0, 2, 3, 3, 2, 1], 3)] : List (ℤ × List Photon × ℕ)),
    FactorFits (hostPhotons 1) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3] :=
    fun k hk => factorFits_of_test (List.all_eq_true.1
    (show ([(2, [0, 1, 0, 2, 3, 3, 2, 1], 3)] : List (ℤ × List Photon × ℕ)).all
    (fun k => factorTest (hostPhotons 1) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3]) = true by decide +kernel) k hk)

/-- The lines of the run are the words of the terms. -/
theorem lines_ABACDDCB : ABACDDCB.places.Perm
    (([(2, [0, 1, 0, 2, 3, 3, 2, 1], 3)] : List (ℤ × List Photon × ℕ)).flatMap fun k => linesOf k.1
    (.vertex true k.2.1 k.2.2 0 0)) := by
  decide +kernel

/-- The run and the host have the same numbers of the lines. -/
theorem agree_ABACDDCB : (ABACDDCB.places.all fun y => agree ABACDDCB.num num y.2) = true := by
  decide +kernel

/-- The value of the run of `ABACDDCB` as a sum of terms. -/
theorem value_ABACDDCB (d : ℝ) : RunHasValue d ABACDDCB.lay ABACDDCB.target
    (baseExponents [0, 1, 2, 3] [4, 5, 6, 7, 8, 7, 6]) 2
    (([(2, [.vertex true [0, 1, 0, 2, 3, 3, 2, 1] 3 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 1) (hostDots 1) d)).sum := by
  have h := words_run (matches_num d) injective fits_ABACDDCB lines_ABACDDCB agree_ABACDDCB
      (ph := [0, 1, 2, 3]) (bs := [4, 5, 6, 7, 8, 7, 6]) (by decide +kernel) run_ABACDDCB
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([4, 5, 6, 7, 8, 7, 6] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The result of the run of `ABBCDDCA`. -/
theorem run_ABBCDDCA : WordRun ABBCDDCA.gram ABBCDDCA.num ABBCDDCA.places [6, 5, 6, 7, 8, 7, 6]
    ABBCDDCA.lay ABBCDDCA.target :=
  ⟨ABBCDDCA.side.fits, by have := ABBCDDCA.side.size; omega, ABBCDDCA.reading_places⟩

/-- All words of the terms have eight lines, and these are lines of the host. -/
theorem fits_ABBCDDCA : ∀ k ∈ ([(2, [1, 0, 0, 2, 3, 3, 2, 1], 3)] : List (ℤ × List Photon × ℕ)),
    FactorFits (hostPhotons 1) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3] :=
    fun k hk => factorFits_of_test (List.all_eq_true.1
    (show ([(2, [1, 0, 0, 2, 3, 3, 2, 1], 3)] : List (ℤ × List Photon × ℕ)).all
    (fun k => factorTest (hostPhotons 1) (.vertex true k.2.1 k.2.2 0 0) 8
    [.photon 0, .photon 1, .photon 2, .photon 3]) = true by decide +kernel) k hk)

/-- The lines of the run are the words of the terms. -/
theorem lines_ABBCDDCA : ABBCDDCA.places.Perm
    (([(2, [1, 0, 0, 2, 3, 3, 2, 1], 3)] : List (ℤ × List Photon × ℕ)).flatMap fun k => linesOf k.1
    (.vertex true k.2.1 k.2.2 0 0)) := by
  decide +kernel

/-- The run and the host have the same numbers of the lines. -/
theorem agree_ABBCDDCA : (ABBCDDCA.places.all fun y => agree ABBCDDCA.num num y.2) = true := by
  decide +kernel

/-- The value of the run of `ABBCDDCA` as a sum of terms. -/
theorem value_ABBCDDCA (d : ℝ) : RunHasValue d ABBCDDCA.lay ABBCDDCA.target
    (baseExponents [0, 1, 2, 3] [6, 5, 6, 7, 8, 7, 6]) 2
    (([(2, [.vertex true [1, 0, 0, 2, 3, 3, 2, 1] 3 0 0])] : List ReadingTerm).map
    (termLabels (hostPhotons 1) (hostDots 1) d)).sum := by
  have h := words_run (matches_num d) injective fits_ABBCDDCA lines_ABBCDDCA agree_ABBCDDCA
      (ph := [0, 1, 2, 3]) (bs := [6, 5, 6, 7, 8, 7, 6]) (by decide +kernel) run_ABBCDDCA
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([6, 5, 6, 7, 8, 7, 6] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-! ### The words in parts -/

/-- The result of the run of `ABACDBCDPart1`. -/
theorem run_ABACDBCDPart1 : PartRun ABACDBCDPart1.gram ABACDBCDPart1.num 2 ABACDBCDPart1.line
    (true, [0]) [4, 5, 6, 7, 8, 9, 10] ABACDBCDPart1.lay ABACDBCDPart1.target :=
  ⟨ABACDBCDPart1.side.fits, by have := ABACDBCDPart1.side.size; omega, ABACDBCDPart1.part_value⟩

/-- The value of the run of `ABACDBCDPart1` as a part of a term. -/
theorem value_ABACDBCDPart1 (d : ℝ) : RunHasValue d ABACDBCDPart1.lay ABACDBCDPart1.target
    (baseExponents [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10]) 2
    (partLabels d ABACDBCDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACDBCDPart1.line (true, [0])) := by
  have h := part_run (d := d) (n := 8) (v₀ := [.photon 0, .photon 1, .photon 2, .photon 3])
      (ph := [0, 1, 2, 3]) (bs := [4, 5, 6, 7, 8, 9, 10]) (by decide +kernel)
      (run_ABACDBCDPart1.num (num := num) (by decide +kernel) (by decide +kernel))
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([4, 5, 6, 7, 8, 9, 10] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The result of the run of `ABACDBCDPart2`. -/
theorem run_ABACDBCDPart2 : PartRun ABACDBCDPart2.gram ABACDBCDPart2.num 2 ABACDBCDPart2.line
    (false, [1]) [4, 5, 6, 7, 8, 9, 10] ABACDBCDPart2.lay ABACDBCDPart2.target :=
  ⟨ABACDBCDPart2.side.fits, by have := ABACDBCDPart2.side.size; omega, ABACDBCDPart2.part_value⟩

/-- The value of the run of `ABACDBCDPart2` as a part of a term. -/
theorem value_ABACDBCDPart2 (d : ℝ) : RunHasValue d ABACDBCDPart2.lay ABACDBCDPart2.target
    (baseExponents [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10]) 2
    (partLabels d ABACDBCDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACDBCDPart1.line (false, [1])) := by
  have h := part_run (d := d) (n := 8) (v₀ := [.photon 0, .photon 1, .photon 2, .photon 3])
      (ph := [0, 1, 2, 3]) (bs := [4, 5, 6, 7, 8, 9, 10]) (by decide +kernel)
      (run_ABACDBCDPart2.num (num := num) (by decide +kernel) (by decide +kernel))
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([4, 5, 6, 7, 8, 9, 10] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The result of the run of `ABACDBCDPart3`. -/
theorem run_ABACDBCDPart3 : PartRun ABACDBCDPart3.gram ABACDBCDPart3.num 2 ABACDBCDPart3.line
    (false, [2, 3, 4]) [4, 5, 6, 7, 8, 9, 10] ABACDBCDPart3.lay ABACDBCDPart3.target :=
  ⟨ABACDBCDPart3.side.fits, by have := ABACDBCDPart3.side.size; omega, ABACDBCDPart3.part_value⟩

/-- The value of the run of `ABACDBCDPart3` as a part of a term. -/
theorem value_ABACDBCDPart3 (d : ℝ) : RunHasValue d ABACDBCDPart3.lay ABACDBCDPart3.target
    (baseExponents [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10]) 2
    (partLabels d ABACDBCDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACDBCDPart1.line (false, [2, 3, 4])) := by
  have h := part_run (d := d) (n := 8) (v₀ := [.photon 0, .photon 1, .photon 2, .photon 3])
      (ph := [0, 1, 2, 3]) (bs := [4, 5, 6, 7, 8, 9, 10]) (by decide +kernel)
      (run_ABACDBCDPart3.num (num := num) (by decide +kernel) (by decide +kernel))
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([4, 5, 6, 7, 8, 9, 10] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The result of the run of `ABACDBCDPart4`. -/
theorem run_ABACDBCDPart4 : PartRun ABACDBCDPart4.gram ABACDBCDPart4.num 2 ABACDBCDPart4.line
    (false, [5, 6]) [4, 5, 6, 7, 8, 9, 10] ABACDBCDPart4.lay ABACDBCDPart4.target :=
  ⟨ABACDBCDPart4.side.fits, by have := ABACDBCDPart4.side.size; omega, ABACDBCDPart4.part_value⟩

/-- The value of the run of `ABACDBCDPart4` as a part of a term. -/
theorem value_ABACDBCDPart4 (d : ℝ) : RunHasValue d ABACDBCDPart4.lay ABACDBCDPart4.target
    (baseExponents [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10]) 2
    (partLabels d ABACDBCDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACDBCDPart1.line (false, [5, 6])) := by
  have h := part_run (d := d) (n := 8) (v₀ := [.photon 0, .photon 1, .photon 2, .photon 3])
      (ph := [0, 1, 2, 3]) (bs := [4, 5, 6, 7, 8, 9, 10]) (by decide +kernel)
      (run_ABACDBCDPart4.num (num := num) (by decide +kernel) (by decide +kernel))
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([4, 5, 6, 7, 8, 9, 10] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The result of the run of `ABACDBCDPart5`. -/
theorem run_ABACDBCDPart5 : PartRun ABACDBCDPart5.gram ABACDBCDPart5.num 2 ABACDBCDPart5.line
    (false, [7]) [4, 5, 6, 7, 8, 9, 10] ABACDBCDPart5.lay ABACDBCDPart5.target :=
  ⟨ABACDBCDPart5.side.fits, by have := ABACDBCDPart5.side.size; omega, ABACDBCDPart5.part_value⟩

/-- The value of the run of `ABACDBCDPart5` as a part of a term. -/
theorem value_ABACDBCDPart5 (d : ℝ) : RunHasValue d ABACDBCDPart5.lay ABACDBCDPart5.target
    (baseExponents [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10]) 2
    (partLabels d ABACDBCDPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABACDBCDPart1.line (false, [7])) := by
  have h := part_run (d := d) (n := 8) (v₀ := [.photon 0, .photon 1, .photon 2, .photon 3])
      (ph := [0, 1, 2, 3]) (bs := [4, 5, 6, 7, 8, 9, 10]) (by decide +kernel)
      (run_ABACDBCDPart5.num (num := num) (by decide +kernel) (by decide +kernel))
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([4, 5, 6, 7, 8, 9, 10] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The result of the run of `ABCABDDCPart1`. -/
theorem run_ABCABDDCPart1 : PartRun ABCABDDCPart1.gram ABCABDDCPart1.num 2 ABCABDDCPart1.line
    (true, [0, 1, 2]) [10, 9, 8, 7, 6, 5, 6] ABCABDDCPart1.lay ABCABDDCPart1.target :=
  ⟨ABCABDDCPart1.side.fits, by have := ABCABDDCPart1.side.size; omega, ABCABDDCPart1.part_value⟩

/-- The value of the run of `ABCABDDCPart1` as a part of a term. -/
theorem value_ABCABDDCPart1 (d : ℝ) : RunHasValue d ABCABDDCPart1.lay ABCABDDCPart1.target
    (baseExponents [0, 1, 2, 3] [10, 9, 8, 7, 6, 5, 6]) 2
    (partLabels d ABCABDDCPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABCABDDCPart1.line (true, [0, 1, 2])) := by
  have h := part_run (d := d) (n := 8) (v₀ := [.photon 0, .photon 1, .photon 2, .photon 3])
      (ph := [0, 1, 2, 3]) (bs := [10, 9, 8, 7, 6, 5, 6]) (by decide +kernel)
      (run_ABCABDDCPart1.num (num := num) (by decide +kernel) (by decide +kernel))
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([10, 9, 8, 7, 6, 5, 6] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The result of the run of `ABCABDDCPart2`. -/
theorem run_ABCABDDCPart2 : PartRun ABCABDDCPart2.gram ABCABDDCPart2.num 2 ABCABDDCPart2.line
    (false, [3, 4, 5, 6, 7]) [10, 9, 8, 7, 6, 5, 6] ABCABDDCPart2.lay ABCABDDCPart2.target :=
  ⟨ABCABDDCPart2.side.fits, by have := ABCABDDCPart2.side.size; omega, ABCABDDCPart2.part_value⟩

/-- The value of the run of `ABCABDDCPart2` as a part of a term. -/
theorem value_ABCABDDCPart2 (d : ℝ) : RunHasValue d ABCABDDCPart2.lay ABCABDDCPart2.target
    (baseExponents [0, 1, 2, 3] [10, 9, 8, 7, 6, 5, 6]) 2
    (partLabels d ABCABDDCPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABCABDDCPart1.line (false, [3, 4, 5, 6, 7])) := by
  have h := part_run (d := d) (n := 8) (v₀ := [.photon 0, .photon 1, .photon 2, .photon 3])
      (ph := [0, 1, 2, 3]) (bs := [10, 9, 8, 7, 6, 5, 6]) (by decide +kernel)
      (run_ABCABDDCPart2.num (num := num) (by decide +kernel) (by decide +kernel))
  rwa [show (2 ^ (8 + 2) / (4 * 2 ^ ([10, 9, 8, 7, 6, 5, 6] : List ℕ).length) : ℚ) =
      2 by decide +kernel] at h

/-- The parts of the word `ABACDBCD` add up to its term. -/
theorem sum_parts_ABACDBCD (d : ℝ) :
    (([(true, [0]), (false, [1]), (false, [2, 3, 4]), (false, [5, 6]), (false, [7])] : List
    (Bool × List ℕ)).map (partLabels d ABACDBCDPart1.gram num 8
    [.photon 0, .photon 1, .photon 2, .photon 3] 2 ABACDBCDPart1.line)).sum = termLabels
    (hostPhotons 1) (hostDots 1) d (2, [.vertex true [0, 1, 0, 2, 3, 1, 2, 3] 3 0 0]) :=
  parts_sum (matches_num d) injective (factorFits_of_test (by decide +kernel)) (by decide +kernel)
      (by decide +kernel)

/-- The parts of the word `ABCABDDC` add up to its term. -/
theorem sum_parts_ABCABDDC (d : ℝ) :
    (([(true, [0, 1, 2]), (false, [3, 4, 5, 6, 7])] : List (Bool × List ℕ)).map
    (partLabels d ABCABDDCPart1.gram num 8 [.photon 0, .photon 1, .photon 2, .photon 3] 2
    ABCABDDCPart1.line)).sum = termLabels (hostPhotons 1) (hostDots 1) d
    (2, [.vertex true [3, 2, 1, 3, 2, 0, 0, 1] 5 0 0]) :=
  parts_sum (matches_num d) injective (factorFits_of_test (by decide +kernel)) (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.GroupV.SetThree.Traces.Host1

end
