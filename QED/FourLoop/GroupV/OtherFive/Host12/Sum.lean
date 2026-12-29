/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostSources
public import QED.FourLoop.GroupV.SetFive.Runs.Terms02
public import QED.FourLoop.GroupV.SetFive.Runs.Terms03
public import QED.FourLoop.GroupV.SetFive.Runs.Terms05
public import QED.FourLoop.GroupV.SetOne.Runs.Terms04
public import QED.FourLoop.GroupV.SetOne.Runs.Terms05
public import QED.FourLoop.GroupV.SetOne.Runs.Terms06
public import QED.FourLoop.GroupV.SetOne.Runs.Terms07
public import QED.FourLoop.GroupV.SetSix.Runs.Terms01
public import QED.FourLoop.GroupV.SetSix.Runs.Terms02
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms04
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms05
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms06
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms07
public import QED.FourLoop.GroupV.OtherFive.Host12.Program
public import QED.FourLoop.GroupV.OtherFiveSetsValue
public import QED.FourLoop.GroupV.TraceLabels.Places
public import QED.FourLoop.GroupV.OtherFive.Target

/-!
# The sum over the host 12

`blocks_perm`: the words are the terms on the host; `source..`: what each source stands for;
`sum_termLabels`: **the terms on the host 12 add up to the stored target**. Written by a program.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.OtherFive.Host12
noncomputable section

/-- The words, then the products, those with the same long factor together. -/
noncomputable def blocks : List Block := [
  .word (bare 2 [0, 1, 2, 3, 0, 2, 3, 1] 1),
  .word (bare 2 [0, 1, 2, 3, 0, 2, 3, 1] 7),
  .word (bare 2 [1, 0, 2, 3, 0, 2, 3, 1] 1),
  .word (bare 2 [0, 1, 2, 3, 3, 2, 0, 1] 1),
  .word (bare 2 [0, 1, 2, 3, 0, 2, 3, 1] 2),
  .word (bare 2 [0, 1, 2, 3, 0, 2, 3, 1] 6),
  .word (bare 2 [1, 0, 2, 3, 0, 2, 3, 1] 2),
  .word (bare 2 [0, 1, 2, 3, 3, 2, 0, 1] 2),
  .word (bare 2 [0, 1, 2, 3, 0, 2, 3, 1] 3),
  .word (bare 2 [0, 1, 2, 3, 0, 2, 3, 1] 5),
  .word (bare 2 [1, 0, 2, 3, 0, 2, 3, 1] 3),
  .word (bare 2 [0, 1, 2, 3, 3, 2, 0, 1] 3),
  .word (bare 2 [0, 1, 2, 3, 0, 2, 3, 1] 4),
  .word (bare 1 [1, 0, 2, 3, 0, 2, 3, 1] 4),
  .word (bare 1 [0, 1, 2, 3, 3, 2, 0, 1] 4)]

/-- **These are the terms of the sets 1, 2, 4, 5 and 6 on the host 12.** -/
theorem blocks_perm : ((otherFiveTerms.filter fun κ => κ.1 = 12).map Prod.snd).Perm (blocks.flatMap
    Block.terms) := by
  decide +kernel

/-- The host has words only, no product. -/
noncomputable def small : List SmallFactor := []
theorem small_holds (d : ℝ) : ∀ s ∈ small, s.Holds (hostPhotons 12) (hostDots 12) d := holds_nil

/-- The shift and the factor of the word with the run `run0560`. -/
def note0560 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0560 (d : ℝ) : factorOf d note0560 * labelValue d SetOne.Runs.run0560.r_9 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 12) (hostDots 12) d (bare 2 [0, 1, 2, 3, 0, 2,
        3, 1] 1)) :=
  word_source (SetOne.Runs.term0560 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0542`. -/
def note0542 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0542 (d : ℝ) : factorOf d note0542 * labelValue d SetOne.Runs.run0542.r_11 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 12) (hostDots 12) d (bare 2 [0, 1, 2, 3, 0, 2,
        3, 1] 7)) :=
  word_source (SetOne.Runs.term0542 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0794`. -/
def note0794 : List (ℕ × List ℤ) := [(2741982636473274605832, [2])]
/-- What this source stands for. -/
theorem source0794 (d : ℝ) : factorOf d note0794 * labelValue d SetOne.Runs.run0794.r_7 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 12) (hostDots 12) d (bare 2 [1, 0, 2, 3, 0, 2,
        3, 1] 1)) :=
  word_source (SetOne.Runs.term0794 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0711`. -/
def note0711 : List (ℕ × List ℤ) := [(2742001231412814160136, [2])]
/-- What this source stands for. -/
theorem source0711 (d : ℝ) : factorOf d note0711 * labelValue d SetOne.Runs.run0711.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 12) (hostDots 12) d (bare 2 [0, 1, 2, 3, 3, 2,
        0, 1] 1)) :=
  word_source (SetOne.Runs.term0711 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0608`. -/
def note0608 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0608 (d : ℝ) : factorOf d note0608 * labelValue d SetTwo.Runs.run0608.r_12 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 12) (hostDots 12) d (bare 2 [0, 1, 2, 3, 0, 2,
        3, 1] 2)) :=
  word_source (SetTwo.Runs.term0608 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0543`. -/
def note0543 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0543 (d : ℝ) : factorOf d note0543 * labelValue d SetTwo.Runs.run0543.r_18 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 12) (hostDots 12) d (bare 2 [0, 1, 2, 3, 0, 2,
        3, 1] 6)) :=
  word_source (SetTwo.Runs.term0543 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0848`. -/
def note0848 : List (ℕ × List ℤ) := [(2742000650871784087816, [2])]
/-- What this source stands for. -/
theorem source0848 (d : ℝ) : factorOf d note0848 * labelValue d SetTwo.Runs.run0848.r_10 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 12) (hostDots 12) d (bare 2 [1, 0, 2, 3, 0, 2,
        3, 1] 2)) :=
  word_source (SetTwo.Runs.term0848 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0774`. -/
def note0774 : List (ℕ × List ℤ) := [(2742001231412780605704, [2])]
/-- What this source stands for. -/
theorem source0774 (d : ℝ) : factorOf d note0774 * labelValue d SetTwo.Runs.run0774.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 12) (hostDots 12) d (bare 2 [0, 1, 2, 3, 3, 2,
        0, 1] 2)) :=
  word_source (SetTwo.Runs.term0774 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0616`. -/
def note0616 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0616 (d : ℝ) : factorOf d note0616 * labelValue d SetFive.Runs.run0616.r_16 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 12) (hostDots 12) d (bare 2 [0, 1, 2, 3, 0, 2,
        3, 1] 3)) :=
  word_source (SetFive.Runs.term0616 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0546`. -/
def note0546 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0546 (d : ℝ) : factorOf d note0546 * labelValue d SetFive.Runs.run0546.r_19 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 12) (hostDots 12) d (bare 2 [0, 1, 2, 3, 0, 2,
        3, 1] 5)) :=
  word_source (SetFive.Runs.term0546 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0856`. -/
def note0856 : List (ℕ × List ℤ) := [(2742000650871784087816, [2])]
/-- What this source stands for. -/
theorem source0856 (d : ℝ) : factorOf d note0856 * labelValue d SetFive.Runs.run0856.r_15 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 12) (hostDots 12) d (bare 2 [1, 0, 2, 3, 0, 2,
        3, 1] 3)) :=
  word_source (SetFive.Runs.term0856 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0784`. -/
def note0784 : List (ℕ × List ℤ) := [(2742001231411773972744, [2])]
/-- What this source stands for. -/
theorem source0784 (d : ℝ) : factorOf d note0784 * labelValue d SetFive.Runs.run0784.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 12) (hostDots 12) d (bare 2 [0, 1, 2, 3, 3, 2,
        0, 1] 3)) :=
  word_source (SetFive.Runs.term0784 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0618`. -/
def note0618 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0618 (d : ℝ) : factorOf d note0618 * labelValue d SetSix.Runs.run0618.r_19 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 12) (hostDots 12) d (bare 2 [0, 1, 2, 3, 0, 2,
        3, 1] 4)) :=
  word_source (SetSix.Runs.term0618 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0858`. -/
def note0858 : List (ℕ × List ℤ) := [(2742000650871784087816, [1])]
/-- What this source stands for. -/
theorem source0858 (d : ℝ) : factorOf d note0858 * labelValue d SetSix.Runs.run0858.r_16 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 12) (hostDots 12) d (bare 1 [1, 0, 2, 3, 0, 2,
        3, 1] 4)) :=
  word_source (SetSix.Runs.term0858 d) (by decide +kernel) (c := 1) (by norm_num)

/-- The shift and the factor of the word with the run `run0786`. -/
def note0786 : List (ℕ × List ℤ) := [(2742001231413921456392, [1])]
/-- What this source stands for. -/
theorem source0786 (d : ℝ) : factorOf d note0786 * labelValue d SetSix.Runs.run0786.r_10 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 12) (hostDots 12) d (bare 1 [0, 1, 2, 3, 3, 2,
        0, 1] 4)) :=
  word_source (SetSix.Runs.term0786 d) (by decide +kernel) (c := 1) (by norm_num)

/-- The registers with their shifts and factors, in the order of the blocks. -/
noncomputable def sources : Sources :=
  (0, note0560) ::
  (1, note0542) ::
  (2, note0794) ::
  (3, note0711) ::
  (4, note0608) ::
  (5, note0543) ::
  (6, note0848) ::
  (7, note0774) ::
  (8, note0616) ::
  (9, note0546) ::
  (10, note0856) ::
  (11, note0784) ::
  (12, note0618) ::
  (13, note0858) ::
  (14, note0786) :: []
/-- The claims of the registers hold. -/
theorem registers_ok : ((List.range 15).all fun j => okReg 65536 (sum.table.reg j)) = true := by
  decide +kernel
/-- The stored target has the right form. -/
theorem rows_ok : QED.FourLoop.LineTrace.PackedTest.okRows 18 153370 places targetChunks12 = true :=
    by decide +kernel
/-- The program adds the sources and subtracts the target. -/
theorem sum_ok : okHost (15 :: List.range 15) sum.parts 16
    (sources ++ [(15, [(0, [-((4 : ℕ) : ℤ)])])]) = true := by decide +kernel
/-- The blocks pass their tests. -/
theorem blocks_ok : blocks.all (Block.ok small) = true :=
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <| ok_nil
/-- What the sources stand for: a word, or a line of a long factor with the small products. -/
theorem sources_says (d : ℝ) : List.Forall₂ (Says d sum.table (16 * (4 : ℕ) : ℚ)) sources
    (blocks.flatMap (Block.values (hostPhotons 12) (hostDots 12) d small)) :=
  says_word (source0560 d) <|
  says_word (source0542 d) <|
  says_word (source0794 d) <|
  says_word (source0711 d) <|
  says_word (source0608 d) <|
  says_word (source0543 d) <|
  says_word (source0848 d) <|
  says_word (source0774 d) <|
  says_word (source0616 d) <|
  says_word (source0546 d) <|
  says_word (source0856 d) <|
  says_word (source0784 d) <|
  says_word (source0618 d) <|
  says_word (source0858 d) <|
  says_word (source0786 d) <| says_nil
/-- **The terms on the host 12 add up to the stored target.** -/
theorem sum_termLabels (d : ℝ) :
    ((otherFiveTerms.filter fun κ => κ.1 = 12).map fun κ => termLabels (hostPhotons κ.1)
        (hostDots κ.1) d κ.2).sum =
      targetOnHost hostLabels otherFiveTarget.coefficientsOf (fun _ => [1]) 12 d :=
  host_sum_blocks (B := otherFiveTarget) registers_ok (by norm_num) (t := 15) rfl rows_ok (e := 16)
      rfl
    sum.tested (m := 4) (by norm_num) sum_ok blocks_ok blocks_perm (sources_says d)
end

end QED.FourLoop.GroupV.OtherFive.Host12
