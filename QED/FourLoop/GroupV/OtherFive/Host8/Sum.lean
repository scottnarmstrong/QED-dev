/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostSources
public import QED.FourLoop.GroupV.SetFive.Runs.Terms03
public import QED.FourLoop.GroupV.SetFive.Runs.Terms06
public import QED.FourLoop.GroupV.SetOne.Runs.Terms05
public import QED.FourLoop.GroupV.SetOne.Runs.Terms07
public import QED.FourLoop.GroupV.SetSix.Runs.Terms01
public import QED.FourLoop.GroupV.SetSix.Runs.Terms02
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms05
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms08
public import QED.FourLoop.GroupV.OtherFive.Host8.Program
public import QED.FourLoop.GroupV.OtherFiveSetsValue
public import QED.FourLoop.GroupV.TraceLabels.Places
public import QED.FourLoop.GroupV.OtherFive.Target

/-!
# The sum over the host 8

`blocks_perm`: the words are the terms on the host; `source..`: what each source stands for;
`sum_termLabels`: **the terms on the host 8 add up to the stored target**. Written by a program.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.OtherFive.Host8
noncomputable section

/-- The words, then the products, those with the same long factor together. -/
noncomputable def blocks : List Block := [
  .word (bare 2 [0, 1, 2, 3, 0, 1, 2, 3] 1),
  .word (bare 2 [0, 1, 2, 3, 3, 2, 1, 0] 1),
  .word (bare 2 [0, 1, 2, 3, 0, 1, 2, 3] 2),
  .word (bare 2 [0, 1, 2, 3, 3, 2, 1, 0] 2),
  .word (bare 2 [0, 1, 2, 3, 0, 1, 2, 3] 3),
  .word (bare 2 [0, 1, 2, 3, 3, 2, 1, 0] 3),
  .word (bare 1 [0, 1, 2, 3, 0, 1, 2, 3] 4),
  .word (bare 1 [0, 1, 2, 3, 3, 2, 1, 0] 4)]

/-- **These are the terms of the sets 1, 2, 4, 5 and 6 on the host 8.** -/
theorem blocks_perm : ((otherFiveTerms.filter fun κ => κ.1 = 8).map Prod.snd).Perm (blocks.flatMap
    Block.terms) := by
  decide +kernel

/-- The host has words only, no product. -/
noncomputable def small : List SmallFactor := []
theorem small_holds (d : ℝ) : ∀ s ∈ small, s.Holds (hostPhotons 8) (hostDots 8) d := holds_nil

/-- The shift and the factor of the word with the run `run0554`. -/
def note0554 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0554 (d : ℝ) : factorOf d note0554 * labelValue d SetOne.Runs.run0554.r_13 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 8) (hostDots 8) d (bare 2 [0, 1, 2, 3, 0, 1,
        2, 3] 1)) :=
  word_source (SetOne.Runs.term0554 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0801`. -/
def note0801 : List (ℕ × List ℤ) := [(2742019245811321544968, [2])]
/-- What this source stands for. -/
theorem source0801 (d : ℝ) : factorOf d note0801 * labelValue d SetOne.Runs.run0801.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 8) (hostDots 8) d (bare 2 [0, 1, 2, 3, 3, 2,
        1, 0] 1)) :=
  word_source (SetOne.Runs.term0801 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0586`. -/
def note0586 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0586 (d : ℝ) : factorOf d note0586 * labelValue d SetTwo.Runs.run0586.r_18 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 8) (hostDots 8) d (bare 2 [0, 1, 2, 3, 0, 1,
        2, 3] 2)) :=
  word_source (SetTwo.Runs.term0586 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0879`. -/
def note0879 : List (ℕ × List ℤ) := [(2742019245811290087688, [2])]
/-- What this source stands for. -/
theorem source0879 (d : ℝ) : factorOf d note0879 * labelValue d SetTwo.Runs.run0879.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 8) (hostDots 8) d (bare 2 [0, 1, 2, 3, 3, 2,
        1, 0] 2)) :=
  word_source (SetTwo.Runs.term0879 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0590`. -/
def note0590 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0590 (d : ℝ) : factorOf d note0590 * labelValue d SetFive.Runs.run0590.r_27 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 8) (hostDots 8) d (bare 2 [0, 1, 2, 3, 0, 1,
        2, 3] 3)) :=
  word_source (SetFive.Runs.term0590 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0889`. -/
def note0889 : List (ℕ × List ℤ) := [(2742019245810283454728, [2])]
/-- What this source stands for. -/
theorem source0889 (d : ℝ) : factorOf d note0889 * labelValue d SetFive.Runs.run0889.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 8) (hostDots 8) d (bare 2 [0, 1, 2, 3, 3, 2,
        1, 0] 3)) :=
  word_source (SetFive.Runs.term0889 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0591`. -/
def note0591 : List (ℕ × List ℤ) := [(2742000650871781990664, [1])]
/-- What this source stands for. -/
theorem source0591 (d : ℝ) : factorOf d note0591 * labelValue d SetSix.Runs.run0591.r_29 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 8) (hostDots 8) d (bare 1 [0, 1, 2, 3, 0, 1,
        2, 3] 4)) :=
  word_source (SetSix.Runs.term0591 d) (by decide +kernel) (c := 1) (by norm_num)

/-- The shift and the factor of the word with the run `run0891`. -/
def note0891 : List (ℕ × List ℤ) := [(2742019245812430938376, [1])]
/-- What this source stands for. -/
theorem source0891 (d : ℝ) : factorOf d note0891 * labelValue d SetSix.Runs.run0891.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 8) (hostDots 8) d (bare 1 [0, 1, 2, 3, 3, 2,
        1, 0] 4)) :=
  word_source (SetSix.Runs.term0891 d) (by decide +kernel) (c := 1) (by norm_num)

/-- The registers with their shifts and factors, in the order of the blocks. -/
noncomputable def sources : Sources :=
  (0, note0554) ::
  (1, note0801) ::
  (2, note0586) ::
  (3, note0879) ::
  (4, note0590) ::
  (5, note0889) ::
  (6, note0591) ::
  (7, note0891) :: []
/-- The claims of the registers hold. -/
theorem registers_ok : ((List.range 8).all fun j => okReg 65536 (sum.table.reg j)) = true := by
  decide +kernel
/-- The stored target has the right form. -/
theorem rows_ok : QED.FourLoop.LineTrace.PackedTest.okRows 17 119543 places targetChunks8 = true :=
    by decide +kernel
/-- The program adds the sources and subtracts the target. -/
theorem sum_ok : okHost (8 :: List.range 8) sum.parts 9
    (sources ++ [(8, [(0, [-((4 : ℕ) : ℤ)])])]) = true := by decide +kernel
/-- The blocks pass their tests. -/
theorem blocks_ok : blocks.all (Block.ok small) = true :=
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
    (blocks.flatMap (Block.values (hostPhotons 8) (hostDots 8) d small)) :=
  says_word (source0554 d) <|
  says_word (source0801 d) <|
  says_word (source0586 d) <|
  says_word (source0879 d) <|
  says_word (source0590 d) <|
  says_word (source0889 d) <|
  says_word (source0591 d) <|
  says_word (source0891 d) <| says_nil
/-- **The terms on the host 8 add up to the stored target.** -/
theorem sum_termLabels (d : ℝ) :
    ((otherFiveTerms.filter fun κ => κ.1 = 8).map fun κ => termLabels (hostPhotons κ.1)
        (hostDots κ.1) d κ.2).sum =
      targetOnHost hostLabels otherFiveTarget.coefficientsOf (fun _ => [1]) 8 d :=
  host_sum_blocks (B := otherFiveTarget) registers_ok (by norm_num) (t := 8) rfl rows_ok (e := 9)
      rfl
    sum.tested (m := 4) (by norm_num) sum_ok blocks_ok blocks_perm (sources_says d)
end

end QED.FourLoop.GroupV.OtherFive.Host8
