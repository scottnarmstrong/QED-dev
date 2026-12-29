/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostSources
public import QED.FourLoop.GroupV.SetFive.Runs.Terms02
public import QED.FourLoop.GroupV.SetFive.Runs.Terms03
public import QED.FourLoop.GroupV.SetOne.Runs.Terms04
public import QED.FourLoop.GroupV.SetOne.Runs.Terms05
public import QED.FourLoop.GroupV.SetSix.Runs.Terms01
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms03
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms05
public import QED.FourLoop.GroupV.OtherFive.Host9.Program
public import QED.FourLoop.GroupV.OtherFiveSetsValue
public import QED.FourLoop.GroupV.TraceLabels.Places
public import QED.FourLoop.GroupV.OtherFive.Target

/-!
# The sum over the host 9

`blocks_perm`: the words are the terms on the host; `source..`: what each source stands for;
`sum_termLabels`: **the terms on the host 9 add up to the stored target**. Written by a program.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.OtherFive.Host9
noncomputable section

/-- The words, then the products, those with the same long factor together. -/
noncomputable def blocks : List Block := [
  .word (bare 2 [0, 1, 2, 3, 0, 1, 3, 2] 1),
  .word (bare 2 [0, 1, 2, 3, 0, 1, 3, 2] 7),
  .word (bare 2 [0, 1, 2, 3, 0, 1, 3, 2] 2),
  .word (bare 2 [0, 1, 2, 3, 0, 1, 3, 2] 6),
  .word (bare 2 [0, 1, 2, 3, 0, 1, 3, 2] 3),
  .word (bare 2 [0, 1, 2, 3, 0, 1, 3, 2] 5),
  .word (bare 2 [0, 1, 2, 3, 0, 1, 3, 2] 4)]

/-- **These are the terms of the sets 1, 2, 4, 5 and 6 on the host 9.** -/
theorem blocks_perm : ((otherFiveTerms.filter fun κ => κ.1 = 9).map Prod.snd).Perm (blocks.flatMap
    Block.terms) := by
  decide +kernel

/-- The host has words only, no product. -/
noncomputable def small : List SmallFactor := []
theorem small_holds (d : ℝ) : ∀ s ∈ small, s.Holds (hostPhotons 9) (hostDots 9) d := holds_nil

/-- The shift and the factor of the word with the run `run0555`. -/
def note0555 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0555 (d : ℝ) : factorOf d note0555 * labelValue d SetOne.Runs.run0555.r_15 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 9) (hostDots 9) d (bare 2 [0, 1, 2, 3, 0, 1,
        3, 2] 1)) :=
  word_source (SetOne.Runs.term0555 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0512`. -/
def note0512 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0512 (d : ℝ) : factorOf d note0512 * labelValue d SetOne.Runs.run0512.r_15 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 9) (hostDots 9) d (bare 2 [0, 1, 2, 3, 0, 1,
        3, 2] 7)) :=
  word_source (SetOne.Runs.term0512 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0587`. -/
def note0587 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0587 (d : ℝ) : factorOf d note0587 * labelValue d SetTwo.Runs.run0587.r_16 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 9) (hostDots 9) d (bare 2 [0, 1, 2, 3, 0, 1,
        3, 2] 2)) :=
  word_source (SetTwo.Runs.term0587 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0513`. -/
def note0513 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0513 (d : ℝ) : factorOf d note0513 * labelValue d SetTwo.Runs.run0513.r_17 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 9) (hostDots 9) d (bare 2 [0, 1, 2, 3, 0, 1,
        3, 2] 6)) :=
  word_source (SetTwo.Runs.term0513 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0592`. -/
def note0592 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0592 (d : ℝ) : factorOf d note0592 * labelValue d SetFive.Runs.run0592.r_21 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 9) (hostDots 9) d (bare 2 [0, 1, 2, 3, 0, 1,
        3, 2] 3)) :=
  word_source (SetFive.Runs.term0592 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0522`. -/
def note0522 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0522 (d : ℝ) : factorOf d note0522 * labelValue d SetFive.Runs.run0522.r_23 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 9) (hostDots 9) d (bare 2 [0, 1, 2, 3, 0, 1,
        3, 2] 5)) :=
  word_source (SetFive.Runs.term0522 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0594`. -/
def note0594 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0594 (d : ℝ) : factorOf d note0594 * labelValue d SetSix.Runs.run0594.r_23 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 9) (hostDots 9) d (bare 2 [0, 1, 2, 3, 0, 1,
        3, 2] 4)) :=
  word_source (SetSix.Runs.term0594 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The registers with their shifts and factors, in the order of the blocks. -/
noncomputable def sources : Sources :=
  (0, note0555) ::
  (1, note0512) ::
  (2, note0587) ::
  (3, note0513) ::
  (4, note0592) ::
  (5, note0522) ::
  (6, note0594) :: []
/-- The claims of the registers hold. -/
theorem registers_ok : ((List.range 7).all fun j => okReg 65536 (sum.table.reg j)) = true := by
  decide +kernel
/-- The stored target has the right form. -/
theorem rows_ok : QED.FourLoop.LineTrace.PackedTest.okRows 17 120878 places targetChunks9 = true :=
    by decide +kernel
/-- The program adds the sources and subtracts the target. -/
theorem sum_ok : okHost (7 :: List.range 7) sum.parts 8
    (sources ++ [(7, [(0, [-((4 : ℕ) : ℤ)])])]) = true := by decide +kernel
/-- The blocks pass their tests. -/
theorem blocks_ok : blocks.all (Block.ok small) = true :=
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <| ok_nil
/-- What the sources stand for: a word, or a line of a long factor with the small products. -/
theorem sources_says (d : ℝ) : List.Forall₂ (Says d sum.table (16 * (4 : ℕ) : ℚ)) sources
    (blocks.flatMap (Block.values (hostPhotons 9) (hostDots 9) d small)) :=
  says_word (source0555 d) <|
  says_word (source0512 d) <|
  says_word (source0587 d) <|
  says_word (source0513 d) <|
  says_word (source0592 d) <|
  says_word (source0522 d) <|
  says_word (source0594 d) <| says_nil
/-- **The terms on the host 9 add up to the stored target.** -/
theorem sum_termLabels (d : ℝ) :
    ((otherFiveTerms.filter fun κ => κ.1 = 9).map fun κ => termLabels (hostPhotons κ.1)
        (hostDots κ.1) d κ.2).sum =
      targetOnHost hostLabels otherFiveTarget.coefficientsOf (fun _ => [1]) 9 d :=
  host_sum_blocks (B := otherFiveTarget) registers_ok (by norm_num) (t := 7) rfl rows_ok (e := 8)
      rfl
    sum.tested (m := 4) (by norm_num) sum_ok blocks_ok blocks_perm (sources_says d)
end

end QED.FourLoop.GroupV.OtherFive.Host9
