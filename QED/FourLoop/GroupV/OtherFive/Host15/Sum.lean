/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostSources
public import QED.FourLoop.GroupV.SetFive.Runs.Terms04
public import QED.FourLoop.GroupV.SetOne.Runs.Terms06
public import QED.FourLoop.GroupV.SetSix.Runs.Terms01
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms06
public import QED.FourLoop.GroupV.OtherFive.Host15.Program
public import QED.FourLoop.GroupV.OtherFiveSetsValue
public import QED.FourLoop.GroupV.TraceLabels.Places
public import QED.FourLoop.GroupV.OtherFive.Target

/-!
# The sum over the host 15

`blocks_perm`: the words are the terms on the host; `source..`: what each source stands for;
`sum_termLabels`: **the terms on the host 15 add up to the stored target**. Written by a program.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.OtherFive.Host15
noncomputable section

/-- The words, then the products, those with the same long factor together. -/
noncomputable def blocks : List Block := [
  .word (bare 2 [0, 1, 2, 3, 1, 0, 3, 2] 1),
  .word (bare 2 [0, 1, 2, 3, 1, 0, 3, 2] 2),
  .word (bare 2 [0, 1, 2, 3, 1, 0, 3, 2] 3),
  .word (bare 1 [0, 1, 2, 3, 1, 0, 3, 2] 4)]

/-- **These are the terms of the sets 1, 2, 4, 5 and 6 on the host 15.** -/
theorem blocks_perm : ((otherFiveTerms.filter fun κ => κ.1 = 15).map Prod.snd).Perm (blocks.flatMap
    Block.terms) := by
  decide +kernel

/-- The host has words only, no product. -/
noncomputable def small : List SmallFactor := []
theorem small_holds (d : ℝ) : ∀ s ∈ small, s.Holds (hostPhotons 15) (hostDots 15) d := holds_nil

/-- The shift and the factor of the word with the run `run0627`. -/
def note0627 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0627 (d : ℝ) : factorOf d note0627 * labelValue d SetOne.Runs.run0627.r_13 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 15) (hostDots 15) d (bare 2 [0, 1, 2, 3, 1, 0,
        3, 2] 1)) :=
  word_source (SetOne.Runs.term0627 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0662`. -/
def note0662 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0662 (d : ℝ) : factorOf d note0662 * labelValue d SetTwo.Runs.run0662.r_16 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 15) (hostDots 15) d (bare 2 [0, 1, 2, 3, 1, 0,
        3, 2] 2)) :=
  word_source (SetTwo.Runs.term0662 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0667`. -/
def note0667 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0667 (d : ℝ) : factorOf d note0667 * labelValue d SetFive.Runs.run0667.r_20 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 15) (hostDots 15) d (bare 2 [0, 1, 2, 3, 1, 0,
        3, 2] 3)) :=
  word_source (SetFive.Runs.term0667 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0669`. -/
def note0669 : List (ℕ × List ℤ) := [(2742000650871781990664, [1])]
/-- What this source stands for. -/
theorem source0669 (d : ℝ) : factorOf d note0669 * labelValue d SetSix.Runs.run0669.r_21 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 15) (hostDots 15) d (bare 1 [0, 1, 2, 3, 1, 0,
        3, 2] 4)) :=
  word_source (SetSix.Runs.term0669 d) (by decide +kernel) (c := 1) (by norm_num)

/-- The registers with their shifts and factors, in the order of the blocks. -/
noncomputable def sources : Sources :=
  (0, note0627) ::
  (1, note0662) ::
  (2, note0667) ::
  (3, note0669) :: []
/-- The claims of the registers hold. -/
theorem registers_ok : ((List.range 4).all fun j => okReg 65536 (sum.table.reg j)) = true := by
  decide +kernel
/-- The stored target has the right form. -/
theorem rows_ok : QED.FourLoop.LineTrace.PackedTest.okRows 17 89095 places targetChunks15 = true :=
    by decide +kernel
/-- The program adds the sources and subtracts the target. -/
theorem sum_ok : okHost (4 :: List.range 4) sum.parts 5
    (sources ++ [(4, [(0, [-((4 : ℕ) : ℤ)])])]) = true := by decide +kernel
/-- The blocks pass their tests. -/
theorem blocks_ok : blocks.all (Block.ok small) = true :=
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <| ok_nil
/-- What the sources stand for: a word, or a line of a long factor with the small products. -/
theorem sources_says (d : ℝ) : List.Forall₂ (Says d sum.table (16 * (4 : ℕ) : ℚ)) sources
    (blocks.flatMap (Block.values (hostPhotons 15) (hostDots 15) d small)) :=
  says_word (source0627 d) <|
  says_word (source0662 d) <|
  says_word (source0667 d) <|
  says_word (source0669 d) <| says_nil
/-- **The terms on the host 15 add up to the stored target.** -/
theorem sum_termLabels (d : ℝ) :
    ((otherFiveTerms.filter fun κ => κ.1 = 15).map fun κ => termLabels (hostPhotons κ.1)
        (hostDots κ.1) d κ.2).sum =
      targetOnHost hostLabels otherFiveTarget.coefficientsOf (fun _ => [1]) 15 d :=
  host_sum_blocks (B := otherFiveTarget) registers_ok (by norm_num) (t := 4) rfl rows_ok (e := 5)
      rfl
    sum.tested (m := 4) (by norm_num) sum_ok blocks_ok blocks_perm (sources_says d)
end

end QED.FourLoop.GroupV.OtherFive.Host15
