/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostSources
public import QED.FourLoop.GroupV.SetFive.Runs.Terms03
public import QED.FourLoop.GroupV.SetOne.Runs.Terms05
public import QED.FourLoop.GroupV.SetSix.Runs.Terms01
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms05
public import QED.FourLoop.GroupV.OtherFive.Host10.Program
public import QED.FourLoop.GroupV.OtherFiveSetsValue
public import QED.FourLoop.GroupV.TraceLabels.Places
public import QED.FourLoop.GroupV.OtherFive.Target

/-!
# The sum over the host 10

`blocks_perm`: the words are the terms on the host; `source..`: what each source stands for;
`sum_termLabels`: **the terms on the host 10 add up to the stored target**. Written by a program.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.OtherFive.Host10
noncomputable section

/-- The words, then the products, those with the same long factor together. -/
noncomputable def blocks : List Block := [
  .word (bare 2 [0, 1, 2, 3, 0, 2, 1, 3] 1),
  .word (bare 2 [0, 1, 2, 3, 0, 2, 1, 3] 2),
  .word (bare 2 [0, 1, 2, 3, 0, 2, 1, 3] 3),
  .word (bare 1 [0, 1, 2, 3, 0, 2, 1, 3] 4)]

/-- **These are the terms of the sets 1, 2, 4, 5 and 6 on the host 10.** -/
theorem blocks_perm : ((otherFiveTerms.filter fun κ => κ.1 = 10).map Prod.snd).Perm (blocks.flatMap
    Block.terms) := by
  decide +kernel

/-- The host has words only, no product. -/
noncomputable def small : List SmallFactor := []
theorem small_holds (d : ℝ) : ∀ s ∈ small, s.Holds (hostPhotons 10) (hostDots 10) d := holds_nil

/-- The shift and the factor of the word with the run `run0557`. -/
def note0557 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0557 (d : ℝ) : factorOf d note0557 * labelValue d SetOne.Runs.run0557.r_13 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 10) (hostDots 10) d (bare 2 [0, 1, 2, 3, 0, 2,
        1, 3] 1)) :=
  word_source (SetOne.Runs.term0557 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0596`. -/
def note0596 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0596 (d : ℝ) : factorOf d note0596 * labelValue d SetTwo.Runs.run0596.r_21 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 10) (hostDots 10) d (bare 2 [0, 1, 2, 3, 0, 2,
        1, 3] 2)) :=
  word_source (SetTwo.Runs.term0596 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0602`. -/
def note0602 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0602 (d : ℝ) : factorOf d note0602 * labelValue d SetFive.Runs.run0602.r_22 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 10) (hostDots 10) d (bare 2 [0, 1, 2, 3, 0, 2,
        1, 3] 3)) :=
  word_source (SetFive.Runs.term0602 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0603`. -/
def note0603 : List (ℕ × List ℤ) := [(2742000650871781990664, [1])]
/-- What this source stands for. -/
theorem source0603 (d : ℝ) : factorOf d note0603 * labelValue d SetSix.Runs.run0603.r_22 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 10) (hostDots 10) d (bare 1 [0, 1, 2, 3, 0, 2,
        1, 3] 4)) :=
  word_source (SetSix.Runs.term0603 d) (by decide +kernel) (c := 1) (by norm_num)

/-- The registers with their shifts and factors, in the order of the blocks. -/
noncomputable def sources : Sources :=
  (0, note0557) ::
  (1, note0596) ::
  (2, note0602) ::
  (3, note0603) :: []
/-- The claims of the registers hold. -/
theorem registers_ok : ((List.range 4).all fun j => okReg 65536 (sum.table.reg j)) = true := by
  decide +kernel
/-- The stored target has the right form. -/
theorem rows_ok : QED.FourLoop.LineTrace.PackedTest.okRows 17 125817 places targetChunks10 = true :=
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
    (blocks.flatMap (Block.values (hostPhotons 10) (hostDots 10) d small)) :=
  says_word (source0557 d) <|
  says_word (source0596 d) <|
  says_word (source0602 d) <|
  says_word (source0603 d) <| says_nil
/-- **The terms on the host 10 add up to the stored target.** -/
theorem sum_termLabels (d : ℝ) :
    ((otherFiveTerms.filter fun κ => κ.1 = 10).map fun κ => termLabels (hostPhotons κ.1)
        (hostDots κ.1) d κ.2).sum =
      targetOnHost hostLabels otherFiveTarget.coefficientsOf (fun _ => [1]) 10 d :=
  host_sum_blocks (B := otherFiveTarget) registers_ok (by norm_num) (t := 4) rfl rows_ok (e := 5)
      rfl
    sum.tested (m := 4) (by norm_num) sum_ok blocks_ok blocks_perm (sources_says d)
end

end QED.FourLoop.GroupV.OtherFive.Host10
