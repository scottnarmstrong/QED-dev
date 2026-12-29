/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.Host6.Sum

/-!
# Wrong inputs for the sum over the host 6

The tests of the host must refuse a word that is left out, exchanged or changed, another weight of
the target, the terms of another host, and the program with another target or another word.
-/

@[expose] public section

open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.LineTrace.PackedTest (okRows rowBlk testP)
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels

namespace QED.FourLoop.GroupV.OtherFive.Host6.Refusals

/-! ### Other notes for the accepted sum -/

/-- The test of the notes with other sources and another weight `m` of the target. -/
noncomputable abbrev notes (gs : Sources) (m : ℤ := 4) : Bool :=
  okHost (4 :: List.range 4) sum.parts 5 (gs ++ [(4, [(0, [-m])])])

theorem notes_right : notes sources = true := by decide +kernel
/-- A word is left out, two words are exchanged, the order is reversed. -/
theorem word_out : notes sources.tail = false := by decide +kernel
theorem words_exchanged : notes ((0, note0524) :: (2, note0489) :: sources.drop 2) = false := by
  decide +kernel
theorem words_reversed : notes sources.reverse = false := by decide +kernel
/-- The target is left out, or has another weight or sign. -/
theorem target_out : okHost (4 :: List.range 4) sum.parts 5 sources = false := by decide +kernel
theorem target_weight : notes sources 2 = false := by decide +kernel
theorem target_sign : notes sources (-4) = false := by decide +kernel
/-- A word with another coefficient, sign or shift. -/
theorem word_coefficient : notes ((0, note0464) :: sources.tail) = false := by decide +kernel
theorem word_sign : notes ((0, [(2742000650871781990664, [-2])]) :: sources.tail) = false := by
  decide +kernel
theorem word_shift : notes ((0, [(2742000650871781990665, [2])]) :: sources.tail) = false := by
  decide +kernel

/-! ### Other terms -/

/-- The test that `bs` are the terms on the host `k`. -/
abbrev Terms (k : Fin 17) (bs : List Block) : Prop :=
  ((otherFiveTerms.filter fun κ => κ.1 = k).map Prod.snd).Perm (bs.flatMap Block.terms)

theorem terms_right : Terms 6 blocks := by decide +kernel
/-- A term is missing, comes twice, or has another coefficient; the terms of another host. -/
theorem term_out : ¬ Terms 6 blocks.tail := by decide +kernel
theorem term_twice : ¬ Terms 6 (blocks.take 1 ++ blocks) := by decide +kernel
theorem term_coefficient :
    ¬ Terms 6 (.word (bare 1 [0, 1, 2, 0, 3, 2, 1, 3] 1) :: blocks.tail) := by decide +kernel
theorem host_other : ¬ Terms 4 blocks := by decide +kernel

/-! ### Other rows -/

/-- The number of the rows is an upper bound. `okRows` looks only at the form: a shorter list passes
as another target, and the program refuses it. -/
theorem rows_bound : okRows 17 93949 places targetChunks6 = false := by decide +kernel
theorem rows_shorter : okRows 17 93950 places targetChunks6.tail = true := by decide +kernel

-- The two tests of the program run one after the other: each needs about 6 GB.
set_option Elab.async false

/-- The test of the program with the registers of the table `T`. -/
noncomputable def run (T : Table) : Bool :=
  sum.parts.all fun p => testP p.N p.prog (envOf T p.start) (endOf T p.first p.ends)
/-- One coefficient of the target is changed by 1. -/
theorem run_coefficient : run (sum.table.set 4 (23, 6, rowBlk 17 93950 places
    ((targetChunks6.headD 0 + 2 ^ 72) :: targetChunks6.tail))) = false := by decide +kernel
/-- The first word has the register of the second one. -/
theorem run_word : run (sum.table.set 0 (sum.table.reg 1)) = false := by decide +kernel

end QED.FourLoop.GroupV.OtherFive.Host6.Refusals
