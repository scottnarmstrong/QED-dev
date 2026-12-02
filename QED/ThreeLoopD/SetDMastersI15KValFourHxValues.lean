/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI15KValFourHxAlgebra
import QED.Polylog.HPLValues
import QED.Polylog.HPLValues3
import QED.Polylog.HPLValues4
import QED.Polylog.HPLValuesAlt4
import QED.Polylog.HPLValuesTrailing
import QED.Polylog.Landen

/-!
# Endpoint constants for the fourth-order I15 signed slice

The finite table holds the convergent values used by the transport recurrence.
Each entry uses the matching HPL endpoint theorem in the polylogarithm library.
Shuffle regularization computes the constants of words with a leading pole.
-/

public section

open Real QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopD

private def i15Hx4ConstantTable :
    List ((w : List Letter) ×
      { p : I15Hx4ConstantPolynomial // i15Hx4ConstantValue p = hpl w 1 }) :=
  [
    ⟨[], [(1, [])], by simp [i15Hx4ConstantValue]⟩,
    ⟨[.negOne],
      [(1, [.logTwo])], by
        rw [hpl_negOne_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]⟩,
    ⟨[.zero],
      [], by
        rw [hpl_zero_at_one]
        simp [i15Hx4ConstantValue]⟩,
    ⟨[.negOne, .negOne],
      [(1/2, [.logTwo, .logTwo])], by
        rw [hpl_negOne_negOne_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.negOne, .one],
      [(1/12, [.piSq]),
       (-1/2, [.logTwo, .logTwo])], by
        rw [hpl_negOne_one_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.negOne, .zero],
      [(-1/12, [.piSq])], by
        rw [hpl_negOne_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.zero, .negOne],
      [(1/12, [.piSq])], by
        rw [hpl_zero_negOne_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.zero, .one],
      [(1/6, [.piSq])], by
        rw [hpl_zero_one_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.zero, .zero],
      [], by
        rw [hpl_zero_zero_at_one]
        simp [i15Hx4ConstantValue]⟩,
    ⟨[.negOne, .negOne, .zero],
      [(-1/12, [.piSq, .logTwo]),
       (1/8, [.zetaThree])], by
        rw [hpl_negOne_negOne_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.negOne, .one, .zero],
      [(1/12, [.piSq, .logTwo]),
       (-1, [.zetaThree])], by
        rw [hpl_negOne_one_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.negOne, .zero, .one],
      [(1/6, [.piSq, .logTwo]),
       (-5/8, [.zetaThree])], by
        rw [hpl_negOne_zero_one_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.negOne, .zero, .zero],
      [(3/4, [.zetaThree])], by
        rw [hpl_negOne_zero_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]⟩,
    ⟨[.zero, .negOne, .zero],
      [(-3/2, [.zetaThree])], by
        rw [hpl_zero_negOne_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]⟩,
    ⟨[.zero, .one, .one],
      [(1, [.zetaThree])], by
        rw [hpl_zero_one_one_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]⟩,
    ⟨[.zero, .one, .zero],
      [(-2, [.zetaThree])], by
        rw [hpl_zero_one_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]⟩,
    ⟨[.zero, .zero, .one],
      [(1, [.zetaThree])], by
        rw [hpl_zero_zero_one_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]⟩,
    ⟨[.zero, .zero, .zero],
      [], by
        rw [hpl_zero_zero_zero_at_one]
        simp [i15Hx4ConstantValue]⟩,
    ⟨[.negOne, .negOne, .negOne, .zero],
      [(-1/90, [.piSq, .piSq]),
       (-1/12, [.piSq, .logTwo, .logTwo]),
       (1/24, [.logTwo, .logTwo, .logTwo, .logTwo]),
       (1, [.logTwo, .zetaThree]),
       (1, [.liFourHalf])], by
        rw [hpl_negOne_negOne_negOne_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.negOne, .negOne, .one, .zero],
      [(-7/288, [.piSq, .piSq]),
       (-1/24, [.piSq, .logTwo, .logTwo]),
       (1/12, [.logTwo, .logTwo, .logTwo, .logTwo]),
       (13/8, [.logTwo, .zetaThree]),
       (2, [.liFourHalf])], by
        rw [hpl_negOne_negOne_one_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.negOne, .negOne, .zero, .one],
      [(1/480, [.piSq, .piSq]),
       (1/12, [.piSq, .logTwo, .logTwo]),
       (-5/8, [.logTwo, .zetaThree])], by
        rw [hpl_negOne_negOne_zero_one_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.negOne, .negOne, .zero, .zero],
      [(1/48, [.piSq, .piSq]),
       (1/12, [.piSq, .logTwo, .logTwo]),
       (-1/12, [.logTwo, .logTwo, .logTwo, .logTwo]),
       (-1, [.logTwo, .zetaThree]),
       (-2, [.liFourHalf])], by
        rw [hpl_negOne_negOne_zero_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.negOne, .one, .negOne, .zero],
      [(1/360, [.piSq, .piSq]),
       (1/24, [.piSq, .logTwo, .logTwo]),
       (-1, [.logTwo, .zetaThree])], by
        rw [hpl_negOne_one_negOne_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.negOne, .one, .one, .zero],
      [(-1/720, [.piSq, .piSq]),
       (-1/24, [.logTwo, .logTwo, .logTwo, .logTwo]),
       (1/8, [.logTwo, .zetaThree]),
       (-1, [.liFourHalf])], by
        rw [hpl_negOne_one_one_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.negOne, .one, .zero, .one],
      [(19/1440, [.piSq, .piSq]),
       (-1/24, [.piSq, .logTwo, .logTwo]),
       (-1/24, [.logTwo, .logTwo, .logTwo, .logTwo]),
       (-1/4, [.logTwo, .zetaThree]),
       (-1, [.liFourHalf])], by
        rw [hpl_negOne_one_zero_one_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.negOne, .one, .zero, .zero],
      [(19/1440, [.piSq, .piSq]),
       (-3/4, [.logTwo, .zetaThree])], by
        rw [hpl_negOne_one_zero_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.negOne, .zero, .negOne, .zero],
      [(-11/288, [.piSq, .piSq]),
       (-1/6, [.piSq, .logTwo, .logTwo]),
       (1/6, [.logTwo, .logTwo, .logTwo, .logTwo]),
       (2, [.logTwo, .zetaThree]),
       (4, [.liFourHalf])], by
        rw [hpl_negOne_zero_negOne_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.negOne, .zero, .one, .one],
      [(1/288, [.piSq, .piSq]),
       (1/24, [.piSq, .logTwo, .logTwo]),
       (-1/24, [.logTwo, .logTwo, .logTwo, .logTwo]),
       (1/8, [.logTwo, .zetaThree]),
       (-1, [.liFourHalf])], by
        rw [hpl_negOne_zero_one_one_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.negOne, .zero, .one, .zero],
      [(-17/480, [.piSq, .piSq]),
       (-1/6, [.piSq, .logTwo, .logTwo]),
       (1/6, [.logTwo, .logTwo, .logTwo, .logTwo]),
       (3/2, [.logTwo, .zetaThree]),
       (4, [.liFourHalf])], by
        rw [hpl_negOne_zero_one_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.negOne, .zero, .zero, .one],
      [(1/60, [.piSq, .piSq]),
       (1/12, [.piSq, .logTwo, .logTwo]),
       (-1/12, [.logTwo, .logTwo, .logTwo, .logTwo]),
       (-3/4, [.logTwo, .zetaThree]),
       (-2, [.liFourHalf])], by
        rw [hpl_negOne_zero_zero_one_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.negOne, .zero, .zero, .zero],
      [(-7/720, [.piSq, .piSq])], by
        rw [hpl_negOne_zero_zero_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.zero, .negOne, .negOne, .zero],
      [(-1/288, [.piSq, .piSq])], by
        rw [hpl_zero_negOne_negOne_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.zero, .negOne, .one, .zero],
      [(13/1440, [.piSq, .piSq]),
       (1/6, [.piSq, .logTwo, .logTwo]),
       (-1/6, [.logTwo, .logTwo, .logTwo, .logTwo]),
       (-4, [.liFourHalf])], by
        rw [hpl_zero_negOne_one_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.zero, .negOne, .zero, .one],
      [(1/480, [.piSq, .piSq])], by
        rw [hpl_zero_negOne_zero_one_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.zero, .negOne, .zero, .zero],
      [(7/240, [.piSq, .piSq])], by
        rw [hpl_zero_negOne_zero_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.zero, .one, .negOne, .zero],
      [(-11/480, [.piSq, .piSq]),
       (-1/6, [.piSq, .logTwo, .logTwo]),
       (1/6, [.logTwo, .logTwo, .logTwo, .logTwo]),
       (4, [.liFourHalf])], by
        rw [hpl_zero_one_negOne_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.zero, .one, .one, .one],
      [(1/90, [.piSq, .piSq])], by
        rw [hpl_zero_one_one_one_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.zero, .one, .one, .zero],
      [(-1/72, [.piSq, .piSq])], by
        rw [hpl_zero_one_one_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.zero, .one, .zero, .one],
      [(1/120, [.piSq, .piSq])], by
        rw [hpl_zero_one_zero_one_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.zero, .one, .zero, .zero],
      [(1/30, [.piSq, .piSq])], by
        rw [hpl_zero_one_zero_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.zero, .zero, .negOne, .zero],
      [(-7/240, [.piSq, .piSq])], by
        rw [hpl_zero_zero_negOne_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.zero, .zero, .one, .one],
      [(1/360, [.piSq, .piSq])], by
        rw [hpl_zero_zero_one_one_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.zero, .zero, .one, .zero],
      [(-1/30, [.piSq, .piSq])], by
        rw [hpl_zero_zero_one_zero_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.zero, .zero, .zero, .one],
      [(1/90, [.piSq, .piSq])], by
        rw [hpl_zero_zero_zero_one_at_one]
        norm_num [i15Hx4ConstantValue, I15Hx4Constant.value]
        ring⟩,
    ⟨[.zero, .zero, .zero, .zero],
      [], by
        rw [hpl_zero_zero_zero_zero_at_one]
        simp [i15Hx4ConstantValue]⟩
  ]

private def i15Hx4ConvergentConstants (w : List Letter) : I15Hx4ConstantPolynomial :=
  match i15Hx4ConstantTable.find? (fun p => p.1 == w) with
  | none => [(1, [.regular w])]
  | some p => p.2.val

private theorem i15Hx4_convergent_constants (w : List Letter) (hw : w.head? ≠ some .one) :
    i15Hx4ConstantValue (i15Hx4ConvergentConstants w) = hpl w 1 := by
  unfold i15Hx4ConvergentConstants
  split
  · simpa [i15Hx4ConstantValue, I15Hx4Constant.value] using hplReg_eq_hpl_one hw
  · rename_i p hp
    have he : p.1 = w := by simpa using List.find?_some hp
    rw [← he]
    exact p.2.property

/-- Rational expression for the shuffle-regularized constant of a harmonic word. -/
def i15Hx4RegConstants (w : List Letter) : I15Hx4ConstantPolynomial :=
  (regExpandWord w).flatMap fun t =>
    if t.2.1 = 0 then (i15Hx4ConvergentConstants t.2.2).map
      (fun p => (t.1 * p.1, p.2))
    else []

/-- The rational expression evaluates to the shuffle-regularized harmonic value. -/
theorem i15Hx4RegConstants_correct (w : List Letter) :
    i15Hx4ConstantValue (i15Hx4RegConstants w) = hplReg w := by
  unfold i15Hx4RegConstants hplReg evalExp
  have hh (t : ℚ × ℕ × List Letter) (ht : t ∈ regExpandWord w) :=
    i15Hx4_convergent_constants t.2.2 (head_ne_one_of_mem_regExpandWord w ht)
  generalize he : regExpandWord w = L at *
  clear he
  induction L with
  | nil => rfl
  | cons t L ih =>
    rw [List.flatMap_cons]
    have ht := hh t (List.mem_cons_self ..)
    have hL := ih (fun s hs => hh s (List.mem_cons_of_mem _ hs))
    simp only [i15Hx4ConstantValue, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at hL ⊢
    rw [hL]
    congr 1
    by_cases hz : t.2.1 = 0
    · simp only [ite_eq_left hz, List.map_map, Function.comp_def, Rat.cast_mul, mul_assoc]
      rw [List.sum_map_mul_left]
      simp only [hz, pow_zero, one_mul]
      rw [← ht]
      rfl
    · simp [hz, zero_pow hz]

end QED.ThreeLoopD
