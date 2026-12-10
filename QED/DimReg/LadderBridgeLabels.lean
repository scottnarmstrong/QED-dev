/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.TwoLoopRainbowFamily
public import QED.DimReg.LadderBridgeCounterterm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Scalar labels of the ladder numerator

The two Gaussian terms in `QED/DimReg/LadderBridgeNumerator.lean` can both be
written over an extra factor of `U³`. Their homogeneous numerator degrees
are six and five, respectively. Both terms therefore shift the scalar
dimension by six. The baseline label is `(2, 2, 1, 1)` in the rainbow
coordinate order. The coefficient includes the Gamma factors of the shifted
integer indices.

The label comparison expands just the rational numerator. The line
continuation of its integral is a separate step.
-/

public section

open scoped BigOperators

namespace QED.DimReg.LadderBridge

open QED.DimReg.LineCont QED.DimReg.TwoLoopRainbow

/-- A monomial's coefficients in ε and the four Schwinger powers. -/
abbrev LadderMonomial := (Fin 4 → ℚ) × (Fin 4 → ℕ)

/-- Evaluates the dimensional coefficient at `ε = 2 - d/2`. -/
@[expose] noncomputable def ladderMonomialCoeff (d : ℂ) (m : LadderMonomial) : ℂ :=
  ∑ i : Fin 4, (m.1 i : ℂ) * ladderEpsilon d ^ i.val

/-- Raises the four positive scalar indices by the powers from the numerator. -/
@[expose] def ladderScalarLabel (m : LadderMonomial) : Fin 4 → ℤ :=
  fun i => (![2, 2, 1, 1] : Fin 4 → ℤ) i + m.2 i

/-- Evaluation of a homogeneous numerator table. -/
@[expose] noncomputable def ladderEvalMonomials (L : List LadderMonomial)
    (d : ℂ) (z : Fin 4 → ℝ) : ℂ :=
  (L.map fun m => ladderMonomialCoeff d m * ∏ i : Fin 4, (z i : ℂ) ^ m.2 i).sum

/-- The determinant of the rainbow loop matrix. -/
@[expose] def ladderU (A Y a B : ℝ) : ℝ := (Y + B) * (A + a) + Y * B

/-- The cubic on-shell Symanzik polynomial of the rainbow. -/
@[expose] def ladderF (A Y a B : ℝ) : ℝ :=
  (A + a) * Y ^ 2 + (Y + B) * A ^ 2 + 2 * A * Y * B + Y ^ 2 * B

/-- The loop shift of the inner electron pair at zero momentum transfer. -/
@[expose] noncomputable def ladderInnerShift (A Y a B : ℝ) : ℝ :=
  (Y * (A + a + B) + B * A) / ladderU A Y a B

/-- The loop shift of the outer electron pair at zero momentum transfer. -/
@[expose] noncomputable def ladderOuterShift (A Y a B : ℝ) : ℝ :=
  ((Y + B) * A + Y * B) / ladderU A Y a B

/-- The homogeneous numerator monomials of the nopair term. -/
@[expose] def ladderMonomialsNoPair : List LadderMonomial := [
  (![0, 1/2, 0, 0], ![3, 3, 0, 0]),
  (![0, 3/2, 0, 0], ![3, 2, 0, 1]),
  (![0, 3/2, 0, 0], ![3, 1, 0, 2]),
  (![0, 1/2, 0, 0], ![3, 0, 0, 3]),
  (![1/2, (-1), 0, 0], ![2, 3, 1, 0]),
  (![0, 3/2, 0, 0], ![2, 3, 0, 1]),
  (![0, 3, 0, 0], ![2, 2, 0, 2]),
  (![(-3/2), 3, 0, 0], ![2, 1, 1, 2]),
  (![0, 3/2, 0, 0], ![2, 1, 0, 3]),
  (![(-1), 2, 0, 0], ![2, 0, 1, 3]),
  (![1/2, (-5/2), 0, 0], ![1, 3, 2, 0]),
  (![1, (-2), 0, 0], ![1, 3, 1, 1]),
  (![0, 3/2, 0, 0], ![1, 3, 0, 2]),
  (![1/2, (-11/2), 0, 0], ![1, 2, 2, 1]),
  (![(-1), 2, 0, 0], ![1, 2, 1, 2]),
  (![0, 3/2, 0, 0], ![1, 2, 0, 3]),
  (![(-1), (-3), 0, 0], ![1, 1, 2, 2]),
  (![(-2), 4, 0, 0], ![1, 1, 1, 3]),
  (![(-1), 0, 0, 0], ![1, 0, 2, 3]),
  (![0, (-1), 0, 0], ![0, 3, 3, 0]),
  (![1/2, (-5/2), 0, 0], ![0, 3, 2, 1]),
  (![1/2, (-1), 0, 0], ![0, 3, 1, 2]),
  (![0, 1/2, 0, 0], ![0, 3, 0, 3]),
  (![(-1), (-1), 0, 0], ![0, 2, 3, 1]),
  (![0, (-3), 0, 0], ![0, 2, 2, 2]),
  (![(-1), 2, 0, 0], ![0, 2, 1, 3]),
  (![(-1), 0, 0, 0], ![0, 1, 3, 2]),
  (![(-1), 0, 0, 0], ![0, 1, 2, 3])
]

theorem ladderMonomialsNoPair_labels :
    ladderMonomialsNoPair.all (fun m => rainbowLabelOK (ladderScalarLabel m)) = true := by
  decide +kernel

theorem ladderMonomialsNoPair_degree (m : LadderMonomial)
    (hm : m ∈ ladderMonomialsNoPair) : ∑ i, m.2 i = 6 := by
  have h : ladderMonomialsNoPair.all
      (fun m => decide (((List.finRange 4).map m.2).sum = 6)) = true := by
    decide +kernel
  have h' := List.all_eq_true.mp h m hm
  simpa only [decide_eq_true_eq, QED.DimReg.Sector.sum_map_finRange] using h'

/-- The homogeneous numerator monomials of the onepair term. -/
@[expose] def ladderMonomialsOnePair : List LadderMonomial := [
  (![0, 1/2, (-1), 1/2], ![3, 2, 0, 0]),
  (![0, 1, (-2), 1], ![3, 1, 0, 1]),
  (![0, 1/2, (-1), 1/2], ![3, 0, 0, 2]),
  (![0, 0, 0, 1/2], ![2, 3, 0, 0]),
  (![1/2, (-1/2), (-1/2), 1/2], ![2, 2, 1, 0]),
  (![0, 7/2, (-7/2), 2], ![2, 2, 0, 1]),
  (![1, (-1), (-1), 1], ![2, 1, 1, 1]),
  (![0, 6, (-5), 3/2], ![2, 1, 0, 2]),
  (![1/2, (-1/2), (-1/2), 1/2], ![2, 0, 1, 2]),
  (![0, 5/2, (-3/2), 0], ![2, 0, 0, 3]),
  (![0, 0, 0, 1], ![1, 3, 1, 0]),
  (![0, 0, 0, 1], ![1, 3, 0, 1]),
  (![1/2, (-1), 1/2, 0], ![1, 2, 2, 0]),
  (![11/2, (-15/2), 1, 2], ![1, 2, 1, 1]),
  (![0, 11/2, (-4), 3/2], ![1, 2, 0, 2]),
  (![1, (-2), 1, 0], ![1, 1, 2, 1]),
  (![11/2, (-7), (-1/2), 1], ![1, 1, 1, 2]),
  (![0, 5, (-3), 0], ![1, 1, 0, 3]),
  (![1/2, (-1), 1/2, 0], ![1, 0, 2, 2]),
  (![0, 1/2, (-3/2), 0], ![1, 0, 1, 3]),
  (![0, 0, 0, 1/2], ![0, 3, 2, 0]),
  (![0, 0, 0, 1], ![0, 3, 1, 1]),
  (![0, 0, 0, 1/2], ![0, 3, 0, 2]),
  (![5, (-19/2), 3, 1/2], ![0, 2, 2, 1]),
  (![5, (-7), 3/2, 1/2], ![0, 2, 1, 2]),
  (![0, 5/2, (-3/2), 0], ![0, 2, 0, 3]),
  (![5, (-23/2), 3, 0], ![0, 1, 2, 2]),
  (![0, 1/2, (-3/2), 0], ![0, 1, 1, 3]),
  (![0, (-2), 0, 0], ![0, 0, 2, 3])
]

theorem ladderMonomialsOnePair_labels :
    ladderMonomialsOnePair.all (fun m => rainbowLabelOK (ladderScalarLabel m)) = true := by
  decide +kernel

theorem ladderMonomialsOnePair_degree (m : LadderMonomial)
    (hm : m ∈ ladderMonomialsOnePair) : ∑ i, m.2 i = 5 := by
  have h : ladderMonomialsOnePair.all
      (fun m => decide (((List.finRange 4).map m.2).sum = 5)) = true := by
    decide +kernel
  have h' := List.all_eq_true.mp h m hm
  simpa only [decide_eq_true_eq, QED.DimReg.Sector.sum_map_finRange] using h'

theorem ladderEvalMonomialsNoPair (d : ℂ) {A Y a B : ℝ}
    (hU : ladderU A Y a B ≠ 0) :
    ladderEvalMonomials ladderMonomialsNoPair d ![A, Y, a, B] =
      (ladderU A Y a B : ℂ) ^ 3 * ladderNumeratorNoPair d
        (ladderInnerShift A Y a B) (ladderOuterShift A Y a B) := by
  have hz : (ladderU A Y a B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU
  simp only [ladderEvalMonomials, ladderMonomialsNoPair, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, ladderMonomialCoeff, Fin.sum_univ_four, Fin.prod_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, ladderNumeratorNoPair,
    ladderInnerShift, ladderOuterShift]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by rfl]
  push_cast
  field_simp
  unfold ladderU
  push_cast
  ring

theorem ladderEvalMonomialsOnePair (d : ℂ) {A Y a B : ℝ}
    (hU : ladderU A Y a B ≠ 0) :
    ladderEvalMonomials ladderMonomialsOnePair d ![A, Y, a, B] =
      (ladderU A Y a B : ℂ) ^ 3 * ladderNumeratorOnePair d
        (ladderInnerShift A Y a B) (ladderOuterShift A Y a B)
        ((Y + B) / ladderU A Y a B) (B / ladderU A Y a B) ((A + a + B) / ladderU A Y a B) := by
  have hz : (ladderU A Y a B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU
  simp only [ladderEvalMonomials, ladderMonomialsOnePair, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, ladderMonomialCoeff, Fin.sum_univ_four, Fin.prod_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, ladderNumeratorOnePair,
    ladderInnerShift, ladderOuterShift]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by rfl]
  push_cast
  field_simp
  unfold ladderU
  push_cast
  ring


/-- One shifted scalar contribution, with the integer Gamma factors restored. -/
@[expose] noncomputable def ladderScalarTerm (d : ℂ) (m : LadderMonomial) : ℂ :=
  ladderMonomialCoeff d m *
    (∏ i : Fin 4, (((ladderScalarLabel m i - 1).toNat.factorial : ℕ) : ℂ)) *
    rainbowFamily.val (ladderScalarLabel m) (d + 6)

/-- The continued, projected DR ladder graph and its on-shell vertex counterterm. -/
@[expose] noncomputable def ladderLabelCombination (d : ℂ) : ℂ :=
  (4 * Real.pi : ℂ) ^ (4 - d) *
      ((ladderMonomialsNoPair.map (ladderScalarTerm d)).sum +
        (ladderMonomialsOnePair.map (ladderScalarTerm d)).sum) +
    delta1DR d * OneLoopBridge.pauliDRFamily d

end QED.DimReg.LadderBridge
