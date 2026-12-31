module

public import QED.FourLoop.MuonTau.IaStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Real finite quadrature rules for the three I(a) columns -/

@[expose] public section

open MeasureTheory Set Complex
open QED.Quadrature.Strip

namespace QED.FourLoop.MuonTau

noncomputable section

/-- A triple insertion at one outer trapezoid node, including its weight. -/
def tripleNode (a b c : ℝ) (j : ℤ) : ℝ :=
  let x := logistic ((j : ℝ) / 11)
  (1 / 11) * x * (1 - x) ^ 2 * bubble a x * bubble b x * bubble c x

/-- The finite trapezoid sum for one ordered three-bubble product. -/
def tripleGrid (a b c : ℝ) : ℝ := ∑ j ∈ Finset.Icc (-638 : ℤ) 748, tripleNode a b c j

private theorem tripleGrid_cast (a b c : ℝ) : Complex.ofReal (tripleGrid a b c) =
    finiteRule (stripTriple a b c) (1 / 11) 638 748 := by
  rw [finiteRule_eq]
  unfold tripleGrid
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show (1 / 11 : ℂ) * (j : ℂ) = (((j : ℝ) / 11 : ℝ) : ℂ) by push_cast; ring, stripTriple_real]
  unfold tripleNode
  push_cast
  ring

/-- The real finite-rule error for one ordered triple of insertions. -/
theorem tripleGrid_error {a b c : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1) :
    |tripleGrid a b c - (∫ x in (0 : ℝ)..1, (1 - x) * bubble a x * bubble b x * bubble c x)| ≤ 1e-24 := by
  have h := triple_rule_error ha hb hc
  rw [← tripleGrid_cast, ← ofReal_sub, norm_real, Real.norm_eq_abs] at h
  exact h

/-- The finite rule for the single-species I(a) column. -/
def singleIaGrid (y : ℝ) : ℝ :=
  3 * tripleGrid 1 1 y + 3 * tripleGrid 1 y y + tripleGrid y y y

/-- The finite rule for the mixed I(a) column. -/
def mixedIaGrid (y z : ℝ) : ℝ :=
  6 * tripleGrid 1 y z + 3 * tripleGrid y y z + 3 * tripleGrid y z z

private theorem integral_singleIa_split {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    singleIa y = 3 * (∫ x in (0 : ℝ)..1, (1 - x) * bubble 1 x * bubble 1 x * bubble y x) +
      3 * (∫ x in (0 : ℝ)..1, (1 - x) * bubble 1 x * bubble y x * bubble y x) +
      (∫ x in (0 : ℝ)..1, (1 - x) * bubble y x * bubble y x * bubble y x) := by
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((integrable_bubble_triple h1 h1 hy).const_mul 3)
      ((integrable_bubble_triple h1 hy hy).const_mul 3),
    ← intervalIntegral.integral_add (((integrable_bubble_triple h1 h1 hy).const_mul 3).add
      ((integrable_bubble_triple h1 hy hy).const_mul 3)) (integrable_bubble_triple hy hy hy)]
  exact intervalIntegral.integral_congr fun x _ => by ring

private theorem integral_mixedIa_split {y z : ℝ} (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    mixedIa y z = 6 * (∫ x in (0 : ℝ)..1, (1 - x) * bubble 1 x * bubble y x * bubble z x) +
      3 * (∫ x in (0 : ℝ)..1, (1 - x) * bubble y x * bubble y x * bubble z x) +
      3 * (∫ x in (0 : ℝ)..1, (1 - x) * bubble y x * bubble z x * bubble z x) := by
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((integrable_bubble_triple h1 hy hz).const_mul 6)
      ((integrable_bubble_triple hy hy hz).const_mul 3),
    ← intervalIntegral.integral_add (((integrable_bubble_triple h1 hy hz).const_mul 6).add
      ((integrable_bubble_triple hy hy hz).const_mul 3)) ((integrable_bubble_triple hy hz hz).const_mul 3)]
  exact intervalIntegral.integral_congr fun x _ => by ring

/-- The certified outer quadrature error for a single-species I(a) coefficient. -/
theorem singleIaGrid_error {y : ℝ} (hy : y ∈ Set.Icc 0 1) : |singleIaGrid y - singleIa y| ≤ 7e-24 := by
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hA := abs_le.mp (tripleGrid_error h1 h1 hy)
  have hB := abs_le.mp (tripleGrid_error h1 hy hy)
  have hC := abs_le.mp (tripleGrid_error hy hy hy)
  rw [singleIaGrid, integral_singleIa_split hy, abs_le]
  constructor <;> linarith [hA.1, hA.2, hB.1, hB.2, hC.1, hC.2]

/-- The certified outer quadrature error for the mixed I(a) coefficient. -/
theorem mixedIaGrid_error {y z : ℝ} (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    |mixedIaGrid y z - mixedIa y z| ≤ 12e-24 := by
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hA := abs_le.mp (tripleGrid_error h1 hy hz)
  have hB := abs_le.mp (tripleGrid_error hy hy hz)
  have hC := abs_le.mp (tripleGrid_error hy hz hz)
  rw [mixedIaGrid, integral_mixedIa_split hy hz, abs_le]
  constructor <;> linarith [hA.1, hA.2, hB.1, hB.2, hC.1, hC.2]

end
end QED.FourLoop.MuonTau
end
