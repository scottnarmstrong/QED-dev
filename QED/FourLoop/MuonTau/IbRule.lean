module

public import QED.FourLoop.MuonTau.IbStrip
public import QED.FourLoop.MuonTau.IaRule
import Mathlib.Tactic.Ring

/-! # Real finite quadrature rules for group I(b) -/

@[expose] public section

open Complex MeasureTheory Set
open QED.Quadrature.Strip

namespace QED.FourLoop.MuonTau

noncomputable section

/-- The real quadrature summand for a one- and a two-loop insertion. -/
def pairNode (a b : ℝ) (j : ℤ) : ℝ :=
  let x := logistic ((j:ℝ)/11)
  (1/11)*x*(1-x)^2*bubble a x*polarization b x

/-- The finite outer rule for an ordered product of insertions. -/
def pairGrid (a b : ℝ) : ℝ := ∑ j ∈ Finset.Icc (-638 : ℤ) 748, pairNode a b j

private theorem pairGrid_cast (a b : ℝ) : Complex.ofReal (pairGrid a b) =
    finiteRule (stripPair a b) (1/11) 638 748 := by
  rw [finiteRule_eq]
  unfold pairGrid
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show (1/11:ℂ)*(j:ℂ) = (((j:ℝ)/11:ℝ):ℂ) by push_cast; ring, stripPair_real]
  unfold pairNode
  push_cast
  ring

/-- Error for a single ordered product. -/
theorem pairGrid_error {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    |pairGrid a b - (∫ x in (0:ℝ)..1, (1-x)*bubble a x*polarization b x)| ≤ 2e-23 := by
  have h := pair_rule_error ha hb
  rw [← pairGrid_cast, ← ofReal_sub,norm_real, Real.norm_eq_abs] at h
  exact h

/-- The finite rule for a single heavy species in group I(b). -/
def singleIbGrid (y : ℝ) : ℝ := 2*(pairGrid 1 y + pairGrid y 1 + pairGrid y y)

/-- The finite rule for both heavy species in group I(b). -/
def mixedIbGrid (y z : ℝ) : ℝ := 2*(pairGrid y z + pairGrid z y)

private theorem singleIb_split {y : ℝ} (hy : y ∈ Icc 0 1) :
    singleIb y = 2*((∫ x in (0:ℝ)..1, (1-x)*bubble 1 x*polarization y x) +
      (∫ x in (0:ℝ)..1, (1-x)*bubble y x*polarization 1 x) +
      (∫ x in (0:ℝ)..1, (1-x)*bubble y x*polarization y x)) := by
  have h1 : (1:ℝ) ∈ Icc 0 1 := by norm_num
  rw [← intervalIntegral.integral_add (integrable_bubble_polarization (z := y) h1) (integrable_bubble_polarization (z := 1) hy),
    ← intervalIntegral.integral_add ((integrable_bubble_polarization (z := y) h1).add (integrable_bubble_polarization (z := 1) hy))
      (integrable_bubble_polarization (z := y) hy),
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x hx => by ring

private theorem mixedIb_split {y z : ℝ} (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    mixedIb y z = 2*((∫ x in (0:ℝ)..1, (1-x)*bubble y x*polarization z x) +
      (∫ x in (0:ℝ)..1, (1-x)*bubble z x*polarization y x)) := by
  rw [← intervalIntegral.integral_add (integrable_bubble_polarization (z := z) hy) (integrable_bubble_polarization (z := y) hz),
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x hx => by ring

/-- Outer error for the single-species column in group I(b). -/
theorem singleIbGrid_error {y : ℝ} (hy : y ∈ Icc 0 1) : |singleIbGrid y - singleIb y| ≤ 12e-23 := by
  have h1 : (1:ℝ) ∈ Icc 0 1 := by norm_num
  have ha := abs_le.mp (pairGrid_error h1 hy)
  have hb := abs_le.mp (pairGrid_error hy h1)
  have hc := abs_le.mp (pairGrid_error hy hy)
  rw [singleIbGrid, singleIb_split hy, abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]

/-- Outer error for the mixed column in group I(b). -/
theorem mixedIbGrid_error {y z : ℝ} (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    |mixedIbGrid y z - mixedIb y z| ≤ 8e-23 := by
  have ha := abs_le.mp (pairGrid_error hy hz)
  have hb := abs_le.mp (pairGrid_error hz hy)
  rw [mixedIbGrid, mixedIb_split hy hz, abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1,hb.2]

end
end QED.FourLoop.MuonTau
end
