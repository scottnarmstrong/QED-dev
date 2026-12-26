/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two local projections of the triply dressed photon
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)

def reg3 (T a b x : ℝ) := x^2 * line3 1 √a √b T (shellArg 1 x)

def shell3 (T a b : ℝ) := ∫ x in (0:ℝ)..1,
  x * deriv (fun s => s * line3 1 √a √b T s) (shellArg 1 x)

theorem restore (m p q T : ℝ) : line3 m √(p^2) √(q^2) T = line3 m p q T := by
  funext x
  simp only [line3,Real.sq_sqrt (sq_nonneg _)]

theorem integral_ladderSoft_coefficient_eq (p q T : ℝ) :
    (∫ Y in (0 : ℝ)..1, Y ^ 2 * line3 1 p q T (shellArg 1 Y)) =
      ∫ Y in (0 : ℝ)..1, reg3 T (p ^ 2) (q ^ 2) Y := by
  simp only [reg3, restore]

theorem shell3_eq_dressed_deriv {p q T : ℝ} (_hp : 0 < p) (_hq : 0 < q) (_hT : 0 < T) :
    shell3 T (p^2) (q^2) =
      ∫ x in (0:ℝ)..1, x * deriv (fun s => s * line3 1 p q T s) (shellArg 1 x) := by
  simp only [shell3,restore]

theorem integral_reg3_le {T a b : ℝ} (hc : 0 < T) (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ ∫ x in (0 : ℝ)..1, reg3 T a b x ∧
      ∫ x in (0 : ℝ)..1, reg3 T a b x ≤ 1 / (3 * T) := by
  have hp := sqrt_pos.mpr ha
  have hq := sqrt_pos.mpr (ha.trans_le hab)
  have hm : Measurable (reg3 T a b) := by
    apply Measurable.mul (measurable_id.pow_const (2 : ℕ))
    exact (measurable_line3 1 √a √b).comp (measurable_const.prodMk (measurable_shellArg 1))
  have hb (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      0 ≤ reg3 T a b x ∧ reg3 T a b x ≤ x^2 / T := by
    have hs := shellArg_nonneg 1 hx
    have hd := line3_le_single one_pos hp (sqrt_le_sqrt hab) hc hs
    rw [one_pow,mul_one] at hd
    rw [reg3]
    refine ⟨mul_nonneg (sq_nonneg _) (line3_nonneg hp hq hc one_pos hs),?_⟩
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left (hd.trans
      (one_div_le_one_div_of_le hc (le_add_of_nonneg_left hs))) (sq_nonneg _)
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun x hx => (hb x hx).1,?_⟩
  have hi : IntervalIntegrable (fun x : ℝ => x^2/T) volume 0 1 :=
    (show Continuous (fun x : ℝ => x^2/T) by fun_prop).intervalIntegrable _ _
  have hj : IntervalIntegrable (reg3 T a b) volume 0 1 := by
    refine hi.mono_fun hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [uIoc_of_le zero_le_one] at hx
    obtain ⟨hl,hu⟩ := hb x (Ioc_subset_Icc_self hx)
    simpa only [Real.norm_of_nonneg hl,Real.norm_of_nonneg (hl.trans hu)] using hu
  refine (intervalIntegral.integral_mono_on zero_le_one hj hi fun x hx => (hb x hx).2).trans_eq ?_
  rw [intervalIntegral.integral_div,integral_pow]
  norm_num
  ring

end
end QED.ChainPilot.Cubic
end
