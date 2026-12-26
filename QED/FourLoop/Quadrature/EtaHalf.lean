/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.EtaIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The same gamma integral for all polylogarithms at one half
-/

@[expose] public section
open Real MeasureTheory Set Filter Topology QFT.IntSeries QED.Polylog
namespace QFT.MomentBounds
noncomputable section

def half (k : ℕ) (s : ℝ) := s^k * exp (-s) / (2-exp (-s))

theorem integrate_half (k : ℕ) :
    (∫ s : ℝ in Ioi 0, half k s) = k.factorial * Li (k+1) (1/2) := by
  let c := (1:ℝ)/2
  have hc : 0 < c := by norm_num [c]
  have hc1 : c < 1 := by norm_num [c]
  let f := fun (n : ℕ) s => c^(n+1) * element k 1 n s
  have he (n : ℕ) : IntegrableOn (f n) (Ioi 0) :=
    (FiveMass.gamma_finite k (by positivity : 0 < 1 * ((n:ℝ)+1))).const_mul _
  have ht : HasSum (fun n => ∫ s in Ioi (0:ℝ), f n s)
      ((k.factorial:ℝ) * Li (k+1) (1/2)) := by
    have hu := (summable_Li_of_abs_lt_one (k+1)
      (show |c| < 1 by rw [abs_of_pos hc]; exact hc1)).hasSum
    refine (HasSum.mul_left (k.factorial:ℝ) hu).congr_fun fun n => ?_
    dsimp only [f,element]
    rw [integral_const_mul,FiveMass.gamma_power k (by positivity),one_mul]
    ring
  have hn : Summable (fun n => ∫ s in Ioi (0:ℝ), ‖f n s‖) := by
    refine ht.summable.congr fun n => ?_
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    change 0 < s at hs
    dsimp only [f,element]
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [← ht.tsum_eq,integral_tsum_of_summable_integral_norm he hn]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  change 0 < s at hs
  have hu : exp (-s) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hr : |c * exp (-s)| < 1 := by
    rw [abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_right hc.le hu.le).trans_lt hc1
  have hz : 1 - c * exp (-s) ≠ 0 := by linarith [le_abs_self (c * exp (-s))]
  have hr' : 2 - exp (-s) ≠ 0 := by linarith
  have hu' : half k s = c * (s^k * exp (-s)) * (1-c*exp (-s))⁻¹ := by
    rw [half,← div_eq_mul_inv, div_eq_div_iff hr' hz]
    dsimp only [c]
    ring
  rw [hu',← ((hasSum_geometric_of_abs_lt_one hr).mul_left
    (c * (s^k * exp (-s)))).tsum_eq]
  apply tsum_congr
  intro n
  dsimp only [f,element]
  rw [mul_pow,← exp_nat_mul,pow_succ,one_mul,
    show -(((n:ℝ)+1)*s) = -s + (n:ℝ) * -s by ring,exp_add]
  ring

end
end QFT.MomentBounds
end
