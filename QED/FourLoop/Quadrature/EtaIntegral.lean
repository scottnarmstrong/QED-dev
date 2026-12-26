/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.IntMoment
public import QED.Polylog.ConstBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric integral representation of ordinary integer zeta values
-/

@[expose] public section
open Real MeasureTheory Set Filter Topology QFT.IntSeries QED.Polylog
namespace QFT.MomentBounds
noncomputable section

def series (k : ℕ) (z : ℝ) := HasSum (fun n : ℕ => 1 / ((n:ℝ)+1)^(k+1)) z

def geom (k : ℕ) (a s : ℝ) := s^k * exp (-(a*s)) / (1-exp (-(a*s)))

def element (k : ℕ) (a : ℝ) (n : ℕ) (s : ℝ) :=
  s^k * exp (-((a*((n:ℝ)+1))*s))

theorem integrals {k : ℕ} {z a : ℝ} (hz : series k z) (ha : 0 < a) :
    (∫ s : ℝ in Ioi 0, geom k a s) = ((k.factorial:ℝ) / a^(k+1)) * z := by
  have he (n : ℕ) : IntegrableOn (element k a n) (Ioi 0) :=
    FiveMass.gamma_finite k (by positivity : 0 < a * ((n:ℝ)+1))
  have ht : HasSum (fun n => ∫ s in Ioi (0:ℝ), element k a n s)
      ((k.factorial:ℝ) / a^(k+1) * z) := by
    have h := HasSum.mul_left ((k.factorial:ℝ) / a^(k+1)) hz
    refine h.congr_fun fun n => ?_
    rw [show element k a n = fun s => s^k * exp (-((a*((n:ℝ)+1))*s)) by rfl,
      FiveMass.gamma_power k (by positivity),mul_pow]
    field_simp
  have hn : Summable (fun n => ∫ s in Ioi (0:ℝ), ‖element k a n s‖) := by
    refine ht.summable.congr fun n => ?_
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    change 0 < s at hs
    dsimp only
    rw [Real.norm_eq_abs,abs_of_nonneg]
    unfold element
    positivity
  rw [← ht.tsum_eq,integral_tsum_of_summable_integral_norm he hn]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  change 0 < s at hs
  have hr : |exp (-(a*s))| < 1 := by
    rw [abs_of_pos (exp_pos _),exp_lt_one_iff]; exact neg_neg_of_pos (by positivity)
  rw [geom,div_eq_mul_inv,← ((hasSum_geometric_of_abs_lt_one hr).mul_left
    (s^k * exp (-(a*s)))).tsum_eq]
  apply tsum_congr
  intro n
  rw [element,← exp_nat_mul,mul_assoc,← exp_add]
  congr 2
  ring

end
end QFT.MomentBounds
end
