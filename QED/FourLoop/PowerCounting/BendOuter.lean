/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendInner
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power bounds on the translated contour at zero prescription
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}

def pack (t : ℝ) (y : Space) : Vec := Fin.cons t y

theorem components (t : ℝ) (y : Space) :
    |t| ≤ ‖pack t y‖ ∧ ‖y‖ ≤ ‖pack t y‖ := by
  constructor
  · simpa [pack,Real.norm_eq_abs] using norm_le_pi_norm (pack t y) 0
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
      simpa [pack] using norm_le_pi_norm (pack t y) i.succ

theorem pack_upper (t : ℝ) (y : Space) :
    (1+‖pack t y‖)^2 ≤ 3 * (1+‖y‖^2+t^2) := by
  have h : ‖pack t y‖ ≤ |t| + ‖y‖ := norm_cons_le t y
  calc
    _ ≤ (1+(|t|+‖y‖))^2 := pow_le_pow_left₀ (by positivity) (add_le_add_right h _) _
    _ ≤ _ := by nlinarith [sq_abs t, sq_nonneg (|t| - ‖y‖), sq_nonneg (1 - |t|),
                    sq_nonneg (1 - ‖y‖)]

theorem sq3_upper (y : Space) : sq3 y ≤ 3 * ‖y‖^2 := by
  have hi (i : Fin 3) : y i ^ 2 ≤ ‖y‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i) _
  simpa [sq3] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)

variable {δ b m ε : ℝ} {r q : Space}

theorem space_bound (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hg : δ * (1+‖r‖^2) ≤ sq3 (r+q) + m^2 - b^2) (hε : 0 ≤ ε)
    {M : ℝ} (hm : m^2 ≤ M^2) (t : ℝ) :
    (1+‖pack t r‖)^2 ≤ (18 / δ) * ‖denC M ε (mk (zeta*t+b) (r+q))‖ := by
  rw [pole_eq,div_mul_eq_mul_div,le_div_iff₀ hδ]
  have ha : δ*t^2 ≤ t^2 := by nlinarith [sq_nonneg t]
  linarith only [outer_bound hε (sq3 (r+q)+M^2) b t, ha,hm,hg,
    mul_le_mul_of_nonneg_left (pack_upper t r) hδ.le]

theorem outer_nz (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hg : δ * (1+‖r‖^2) ≤ sq3 (r+q) + m^2 - b^2) (hε : 0 ≤ ε)
    {M : ℝ} (hm : m^2 ≤ M^2) (t : ℝ) :
    denC M ε (mk (zeta*t+b) (r+q)) ≠ 0 := by
  intro he
  have h := space_bound hδ hδ' hg hε hm t
  rw [he,norm_zero,mul_zero] at h
  exact (not_lt_of_ge h (by positivity)).elim

theorem offset_bound (h : b^2 ≤ sq3 (r+q) + m^2) :
    |b| ≤ |m| + 2*(‖r‖+‖q‖) := by
  have hy : |b| ≤ |m| + 2*‖r+q‖ := by
    have hp := mul_nonneg (abs_nonneg m) (norm_nonneg (r+q))
    nlinarith [sq_abs m,sq_abs b,sq3_upper (r+q),sq_nonneg ‖r+q‖,
      norm_nonneg (r+q),abs_nonneg m]
  linarith [norm_add_le r q]

theorem linear_outer (h : b^2 ≤ sq3 (r+q) + m^2) (t : ℝ) :
    1 + ‖mk (zeta*t+b) (r+q)‖ ≤ (7+|m|+3*‖q‖) * (1+‖pack t r‖) := by
  have hi := components t r
  linarith only [linear_inner zeta_mem t b (r+q), norm_add_le r q,hi.1,hi.2,norm_nonneg (pack t r),
    offset_bound h, mul_nonneg (abs_nonneg m) (norm_nonneg (pack t r)),
    mul_nonneg (norm_nonneg q) (norm_nonneg (pack t r))]

end
end QED.PowerCounting
end
