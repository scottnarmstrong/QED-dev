/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A time functional for all momenta below a given timelike threshold
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}

def energySq (A : ℝ) (p : Vec) := A + sq3 (Fin.tail p)

def adapted (A : ℝ) (p : Vec) : Space :=
  fun i => p 0 / energySq A p * Fin.tail p i

theorem sign_energy (ha : 0 < A) (p : Vec) : 0 < energySq A p :=
  add_pos_of_pos_of_nonneg ha (sq3_nonneg _)

theorem virtuality (p : Vec) : dot p p = sq3 (Fin.tail p) - p 0 ^ 2 := by
  rw [dot_eq,sq3,Fin.sum_univ_three]
  change _ = (p 1 ^ 2+p 2 ^ 2+p 3 ^ 2)-p 0 ^ 2
  ring

theorem metric_adapted (A : ℝ) (p : Vec) :
    sq3 (adapted A p) = (p 0 / energySq A p)^2 * sq3 (Fin.tail p) := by
  simp [sq3,adapted,mul_pow,Finset.mul_sum]

theorem virtual_energy (ha : 0 < A) (p : Vec) :
    residual (adapted A p) p = p 0 / energySq A p * A := by
  have he : project (adapted A p) (Fin.tail p) = p 0 / energySq A p * sq3 (Fin.tail p) := by
    simp [project,adapted,Finset.mul_sum,sq3,pow_two,mul_assoc]
  change p 0 - project (adapted A p) (Fin.tail p) = _
  rw [he]
  have hz := div_mul_cancel₀ (p 0) (sign_energy ha p).ne'
  calc
    _ = p 0 / energySq A p * (energySq A p - sq3 (Fin.tail p)) := by rw [mul_sub,hz]
    _ = _ := by rw [energySq,add_sub_cancel_right]

theorem virtual_slack (ha : 0 < A) (hp : -A < dot p p) :
    residual (adapted A p) p ^ 2 < (1-sq3 (adapted A p)) * A := by
  have he : p 0 ^ 2 < energySq A p := by rw [virtuality] at hp; unfold energySq;linarith
  have hx := sign_energy ha p
  have hh : (p 0 / energySq A p)^2 * energySq A p < 1 := by
    rw [div_pow,div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul,sq (energySq A p)]
    exact mul_lt_mul_of_pos_right he hx
  have hl := mul_lt_mul_of_pos_right hh ha
  rw [show energySq A p = A + sq3 (Fin.tail p) from rfl] at hl
  rw [virtual_energy ha,metric_adapted,mul_pow]
  unfold energySq
  linarith only [hl]

theorem adapted_future (ha : 0 < A) (hp : -A < dot p p) : 0 < 1-sq3 (adapted A p) :=
  pos_of_mul_pos_left ((sq_nonneg _).trans_lt (virtual_slack ha hp)) ha.le

end
end QED.PowerCounting
end
