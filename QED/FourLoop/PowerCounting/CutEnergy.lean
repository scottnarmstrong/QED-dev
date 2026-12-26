/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.CutSolve
public import QED.FourLoop.PowerCounting.BendVirtual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Triangle inequality for the minimum energy on a cut
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Network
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

def energy (m : ℝ) (y : Space) := Real.sqrt (sq3 y + m^2)

theorem energy_nonneg (m : ℝ) (y : Space) : 0 ≤ energy m y := Real.sqrt_nonneg _

theorem energy_sq (m : ℝ) (y : Space) : energy m y ^ 2 = sq3 y + m^2 :=
  Real.sq_sqrt (add_nonneg (sq3_nonneg _) (sq_nonneg _))

theorem energy_add (m t : ℝ) (y v : Space) :
    energy (m+t) (y+v) ≤ energy m y + energy t v := by
  have he : project y v + m*t ≤ energy m y * energy t v := by
    apply le_of_sq_le_sq _ (mul_nonneg (energy_nonneg _ _) (energy_nonneg _ _))
    rw [mul_pow,energy_sq,energy_sq]
    exact cauchy _ _ _ _
  apply le_of_sq_le_sq _ (add_nonneg (energy_nonneg _ _) (energy_nonneg _ _))
  have ha : sq3 (y+v) = sq3 y + 2*project y v + sq3 v := by
    simp only [sq3,project,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [add_sq (energy _ _) (energy _ _),energy_sq,energy_sq,energy_sq,ha]
  linarith

theorem energy_sum {E : Type} (U : Finset E) (m : E → ℝ) (y : E → Space) :
    energy (∑ e ∈ U, m e) (∑ e ∈ U, y e) ≤ ∑ e ∈ U, energy (m e) (y e) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [energy,sq3]
  | @insert e U h ih =>
    simp only [Finset.sum_insert h]
    exact (energy_add _ _ _ _).trans (add_le_add le_rfl ih)

theorem energy_scale {t : ℝ} (h : t = 1 ∨ t = -1 ∨ t = 0) (m : ℝ) (y : Space) :
    energy (|t| * m) (t • y) = |t| * energy m y := by
  rcases h with rfl|rfl|rfl <;> simp [energy,sq3]

theorem energy_strict (p : Vec) {m : ℝ} (hs : -m^2 < dot p p) :
    |p 0| < energy m (Fin.tail p) := by
  apply lt_of_pow_lt_pow_left₀ 2 (energy_nonneg _ _)
  rw [sq_abs,energy_sq]
  rw [virtuality] at hs
  linarith

end
end QED.PowerCounting.Network
end
