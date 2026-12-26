/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarShear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An absolutely integrable collection of placements integrates to zero
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Polarization
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.Graded QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.OrderNine
open QED.Numerical.Level QED.GradedProof.RPi4
open QED.PowerCounting.Frame
open Matrix QED.Dirac QED.OneLoop
open Wick (FermionVertex PhotonSlot VertexKind)
variable {N t G d s l : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}
variable {P : Params} {D : Ct} {g : Grading κ}
open Minkowski (dot dot_eq)
variable {B : Env t G d s} {w : Word t G}
variable {X : Layout C G d s w.length}
open QED.TwoLoop.Bridge QED.GradedProof
open scoped Matrix.Norms.Operator

def direction (t : ℕ) : Loops (t+1) := Fin.cons dir 0

def componentTwo (x : Loops (t+1)) : ℝ := x 0 2

theorem shift_eq (x : Loops (t+1)) (z : ℝ) : shift x z = x + z • direction t := by
  funext i
  cases i using Fin.cases with
  | zero => rw [shift_head];rfl
  | succ i => simp [shift,direction,Fin.tail]

theorem read_component (x : Loops (t+1)) (z : ℝ) :
    componentTwo (x + z • direction t) = componentTwo x + z := by
  rw [← shift_eq,componentTwo,shift_head,slide,Pi.add_apply,Pi.smul_apply,dir_two,
    smul_eq_mul,mul_one,componentTwo]

theorem vanishing (hp : Regulated P) (hu : Uniform (flavors P) D 3)
    {A : Words t G} {L : List (Words t G)} (hs : Schedule A L)
    (hi : Integrable (groupValue P D B A)) :
    (∫ x, groupValue P D B A x) = 0 := by
  let H (x : Loops (t+1)) (z : ℝ) := -(P.e:ℂ) * primitive P D B L (shift x z)
  refine zero_by_lines (direction t) componentTwo
    ((measurable_pi_apply 2).comp (measurable_pi_apply 0)) read_component hi H ?_ ?_ ?_
  · intro x z
    rw [← shift_eq]
    exact derivative hp hu B x z hs
  · intro x
    simpa only [H,mul_zero] using
      (primitive_limit Infinity.down hu B x hs).const_mul (-(P.e:ℂ))
  · intro x
    simpa only [H,mul_zero] using
      (primitive_limit Infinity.up hu B x hs).const_mul (-(P.e:ℂ))

end
end QED.PowerCounting.Polarization
end
