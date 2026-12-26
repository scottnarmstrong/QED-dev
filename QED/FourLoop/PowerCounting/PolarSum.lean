/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarCuts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Ward derivative after flavor, spin and Lorentz sums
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

def shift (x : Loops (t+1)) (a : ℝ) : Loops (t+1) :=
  Fin.cons (slide (x 0) a) (Fin.tail x)

theorem shift_head (x : Loops (t+1)) (a : ℝ) :
    shift x a 0 = slide (x 0) a := Fin.cons_zero _ _

theorem shift_tail (x : Loops (t+1)) (a : ℝ) :
    Fin.tail (shift x a) = Fin.tail x := by
  funext i
  exact Fin.cons_succ (α:=fun _ => Vec) (slide (x 0) a) (Fin.tail x) i

variable (P : Params) (D : Ct) (B : Env t G d s) (U : Words t G)
  (x : Loops (t+1))

def groupValue := (U.map fun w => total P D B w x).sum

theorem zero_group : groupValue P D B [] x = 0 := rfl

theorem cons_group (w : Word t G) :
    groupValue P D B (w::U) x = total P D B w x + groupValue P D B U x := by
  rw [groupValue,List.map_cons,List.sum_cons,groupValue]

theorem append_group (W : Words t G) :
    groupValue P D B (U++W) x = groupValue P D B U x + groupValue P D B W x := by
  simp only [groupValue,List.map_append,List.sum_append]

theorem expand_group :
    groupValue P D B U x = ∑ u, coefficient P u * ∑ y : Lor G,
      fixed P D B (Fin.tail x) u y.1 *
      (pieces (link P D (Fin.tail x) (x 0) u y.1) U).trace := by
  induction U with
  | nil => simp [pieces,zero_group]
  | cons a U ih =>
    rw [cons_group,ih]
    simp only [total,primary,pieces,List.map_cons,List.sum_cons,Matrix.trace_add,
      mul_add,Finset.sum_add_distrib]

variable {P D}

theorem total_probe (hp : Regulated P) (hu : Uniform (flavors P) D 3) (z : ℝ)
    (w : Word t G) :
    ProbeDeriv P (fun a => total P D B w (shift x a))
      (groupValue P D B (cuts w) (shift x z) +
        coupling P D * groupValue P D B (contacts w) (shift x z)) z := by
  rw [expand_group,expand_group]
  simp only [total,shift_head,shift_tail,Finset.mul_sum,← Finset.sum_add_distrib]
  refine ProbeDeriv.sum fun u => ProbeDeriv.sum fun y => ?_
  rw [mul_left_comm (coupling P D),← mul_add]
  refine ProbeDeriv.scale _ ?_
  rw [mul_left_comm (coupling P D),← mul_add,← smul_eq_mul (coupling P D),← Matrix.trace_smul,← Matrix.trace_add]
  exact ProbeDeriv.scale _ (matrix_probe hp hu (Fin.tail x) (x 0) u y z w).trace

end
end QED.PowerCounting.Polarization
end
