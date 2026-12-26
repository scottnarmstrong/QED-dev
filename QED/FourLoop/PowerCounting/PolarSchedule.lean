/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite cancellation of all contacts before integration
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

def anchored : Word t G → Bool
  | [] => false
  | e :: _ => e.port.isSome

/-- A layer consists of unmarked terms. Its contacts are precisely the
line placements for the next layer, including their multiplicities. -/
inductive Schedule : Words t G → List (Words t G) → Prop
  | done : Schedule [] []
  | step (U : Words t G) {A : Words t G} {L : List (Words t G)}
    (line : A = U.flatMap cuts) (anchor : U.all anchored = true)
    (more : Schedule (U.flatMap contacts) L) : Schedule A (U::L)

def primitive (P : Params) (D : Ct) (B : Env t G d s) :
    List (Words t G) → Loops (t+1) → ℂ
  | [],_ => 0
  | U::L,x => groupValue P D B U x + (-coupling P D) * primitive P D B L x

variable (hp : Regulated P) (hu : Uniform (flavors P) D 3) (B : Env t G d s)
    (x : Loops (t+1)) (z : ℝ)
include hp hu

theorem group_probe (U : Words t G) :
    ProbeDeriv P (fun a => groupValue P D B U (shift x a))
      (groupValue P D B (U.flatMap cuts) (shift x z) +
        coupling P D * groupValue P D B (U.flatMap contacts) (shift x z)) z := by
  induction U with
  | nil =>
    simp only [List.flatMap_nil,zero_group,mul_zero,add_zero]
    exact ProbeDeriv.zero P z
  | cons w U ih =>
    simp only [cons_group,List.flatMap_cons,append_group,mul_add]
    rw [add_add_add_comm]
    exact (total_probe B x hp hu z w).add ih

theorem telescope {A : Words t G} {L : List (Words t G)} (h : Schedule A L) :
    ProbeDeriv P (fun a => primitive P D B L (shift x a)) (groupValue P D B A (shift x z)) z := by
  induction h with
  | done => exact ProbeDeriv.zero P z
  | step U line _ _ ih =>
    have hh := (group_probe hp hu B x z U).add (ih.scale (-coupling P D))
    rw [neg_mul,add_neg_cancel_right,← line] at hh
    exact hh

theorem derivative {A : Words t G} {L : List (Words t G)} (h : Schedule A L) :
    HasDerivAt (fun a => -(P.e:ℂ) * primitive P D B L (shift x a))
      (groupValue P D B A (shift x z)) z :=
  (telescope hp hu B x z h).unpack

end
end QED.PowerCounting.Polarization
end
