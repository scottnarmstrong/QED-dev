/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneLaw
public import QED.FourLoop.PowerCounting.DiskMass
public import QED.GradedProof.VP2TensorForm
public import QED.TwoLoop.ReflCovarianceParam
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two external legs in the spin and tensor representations
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Source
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
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
open QED.PowerCounting.Frame Metric
open scoped Matrix.Norms.Operator
variable {U V W : Mat} {B K R : ℝ}
variable {g : Grading κ} {po pi : Fin nf → Vec} {q : Fin na → Vec}
open Plane
open QED.GradedProof QED.GradedProof.GEx2 QED.TwoLoop.ReflCovariance
variable {k : ℕ} {s a c b : ℝ}

def spinPair : Pair ≃ Pins 1 0 where
  toFun e := (![e.1],![e.2],![])
  invFun e := (e.1 0,e.2.1 0)
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun i => by rw [Subsingleton.elim i 0];rfl)
    (Prod.ext (funext fun i => by rw [Subsingleton.elim i 0];rfl)
      (funext fun i => i.elim0))

def lightPair : Pair ≃ Pins 0 2 where
  toFun e := (![],![],![e.1,e.2])
  invFun e := (e.2.2 0,e.2.2 1)
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun i => i.elim0)
    (Prod.ext (funext fun i => i.elim0)
      (funext fun i => by fin_cases i <;> rfl))

theorem spin_action (M : RealMat) (S T : Mat) (e b : Pair) :
    outer M S T (spinPair e) (spinPair b) = T e.1 b.1 * S b.2 e.2 := by
  simp [outer]
  rfl

theorem light_action (M : RealMat) (S T : Mat) (e b : Pair) :
    outer M S T (lightPair e) (lightPair b) = (M e.1 b.1 : ℂ) * (M e.2 b.2 : ℂ) := by
  simp [outer,Fin.prod_univ_two]
  rfl

theorem smul_singleton (p : Vec) (t : ℝ) : t • ![p] = ![t • p] := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

theorem smul_empty (t : ℝ) : t • (![] : Fin 0 → Vec) = ![] := funext fun i => i.elim0

theorem smul_two (p : Vec) (t : ℝ) : t • ![p,-p] = ![t • p,-(t • p)] := by
  funext i
  fin_cases i
  · rfl
  · exact smul_neg t p

theorem act_one (p : Vec) (M : RealMat) : act M ![p] = ![M *ᵥ p] := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

theorem act_empty (M : RealMat) : act M (![] : Fin 0 → Vec) = ![] := funext fun i => i.elim0

theorem act_two (p : Vec) (M : RealMat) : act M ![p,-p] = ![M *ᵥ p,-(M *ᵥ p)] := by
  funext i
  fin_cases i
  · rfl
  · exact Matrix.mulVec_neg p M

end
end QED.PowerCounting.Source
end
