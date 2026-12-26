/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex matrix variations inside one neighborhood of the identity
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Plane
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

def realPart (W : Mat) (r : ℝ) : RealMat :=
  Matrix.of fun i j => axis (W i) r j

def pencil (W : Mat) (z : ℂ) : Mat :=
  Matrix.of fun i j => liftAxis (W i) z j

theorem pencil_real (W : Mat) (r : ℝ) : pencil W r = cm (realPart W r) := by
  ext i j
  simp only [pencil,cm,realPart,Matrix.of_apply,Matrix.map_apply,axis_real,cv]

theorem pencil_end (W : Mat) : pencil W I = W := by
  ext i j
  simp only [pencil,Matrix.of_apply,axis_end]

theorem realPart_one (r : ℝ) : realPart 1 r = 1 := by
  ext i j
  by_cases h : i = j <;> simp [realPart,Matrix.one_apply,axis,h]

theorem pencil_one (z : ℂ) : pencil 1 z = 1 := by
  ext i j
  by_cases h : i = j <;> simp [pencil,Matrix.one_apply,liftAxis,h]

theorem pencil_entire (W : Mat) : Entire (pencil W) := by
  intro i j
  exact (differentiable_const _).add (differentiable_id.mul_const _)

theorem continuous_realPart : Continuous (fun z : Mat × ℝ => realPart z.1 z.2) := by
  refine continuous_matrix fun i j => ?_
  have he := (continuous_fst (X:=Mat) (Y:=ℝ)).matrix_elem i j
  exact (continuous_re.comp he).add (continuous_snd.mul (continuous_im.comp he))

theorem continuous_pencil : Continuous (fun z : Mat × ℂ => pencil z.1 z.2) := by
  refine continuous_matrix fun i j => ?_
  have he := (continuous_fst (X:=Mat) (Y:=ℂ)).matrix_elem i j
  exact (continuous_ofReal.comp (continuous_re.comp he)).add
    (continuous_snd.mul (continuous_ofReal.comp (continuous_im.comp he)))

theorem pencil_near {R : Mat → Prop} (h : ∀ᶠ V in 𝓝 U, R V) :
    ∀ᶠ W in 𝓝 (1:Mat), ∀ z ∈ closedBall (0:ℂ) 2, R (U * pencil W z) := by
  apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
  intro z _
  have hc : Continuous (fun w : Mat × ℂ => U * pencil w.1 w.2) :=
    continuous_const.mul continuous_pencil
  have ht : Tendsto (fun w : Mat × ℂ => U * pencil w.1 w.2) (𝓝 (1,z)) (𝓝 U) := by
    simpa only [pencil_one,mul_one] using hc.tendsto (1,z)
  exact ht.eventually h

theorem positive_near :
    ∀ᶠ W in 𝓝 (1:Mat), ∀ᶠ r in 𝓝 (0:ℝ), 0 < (realPart W r).det := by
  have ht := continuous_realPart.matrix_det.continuousAt (x:=(1,(0:ℝ)))
  have hp : ∀ᶠ w : Mat × ℝ in 𝓝 (1,0), 0 < (realPart w.1 w.2).det :=
    ht.eventually (lt_mem_nhds (by simp [realPart_one]))
  rw [nhds_prod_eq] at hp
  exact hp.curry

end
end QED.PowerCounting.Plane
end
