/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SourceLight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One transverse vacuum entry is constant along the canonical null ray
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
open SE2 (nullVec dot_nullVec reflect_sub_self)
open VP2 (TCov rAct rAct_of_eq cov_fix)
variable {w : Vec → Idx → Idx → ℂ} {r : ℝ}

theorem stay (hw : TCov r w) (hr : -r^2 < 0) (hc : dot p p = 0) (hc' : dot p' p' = 0)
    (h : dot (p-p') (p-p') ≠ 0) (h2 : p 2 = 0) (h2' : p' 2 = 0) :
    w p' 2 2 = w p 2 2 := by
  have hx := hw _ h p (by rwa [hc])
  rw [reflect_sub_self (hc.trans hc'.symm) h] at hx
  rw [hx]
  simp [rAct,reflectMatrix,h2,h2',Fin.sum_univ_four]

theorem stay_scale (hw : TCov r w) (hr : -r^2 < 0) (t : ℝ) (ht : 0 < t) :
    w (t • nullVec) 2 2 = w nullVec 2 2 := by
  have hz : dot (t • nullVec) (t • nullVec) = 0 := by rw [quad_scale,dot_nullVec,mul_zero]
  have hu : dot (PowerCounting.ray - t • nullVec) (PowerCounting.ray - t • nullVec) = 4*t := by
    norm_num [dot_eq,PowerCounting.ray,nullVec]
    ring
  rw [stay hw hr ray_sq hz (by rw [hu]; positivity) rfl (by simp [nullVec])]
  exact stay hw hr dot_nullVec ray_sq (by norm_num [dot_eq,PowerCounting.ray,nullVec]) rfl rfl

theorem at_zero (hw : TCov r w) (hr : -r^2 < 0)
    (hcont : Tendsto (fun t : ℝ => w (t • nullVec) 2 2) (𝓝[>] 0) (𝓝 (w 0 2 2))) :
    w nullVec 2 2 = w 0 2 2 :=
  by
    have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), w nullVec 2 2 = w (t • nullVec) 2 2 :=
      (eventually_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))).mono fun t ht => (stay_scale hw hr t ht).symm
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' ht) hcont

end
end QED.PowerCounting.Source
end
