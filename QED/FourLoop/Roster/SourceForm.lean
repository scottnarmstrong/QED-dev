/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SourceSelf
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The standard two-function self-energy holds on the entire open collar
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

theorem mul_curve (v : Vec) : Curve (fun t : ℝ => t • v) :=
  Curve.smul v ⟨id,differentiable_id,fun _ => rfl⟩

theorem self_continuity (hp : Regulated P) (hd : OrderNine.lower P D) (hk : k ≤ 4)
    (v : Vec) (i j : Idx) :
    Tendsto (fun t : ℝ => self0 P D k (t • v) i j) (𝓝[>] 0) (𝓝 (self0 P D k 0 i j)) := by
  have h : -(P.m+collar P)^2 < dot ((0:ℝ) • v) ((0:ℝ) • v) := by
    simpa [dot_eq] using neg_neg_of_pos (sq_pos_of_pos (add_pos hp.hm (collar_pos hp)))
  have ht := (vary_self hp hd hk h (mul_curve v) i j).analytic.continuousAt
  simpa only [zero_smul] using ht.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))

theorem self_form (hp : Regulated P) (hd : OrderNine.lower P D) (hk : k ≤ 4)
    (hr : -(P.m+collar P)^2 < dot p p) :
    self0 P D k p = form P.m (coeffA (self0 P D k)) (coeffB P.m (self0 P D k)) p := by
  obtain ⟨u,v,h⟩ := SE2.exists_seMat_of_cov (self_covariant hp hd hk)
    (self_continuity hp hd hk SE2.nullVec)
  have hm : (P.m : ℂ) ≠ 0 := by exact_mod_cast hp.hm.ne'
  have hf (x : Vec) (hx : -(P.m+collar P)^2 < dot x x) :
      self0 P D k x = form P.m u (fun t => v t / P.m) x := by
    rw [h x hx,SE2.seMat,form,div_mul_cancel₀ _ hm]
  obtain ⟨ha,hb⟩ := read_coeffs hp.hm (hf (PowerCounting.axis (dot p p)) (by rwa [axis_sq]))
  rw [hf p hr]
  simp only [form,ha,hb]

theorem mass_iff (hp : Regulated P) (hd : OrderNine.lower P D) :
    SelfData P (OrderNine.flavors P) (cleared D 2) 3 electron s a ↔
      scalar P.m (self0 P (cleared D 2) 3) (-P.m) = s ∧ massReading P D = a := by
  rw [mass_shape hp hd]
  exact ⟨And.right, fun h => ⟨⟨_,collar_pos hp,le_rfl,
    fun _ ht => self_form hp (clear_lower hd) (by decide) ht⟩,h⟩⟩

end
end QED.PowerCounting.Source
end
