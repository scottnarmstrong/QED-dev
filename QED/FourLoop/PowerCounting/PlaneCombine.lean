/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control of linear combinations near a given contour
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

variable {G H : ℂ → Loops L → ℂ}

theorem congr_control (h : Controlled G) (he : G =ᶠ[𝓝 0] H) : Controlled H := by
  obtain ⟨g,hg,h⟩ := h
  refine ⟨g,hg,?_⟩
  filter_upwards [h,he,he.eventuallyEq_nhds] with z hz hv hu
  refine ⟨hv ▸ hz.1,fun x => ⟨(hz.2 x).1.congr_of_eventuallyEq ?_,?_⟩⟩
  · exact hu.symm.mono fun u e => congrFun e x
  · rw [← hv]
    exact (hz.2 x).2

theorem zero_control : Controlled (L:=L) (fun _ _ => 0) :=
  ⟨fun _ => 0,integrable_zero _ _ _,Eventually.of_forall fun _ =>
    ⟨continuous_const,fun _ => ⟨differentiableAt_const _,by simp⟩⟩⟩

theorem scale_control (c : ℂ) (h : Controlled G) :
    Controlled (fun z x => c * G z x) := by
  obtain ⟨g,hg,h⟩ := h
  refine ⟨_,hg.const_mul ‖c‖,?_⟩
  filter_upwards [h] with z hz
  refine ⟨continuous_const.mul hz.1,fun x => ⟨(hz.2 x).1.const_mul _,?_⟩⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hz.2 x).2 (norm_nonneg c)

theorem add_control (h : Controlled G) (k : Controlled H) :
    Controlled (fun z x => G z x + H z x) := by
  obtain ⟨g,hg,h⟩ := h
  obtain ⟨f,hf,k⟩ := k
  refine ⟨g+f,hg.add hf,?_⟩
  filter_upwards [h,k] with z hz hu
  exact ⟨hz.1.add hu.1,fun x => ⟨((hz.2 x).1.add (hu.2 x).1),
    (norm_add_le _ _).trans (add_le_add (hz.2 x).2 (hu.2 x).2)⟩⟩

theorem sum_control {ι : Type*} (s : Finset ι) (u : ι → ℂ → Loops L → ℂ)
    (h : ∀ i ∈ s, Controlled (u i)) :
    Controlled (fun z x => ∑ i ∈ s, u i z x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero_control
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add_control (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

end
end QED.PowerCounting.Plane
end
