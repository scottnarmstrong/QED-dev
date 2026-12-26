/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneRest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A continuous family of timelike reflections reaching every energy direction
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
open QED.TwoLoop.PauliZero (reflect_sub_self)
variable {v : Vec}

def towards (v : Vec) (s : unitInterval) := time - (s:ℝ) • v
def mirror (v : Vec) (s : unitInterval) : RealMat := reflectMatrix (towards v s)

theorem direction (h : Orth M) :
    ∃ v, dot v v = -1 ∧ v 0 ≤ 0 ∧ (v = M *ᵥ time ∨ v = -(M *ᵥ time)) := by
  have hx : dot (M *ᵥ time) (M *ᵥ time) = -1 := (h _ _).trans time_sq
  by_cases hv : (M *ᵥ time) 0 ≤ 0
  · exact ⟨_,hx,hv,.inl rfl⟩
  · refine ⟨-(M *ᵥ time),?_,neg_nonpos.mpr (le_of_not_ge hv),.inr rfl⟩
    rw [← hx]
    simp [dot_eq]

theorem timelike (hv : dot v v = -1) (hn : v 0 ≤ 0) (s : unitInterval) :
    dot (towards v s) (towards v s) ≠ 0 := by
  have he : dot (towards v s) (towards v s) =
      -1 + 2*(s:ℝ)*v 0 + (s:ℝ)^2 * dot v v := by
    simp [towards,time,dot_eq]
    ring
  rw [he,hv]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos s.2.1 hn]

theorem continuous_mirror (hv : dot v v = -1) (hn : v 0 ≤ 0) : Continuous (mirror v) := by
  have hc : Continuous (towards v) := continuous_const.sub (continuous_subtype_val.smul continuous_const)
  have he (i) : Continuous (fun s => towards v s i) := (continuous_apply i).comp hc
  have hl (i) : Continuous (fun s => Minkowski.lower (towards v s) i) := by
    unfold Minkowski.lower
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (he j)
  have hd : Continuous (fun s => dot (towards v s) (towards v s)) := by
    unfold Minkowski.dot
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (he i)).mul (he j)
  exact continuous_matrix fun i j =>
    continuous_const.sub (((continuous_const.mul (he i)).mul (hl j)).div hd (timelike hv hn))

theorem start : mirror v 0 *ᵥ time = -time := by
  simp only [mirror,towards,show ((0:unitInterval):ℝ) = 0 from rfl,zero_smul,sub_zero,reflectMatrix_mulVec,
    reflect,time_sq]
  norm_num
  module

theorem finish (hv : dot v v = -1) (hn : v 0 ≤ 0) :
    mirror v 1 *ᵥ time = v := by
  have h := timelike hv hn 1
  simp only [towards,show ((1:unitInterval):ℝ) = 1 from rfl,one_smul] at h
  simp only [mirror,towards,show ((1:unitInterval):ℝ) = 1 from rfl,one_smul,reflectMatrix_mulVec]
  exact reflect_sub_self (time_sq.trans hv.symm) h

end
end QED.PowerCounting.Plane
end
