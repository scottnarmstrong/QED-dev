/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneJoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# At vanishing external momenta every Lorentz transform of the straight contour is good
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
variable {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
open QED.PowerCounting.Frame Metric
open scoped Matrix.Norms.Operator
variable {U V W : Mat} {B K R : ℝ}
variable {F : Type} {Φ : Lepton.Flavors F} {D : Counterterms F} {g : Grading κ}
variable {q : Line C → Vec} {A : ℂ → Mat}

open Network

theorem straight {po pi : Fin nf → Vec} {k : Fin na → Vec} (hp : Regulated P)
    (h : extPart C po pi k = 0) :
    Clear P (flavors P) po pi k C 0 := by
  refine ⟨continuous_const,fun i => ?_⟩
  obtain ⟨δ,hδ⟩ := gap_of_ratio (a:=coefficients C i) (q:=extPart C po pi k i)
    (θ:=0) (t:=1/2) (threshold_pos hp i) (by norm_num) (by norm_num) (fun v => by
      have hn := energy_nonneg (threshold P i) (reading (coefficients C i) v +
        Fin.tail (extPart C po pi k i))
      apply le_trans (b:=0) _ (mul_nonneg (by norm_num) hn)
      simp [offset,reading,h])
  exact ⟨_,δ,hδ,fun _ hm => threshold_le hp hm⟩

theorem good_base {po pi : Fin nf → Vec} {k : Fin na → Vec}
    (h : Clear P Φ po pi k C 0) : Good P Φ (extPart C po pi k) diag := by
  intro i
  obtain ⟨m,δ,hg,hl⟩ := h.allowance i
  refine ⟨18/δ,div_pos (by norm_num) hg.positive,fun M hm x => ?_⟩
  rw [base_eq]
  exact hg.coercive (hl M hm) x

theorem good_origin (P : Params) (hp : Regulated P) (C : Contraction nf na κ) :
    Good P (flavors P) (0 : Line C → Vec) diag := by
  have hx : extPart C 0 0 0 = 0 := by
    funext i
    simp [extPart,externalMomentum]
  rw [← hx]
  exact good_base (straight hp hx)

theorem good_frame (P : Params) (hp : Regulated P) (C : Contraction nf na κ) (h : Orth M) :
    Good P (flavors P) (0 : Line C → Vec) (cm M * diag) := by
  intro i
  obtain ⟨K,hK,hl⟩ := good_origin P hp C i
  refine ⟨K,hK,fun m hm x => ?_⟩
  have hx := base_point M 0 (reading (coefficients C i) x)
  rw [Matrix.mulVec_zero] at hx
  rw [Pi.zero_apply,hx,den_mul h]
  exact hl m hm x

end
end QED.PowerCounting.Plane
end
