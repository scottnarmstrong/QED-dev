/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FrameVertex
public import QED.FourLoop.PowerCounting.FrameContract
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covariance of the complete graded vertex product for any flavor assignment
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Frame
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
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (φ : Flavoring F κ) (g : Grading κ)
variable (pIn : Fin nf → Vec) (qIn : Fin na → Vec) (k : Line C → Vec)

def act {α : Type} (M : Matrix (Fin 4) (Fin 4) ℝ) (v : α → Vec) := fun i => M *ᵥ v i

theorem psi (M) :
    psiMomentum₂ C (act M pIn) (act M k) = act M (psiMomentum₂ C pIn k) := by
  funext t
  unfold act psiMomentum₂
  split <;> rfl

theorem light (M) :
    photonMomentum₂ C (act M qIn) (act M k) = act M (photonMomentum₂ C qIn k) := by
  funext a
  let f : Vec →+ Vec := { toFun := fun v => M *ᵥ v
                          map_zero' := Matrix.mulVec_zero _
                          map_add' := Matrix.mulVec_add _ }
  change photonMomentum₂ C (act M qIn) (act M k) a = f (photonMomentum₂ C qIn k a)
  simp only [photonMomentum₂,map_add,map_sum,map_sub,apply_ite f,map_zero]
  rfl

def sites (x : Index κ) :=
  ∏ t, vertex P D g x.1 x.2.1 x.2.2 (flOf Φ φ t) (Φ.mass (flOf Φ φ t))
    t (psiMomentum₂ C pIn k) (photonMomentum₂ C qIn k)

def site (t : Fin N) :=
  let l := level g t
  let a := P.e ^ (2 * (l+1))
  let f := flOf Φ φ t
  here P.e (a * D.d₁ f l) (a * D.d₂ f l) (a * D.dm f l) (a * D.d₃ l) (Φ.mass f)
    (psiMomentum₂ C pIn k) (photonMomentum₂ C qIn k) t

theorem sites_eq (x : Index κ) :
    sites P Φ D φ g pIn qIn k x = ∏ t, site P Φ D φ g pIn qIn k t (atVertex x t) := by
  exact Finset.prod_congr rfl fun t _ => local_eq _ _ _ _ _ _ _ _ x t

theorem change_sites (h : IsSpinLift M S T) (x : Index κ) :
    sites P Φ D φ g (act M pIn) (act M qIn) (act M k) x =
      ∑ y, kernel M S T x y * sites P Φ D φ g pIn qIn k y := by
  simp only [sites_eq,action]
  refine Finset.prod_congr rfl fun t _ => ?_
  unfold site here
  rw [psi,light]
  exact local_action _ _ _ _ _ _ h (κ t) (fun u => psiMomentum₂ C pIn k ⟨t,u⟩)
    (fun i => photonMomentum₂ C qIn k ⟨t,i⟩) _

end
end QED.PowerCounting.Frame
end
