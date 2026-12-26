/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FrameSites
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cancellation of all internal spin and vector matrices, with finite regulators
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

def spinLines (f : FermionLine C) : Mat :=
  (1 / I) • electronPropagator (Φ.mass (φ f.1)) P.ε (k (.inl f))

def lightLines (g : PhotonLine C) : Mat :=
  Matrix.of fun i j => (1 / I) *
    photonPropagator P.mγ P.Λ P.ε (k (.inr g)) i j

theorem electron (h : IsSpinLift M S T) (f : FermionLine C) :
    S * spinLines P Φ φ (act M k) f * T = spinLines P Φ φ k f := by
  simp only [spinLines,electronPropagator,act,h.dot_mulVec,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,h.mul_slash_mul,Matrix.mul_one,h.mul_eq_one]

theorem spin (h : IsSpinLift M S T) (f : FermionLine C) (p : Pair) :
    (∑ z : Pair, onSpin S T z p * spinLines P Φ φ (act M k) f z.1 z.2) =
      spinLines P Φ φ k f p.1 p.2 := by
  rw [← electron P Φ φ k h f,expand,Fintype.sum_prod_type]
  rfl

theorem vector (h : IsSpinLift M S T) (g : PhotonLine C) (p : Pair) :
    (∑ z : Pair, onLight M z p * lightLines P (act M k) g z.1 z.2) =
      lightLines P k g p.1 p.2 := by
  rw [Fintype.sum_prod_type]
  simp only [onLight,lightLines,Matrix.of_apply,photonPropagator,act,h.dot_mulVec]
  rw [← h.lorentz_right p.1 p.2]
  simp only [ofReal_sum,ofReal_mul,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def diagram (H : Legs C) (e : Pins nf na) :=
  network H (sites P Φ D φ g pIn qIn k) (spinLines P Φ φ k) (lightLines P k) e

theorem move (H : Legs C) (h : IsSpinLift M S T) (e : Pins nf na) :
    diagram P Φ D φ g (act M pIn) (act M qIn) (act M k) H e =
      ∑ p, outer M S T e p * diagram P Φ D φ g pIn qIn k H p :=
  contract H (change_sites P Φ D φ g pIn qIn k h) (spin P Φ φ k h) (vector P k h) e

end
end QED.PowerCounting.Frame
end
