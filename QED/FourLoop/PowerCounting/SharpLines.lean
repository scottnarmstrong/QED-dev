/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.SharpLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conjugation on vertices and propagators reverses the prescription
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.RealForm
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
open QED.GradedProof.SE2Real
open scoped ComplexConjugate
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (φ : Flavoring F κ) (g : Grading κ)
variable (pIn : Fin nf → Vec) (qIn : Fin na → Vec) (k : Line C → Vec)

def reverse (P : Params) := { P with ε := -P.ε }

theorem all_sites (x : Index κ) :
    (-1:ℂ)^N * sites (reverse P) Φ D φ g pIn qIn k x =
      ∑ y, kernel 1 cMat (-cMat) x y * conj (sites P Φ D φ g pIn qIn k y) := by
  simp only [sites_eq,map_prod]
  rw [Frame.action 1 cMat (-cMat) x (fun t y => conj (site P Φ D φ g pIn qIn k t y))]
  rw [show (-1:ℂ)^N = ∏ _ : Fin N, (-1:ℂ) by simp,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [neg_one_mul]
  exact local_reality _ _ _ _ _ _ _ _ _ _

theorem line_spin (f : FermionLine C) :
    sharp (spinLines P Φ φ k f) = -spinLines (reverse P) Φ φ k f := by
  simp only [spinLines,reverse,electronPropagator,sharp_smul,sharp_sub,sharp_one,sharp_slash,
    map_div₀,map_one,map_inv₀,map_sub,map_mul,conj_I,conj_ofReal,ofReal_neg,div_neg,
    neg_smul,mul_neg,neg_mul]

theorem solve {X : Mat} : cMat * sharp X * (-cMat) = X.map conj := by
  simp only [sharp,Matrix.mul_neg,Matrix.neg_mul,neg_neg]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,
    cMat_mul_cMat,Matrix.neg_mul,Matrix.one_mul,Matrix.mul_assoc,cMat_mul_cMat,
    Matrix.mul_neg,Matrix.mul_one,neg_neg]

theorem wire_spin (f : FermionLine C) (p : Pair) :
    (∑ z : Pair, onSpin cMat (-cMat) z p * (-spinLines (reverse P) Φ φ k f) z.1 z.2) =
      (spinLines P Φ φ k f).map conj p.1 p.2 := by
  rw [← line_spin,← solve (X:=spinLines P Φ φ k f),Frame.expand,Fintype.sum_prod_type]
  rfl

theorem wire_light (u : PhotonLine C) (p : Pair) :
    (∑ z : Pair, onLight 1 z p * (-lightLines (reverse P) k u) z.1 z.2) =
      (lightLines P k u).map conj p.1 p.2 := by
  rw [Fintype.sum_prod_type]
  have ho (a b : Idx) : (1 : RealMat) a b = (1 : RealMat) b a := by simp [Matrix.one_apply,eq_comm]
  simp only [onLight,ho _ p.1,ho _ p.2]
  refine (light_sum (fun i j => (-lightLines (reverse P) k u) i j) p.1 p.2).trans ?_
  simp only [lightLines,photonPropagator,reverse,Matrix.neg_apply,Matrix.of_apply,
    Matrix.map_apply,map_div₀,map_one,map_inv₀,map_sub,map_mul,conj_I,conj_ofReal,ofReal_neg,div_neg,
    mul_neg,neg_mul]

end
end QED.PowerCounting.RealForm
end
