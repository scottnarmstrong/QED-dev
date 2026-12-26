/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneLorentz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covariance respects the exact weights, signs and selectors of the perturbative sum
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
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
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
variable {g : Grading κ} {po pi q : Fin 1 → Vec}
open Network

theorem Covariant.scale {u v : Pins nf na → ℂ} (c : ℂ) (h : Covariant M S T u v) :
    Covariant M S T (fun e => c * u e) (fun e => c * v e) := by
  intro e
  simp only [h e,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Covariant.sum {ι : Type*} (s : Finset ι) (u v : ι → Pins nf na → ℂ)
    (h : ∀ i ∈ s, Covariant M S T (u i) (v i)) :
    Covariant M S T (fun e => ∑ i ∈ s, u i e) (fun e => ∑ i ∈ s, v i e) := by
  intro e
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ)]
  exact Finset.sum_congr rfl fun i hi => h i hi e

abbrev Select (nf na : ℕ) :=
  ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction nf na κ → Grading κ → Prop

def chosenEntries (P : Params) (D : Ct) (Sel : Select nf na) (K : ℕ)
    (po pi : Fin nf → Vec) (q : Fin na → Vec) (e : Pins nf na) :=
  (1 / I) * selected0 P D nf na Sel K po pi q e.1 e.2.1 e.2.2

theorem chosen_sum {po pi : Fin nf → Vec} {q : Fin na → Vec}
    {po' pi' : Fin nf → Vec} {q' : Fin na → Vec} (Sel : Select nf na) {K : ℕ}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g →
        Covariant M S T (entry P D C g po pi q) (entry P D C g po' pi' q')) :
    Covariant M S T (chosenEntries P D Sel K po pi q) (chosenEntries P D Sel K po' pi' q') := by
  unfold chosenEntries
  apply Covariant.scale
  unfold selected0
  refine Covariant.sum _ _ _ fun n _ => Covariant.scale _ ?_
  refine Covariant.sum _ _ _ fun κ _ => Covariant.sum _ _ _ fun g hg =>
    Covariant.sum _ _ _ fun C hc => Covariant.scale _ ?_
  exact h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

abbrev Selector := Select 1 1
abbrev Triple := Idx × Idx × Idx

def embed : Triple ≃ Pins 1 1 where
  toFun e := (fun _ => e.1,fun _ => e.2.1,fun _ => e.2.2)
  invFun e := (e.1 0,e.2.1 0,e.2.2 0)
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun i => by rw [Subsingleton.elim i 0])
    (Prod.ext (funext fun i => by rw [Subsingleton.elim i 0])
      (funext fun i => by rw [Subsingleton.elim i 0]))

theorem embed_action (M : RealMat) (S T : Mat) (e b : Triple) :
    outer M S T (embed e) (embed b) = T e.1 b.1 * S b.2.1 e.2.1 * (M e.2.2 b.2.2 : ℂ) := by
  simp [outer,embed]

end
end QED.PowerCounting.Plane
end
