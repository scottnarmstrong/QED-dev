/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.SharpSymmetry
public import QED.FourLoop.Roster.SourceTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reality for matrix and tensor entries of the two-point functions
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
open Source (spinPair lightPair spin_action light_action self_admits light_admits)
variable {k : ℕ}

theorem self_fixed (hp : Regulated P) (hd : OrderNine.lower P D) (hk : k ≤ 4)
    (hr : -(P.m + collar P)^2 < dot p p) : sharp (self0 P D k p) = self0 P D k p := by
  have hx : Fixed (chosenEntries P D (fun C _ => IsOnePI C) (2*k) ![p] ![p] ![]) := by
    apply selected
    intro N κ C g hg hc
    exact conjugate hp (.of_one hc (by decide)) (ninth hd hc (by decide) (g:=g) (by omega) _)
      (self_admits hp hc ((size_le g).trans (by omega)) hr)
  refine Matrix.ext fun i j => ?_
  rw [expand_sharp]
  have he := hx (spinPair (i,j))
  unfold transform mirror at he
  rw [← spinPair.sum_comp] at he
  simp only [Fintype.sum_prod_type,spin_action] at he
  exact he

theorem light_fixed (hp : Regulated P) (hd : OrderNine.lower P D) (hk : k ≤ 3)
    (hr : -(lightRadius P)^2 < dot p p) (i j : Idx) :
    conj (vacuum0 P (cleared D 2) k p i j) = vacuum0 P (cleared D 2) k p i j := by
  have hx : Fixed (chosenEntries P (cleared D 2) (fun C _ => IsOnePI C)
      (2*k) ![] ![] ![p,-p]) := by
    apply selected
    intro N κ C g hg hc
    exact conjugate hp (.of_one hc (by decide)) (lower_sources hd hc (g:=g) (by omega) _)
      (light_admits hp hc hr)
  have he := hx (lightPair (i,j))
  unfold transform mirror at he
  rw [← lightPair.sum_comp] at he
  simp only [Fintype.sum_prod_type,light_action] at he
  refine (light_sum (fun μ ν => conj (vacuum0 P (cleared D 2) k p μ ν)) i j).symm.trans ?_
  exact he

theorem vertex_sum (F : Idx → Mat) (μ i j : Idx) :
    (∑ a, ∑ b, ∑ ν, (-cMat) i a * cMat b j * ((1:RealMat) μ ν:ℂ) *
      conj (F ν a b)) = sharp (F μ) i j := by
  rw [expand_sharp]
  simp [Matrix.one_apply,apply_ite Complex.ofReal,mul_ite,ite_mul]

theorem vertex_fixed (hp : Regulated P) (hd : OrderNine.lower P D)
    (Sel : Plane.Selector) {k : ℕ} (hk : k ≤ 9)
    (hs : ∀ {N : ℕ} {κ : Fin N → VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
      gradedOrder κ g = k → Sel C g → IsOnePI C)
    (hr : Network.VertexRegion P p' p) (μ : Idx) :
    sharp (vertex0 P D Sel k p' p μ) = vertex0 P D Sel k p' p μ := by
  have hx : Fixed (chosenEntries P D Sel k
      (fun _ => p') (fun _ => p) (fun _ => p'-p)) := by
    apply selected
    intro N κ C g hg hc
    have hi := hs C g hg hc
    exact conjugate hp (.of_one hi (by decide)) (ninth hd hi (by decide) (hg.le.trans hk) _)
      (vertex_admits hp hi hr)
  refine Matrix.ext fun i j => ?_
  have he := hx (embed (i,j,μ))
  unfold transform mirror at he
  rw [← embed.sum_comp] at he
  simp only [Fintype.sum_prod_type,embed_action] at he
  exact (vertex_sum (vertex0 P D Sel k p' p) μ i j).symm.trans he

end
end QED.PowerCounting.RealForm
end
