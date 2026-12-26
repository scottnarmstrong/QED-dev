/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SourcePairs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The electron two-point function is reflection covariant up to four loops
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

theorem self_admits {C : Contraction 1 0 κ} (hp : Regulated P)
    (hc : IsOnePI C) (hn : N ≤ 9)
    (hr : -(P.m+collar P)^2 < dot p p) : Admits P C ![p] ![p] ![] := by
  intro t ht
  rw [smul_singleton,smul_empty]
  exact self_clear hp hc hn (safe_scale hr (add_pos hp.hm (collar_pos hp)) ht)

theorem spin_selected (hp : Regulated P) (hd : OrderNine.lower P D) (hk : k ≤ 4)
    (h : IsSpinLift M S T) (hr : -(P.m+collar P)^2 < dot p p) :
    Covariant M S T
      (chosenEntries P D (fun C _ => IsOnePI C) (2*k) ![p] ![p] ![])
      (chosenEntries P D (fun C _ => IsOnePI C) (2*k) ![M *ᵥ p] ![M *ᵥ p] ![]) := by
  refine chosen_sum _ ?_
  intro N κ C g hg hc
  have hn := (size_le g).trans (show gradedOrder κ g ≤ 9 by omega)
  have ht := self_admits hp hc hn (p:=M *ᵥ p) (by rwa [spin_orth h p p])
  have hh := self_admits hp hc hn hr
  simpa only [act_one,act_empty] using
    Plane.along hp (.of_one hc (by decide)) (ninth hd hc (by decide) (g:=g) (by omega) _)
      h hh (by rw [act_one,act_empty]; exact ht)

theorem spin (hp : Regulated P) (hd : OrderNine.lower P D) (hk : k ≤ 4)
    (h : IsSpinLift M S T) (hr : -(P.m+collar P)^2 < dot p p) :
    S * self0 P D k (M *ᵥ p) * T = self0 P D k p := by
  have he : self0 P D k (M *ᵥ p) = T * self0 P D k p * S := by
    refine Matrix.ext fun i j => ?_
    rw [Frame.expand]
    have hv := spin_selected hp hd hk h hr (spinPair (i,j))
    rw [← spinPair.sum_comp] at hv
    simp only [Fintype.sum_prod_type,spin_action] at hv
    exact hv
  rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,h.mul_eq_one,Matrix.one_mul,
    Matrix.mul_assoc,h.mul_eq_one,Matrix.mul_one]

theorem self_covariant (hp : Regulated P) (hd : OrderNine.lower P D) (hk : k ≤ 4) :
    SE2.SECov (P.m+collar P) (self0 P D k) := by
  intro a ha p hr
  rw [← reflectMatrix_mulVec]
  exact spin hp hd hk (isSpinLift_reflect ha) hr

end
end QED.PowerCounting.Source
end
