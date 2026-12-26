/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SourceForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The vacuum polarization tensor is reflection covariant up to three loops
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

theorem light_admits {C : Contraction 0 2 κ} (hp : Regulated P)
    (hc : IsOnePI C) (hr : -(lightRadius P)^2 < dot p p) :
    Admits P C ![] ![] ![p,-p] := by
  intro t ht
  rw [smul_two,smul_empty]
  exact photon_clear hp hc (safe_scale hr (radius_pos hp) ht)

theorem light_selected (hp : Regulated P) (hd : OrderNine.lower P D) (hk : k ≤ 3)
    (h : IsSpinLift M S T) (hr : -(lightRadius P)^2 < dot p p) :
    Covariant M S T
      (chosenEntries P (cleared D 2) (fun C _ => IsOnePI C) (2*k) ![] ![] ![p,-p])
      (chosenEntries P (cleared D 2) (fun C _ => IsOnePI C)
        (2*k) ![] ![] ![M *ᵥ p,-(M *ᵥ p)]) := by
  refine chosen_sum _ ?_
  intro N κ C g hg hc
  have ht := light_admits hp hc (p:=M *ᵥ p) (by rwa [spin_orth h p p])
  simpa only [act_two,act_empty] using
    Plane.along hp (.of_one hc (by decide)) (lower_sources hd hc (g:=g) (by omega) _)
      h (light_admits hp hc hr) (by rw [act_two,act_empty]; exact ht)

theorem light_covariant (hp : Regulated P) (hd : OrderNine.lower P D) (hk : k ≤ 3) :
    VP2.TCov (lightRadius P) (vacuum0 P (cleared D 2) k) := by
  intro a ha p hr
  rw [← reflectMatrix_mulVec]
  funext i j
  have hv := light_selected hp hd hk (isSpinLift_reflect ha) hr (lightPair (i,j))
  rw [← lightPair.sum_comp] at hv
  simp only [Fintype.sum_prod_type,light_action] at hv
  exact hv

theorem light_continuity (hp : Regulated P) (hd : OrderNine.lower P D) (hk : k ≤ 3)
    (v : Vec) (i j : Idx) :
    Tendsto (fun t : ℝ => vacuum0 P (cleared D 2) k (t • v) i j)
      (𝓝[>] 0) (𝓝 (vacuum0 P (cleared D 2) k 0 i j)) := by
  have h : -(lightRadius P)^2 < dot ((0:ℝ) • v) ((0:ℝ) • v) := by
    simpa [dot_eq] using neg_neg_of_pos (sq_pos_of_pos (radius_pos hp))
  have ht := (vary_vacuum hp hd hk h (mul_curve v) i j).analytic.continuousAt
  simpa only [zero_smul] using ht.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))

end
end QED.PowerCounting.Source
end
