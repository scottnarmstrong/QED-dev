/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendMargin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From one scalar energy routing to a contour valid at every nonnegative prescription
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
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

def threshold (P : Params) (i : Line C) :=
  Sum.elim (fun _ => P.m) (fun _ => min P.mγ P.Λ) i

theorem threshold_pos (hp : Regulated P) (i : Line C) : 0 < threshold P i := by
  rcases i with f|g
  · exact hp.hm
  · exact lt_min hp.hγ hp.hΛ

theorem threshold_le (hp : Regulated P) {i : Line C} {M : ℝ}
    (h : occurs P (OrderNine.flavors P) i M) : (threshold P i)^2 ≤ M^2 := by
  refine pow_le_pow_left₀ (threshold_pos hp i).le ?_ _
  rcases i with f|g
  · obtain ⟨x,rfl⟩ := h
    exact le_leptonFlavors_mass P noHeavy hp.h₁ hp.h₂
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) x
  · rcases (show M = P.mγ ∨ M = P.Λ from h) with rfl|rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

variable {po pi : Fin nf → Vec} {q : Fin na → Vec}

structure Feasible (P : Params) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (C : Contraction nf na κ) (u : Space) (w : Line C → ℝ) : Prop where
  balanced : supplies po pi q C u w
  margin : ∀ i, w i ^ 2 < (1-sq3 u) * threshold P i ^ 2

theorem Feasible.admits {w : Line C → ℝ} (h : Feasible P po pi q C u w) (hp : Regulated P)
    (hc : External C) (hm : ∑ i, po i = ∑ i, pi i + ∑ i, q i) :
    ∃ θ, Clear P (OrderNine.flavors P) po pi q C θ := by
  obtain ⟨s,hs⟩ := translate po pi q hc hm h.balanced
  refine ⟨shear s u, shear_cont s u, fun i => ?_⟩
  obtain ⟨δ,hδ⟩ := give_gap (threshold_pos hp i) (h.margin i) (hs i)
  exact ⟨threshold P i,δ,hδ,fun _ hM => threshold_le hp hM⟩

end
end QED.PowerCounting
end
