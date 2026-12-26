/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendProject
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exact four-loop target expressed by convergent integrals at zero prescription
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
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}
open Matrix QED.ChainProof.SetANestedAt
variable {k : ℕ} {s a c b : ℝ}
open QED.OneLoop QED.GradedProof.X2
variable {G : ℂ → Prop} {V : Vertex} {Q : ℝ} {E : Ct}

theorem subshell {m R : ℝ} (h : shell m Q p' p) (hr : Q ≤ R) : shell m R p' p :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.trans_le hr⟩

/-- Evaluate three lower observables and the four-loop proper vertex with
one choice of the lower two levels. The new coefficients are explicit. -/
def AtMass (P : Params) (D : Ct) (G : ℂ → Prop) : Prop :=
  ∃ s a c b, Identities P D s a c b ∧
    ∃ Q > 0, Q ≤ interval P 9 ∧ ∀ p' p, shell P.m Q p' p →
      projected P p' p (total0 P (canonical P D s a c b) p' p) G

theorem control_iff (hp : Regulated P) (hd : OrderNine.lower P D) :
    control P G ↔ AtMass P D G := by
  constructor
  · rintro ⟨he,h⟩
    obtain ⟨s,a,c,b,hi⟩ := (exists_iff hp hd).mp he
    have hc := ((sources_iff hp hd).mpr hi).renorm hp hd
    obtain ⟨Q,hQ,hq⟩ := h _ hc
    refine ⟨s,a,c,b,hi,_,lt_min hQ (interval_pos hp (by decide)),min_le_right _ _,?_⟩
    intro p' p hh
    have hs := subshell hh (min_le_left _ _)
    exact (projected_iff hp hs).mp ((hq p' p hs).2 _
      (ninth_limit hp hc.lower (.of_shell (subshell hh (min_le_right _ _)))))
  · rintro ⟨s,a,c,b,hi,Q,hQ,hq,h⟩
    have hc := ((sources_iff hp hd).mpr hi).renorm hp hd
    refine ⟨⟨_,hc⟩,fun E he => ⟨Q,hQ,fun p' p hh => ?_⟩⟩
    have hs := subshell hh hq
    refine ⟨⟨_,ninth_limit hp he.lower (.of_shell hs)⟩,?_⟩
    intro V hv
    rw [unique_total hp he.lower (.of_shell hs) hv]
    exact (projected_iff hp hs).mpr (projected_move hp he hc hs (h _ _ hh))

/-- Exact same joint regulator and small-transfer quantifiers as `OrderNine.Window`.
There are no prescription limits left in the new three- and four-loop tasks. -/
def IntegralWindow (A r : ℝ) : Prop :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η →
    Cutoffs P fun X => ∃ D, OrderNine.lower X D ∧
      AtMass X D (fun z => ‖z - (A:ℂ)‖ < η+r)

theorem window_iff {A r : ℝ} : Window A r ↔ IntegralWindow A r := by
  constructor
  · intro h P he hm η hη
    have hh : Cutoffs P (fun X => control X (fun z => ‖z-(A:ℂ)‖ < η+r)) := h P he hm η hη
    apply Cutoffs.zip (regulated he hm) hh
    intro X _ _ hx hc
    obtain ⟨D,hd⟩ := hx.lower_exists
    exact ⟨D,hd,(control_iff hx hd).mp hc⟩
  · intro h P he hm η hη
    change Cutoffs P (fun X => control X _)
    apply Cutoffs.zip (regulated he hm) (h P he hm η hη)
    rintro X _ _ hx ⟨D,hd,hw⟩
    exact (control_iff hx hd).mpr hw

theorem target_iff {A : ℝ} : Target A ↔ IntegralWindow A 0 := window_iff

end
end QED.PowerCounting
end
