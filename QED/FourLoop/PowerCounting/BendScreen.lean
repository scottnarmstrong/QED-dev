/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendRead
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fixed finite-dimensional test for a given momentum pair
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
open QED.GradedProof QED.GradedProof.GEx2
open QED.Dirac QED.OneLoop
variable {m r : ℝ}

abbrev Formula := Params → Ct → Vec → Vec → Vertex

def Correct (V : Formula) :=
  ∀ {P D p' p}, Regulated P → through P D → Nearby P.m (interval P 9) p' p →
    total0 P D p' p = V P D p' p

/-- The expression to enclose. The projectors are evaluated only for positive transfer. -/
def pauli0 (P : Params) (p' p : Vec) (V : Vertex) :=
  observable P (pair0 P p' p V)

def Checks (V : Formula) (P : Params) (D : Ct) (G : ℂ → Prop) :=
  matching P D ∧ ∃ Q > 0, Q ≤ interval P 9 ∧ ∀ p' p, shell P.m Q p' p →
    let W := V P (fixedCt P D) p' p
    fits P p' p W ∧ G (pauli0 P p' p W)

theorem Correct.at_mass {V : Formula} (hv : Correct V) (hp : Regulated P) (hd : OrderNine.lower P D)
    {G : ℂ → Prop} : control P G ↔ Checks V P D G := by
  rw [control_iff hp hd]
  constructor
  · rintro ⟨s,a,c,b,hi,Q,hQ,hq,h⟩
    have h₀ := (fixed_iff hp hd).mp ((exists_iff hp hd).mpr ⟨s,a,c,b,hi⟩)
    have ht := fixed_valid hp hd h₀
    refine ⟨h₀,Q,hQ,hq,fun p' p hs => ?_⟩
    have hi' : fixedCt P D = canonical P D s a c b := by
      rw [fixedCt,readings_eq hp hi]
    dsimp only
    rw [← hv hp ht (.of_shell (subshell hs hq)),hi',fits_iff hp hs.1 hs.2.1]
    exact h _ _ hs
  · rintro ⟨hi,Q,hQ,hq,h⟩
    refine ⟨_,_,_,_,(matching_iff hp).mp hi,Q,hQ,hq,fun p' p hs => ?_⟩
    change projected P p' p (total0 P (fixedCt P D) p' p) G
    rw [hv hp (fixed_valid hp hd hi) (.of_shell (subshell hs hq)),projected,
      ← fits_iff hp hs.1 hs.2.1]
    exact h _ _ hs

/-- The lower counterterms already exist by the two-level theorem. Any one
choice will do. New counterterm entries, matrices and scalar are specified. -/
def Screens (V : Formula) (A r : ℝ) :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η →
    Cutoffs P fun X => ∃ D, OrderNine.lower X D ∧ Checks V X D (fun z => ‖z-(A:ℂ)‖ < η+r)

theorem Correct.window {V : Formula} (hv : Correct V) {A r : ℝ} :
    Window A r ↔ Screens V A r := by
  constructor
  · intro h P he hm η hη
    have hh : Cutoffs P (fun X => control X (fun z => ‖z-(A:ℂ)‖ < η+r)) := h P he hm η hη
    apply Cutoffs.zip (regulated he hm) hh
    intro X _ _ hx hc
    obtain ⟨D,hd⟩ := hx.lower_exists
    exact ⟨D,hd,(hv.at_mass hx hd).mp hc⟩
  · intro h P he hm η hη
    change Cutoffs P (fun X => control X _)
    apply Cutoffs.zip (regulated he hm) (h P he hm η hη)
    rintro X _ _ hx ⟨D,hd,hw⟩
    exact (hv.at_mass hx hd).mpr hw

theorem direct_correct : Correct total0 := fun _ _ _ => rfl

end
end QED.PowerCounting
end
