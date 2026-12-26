/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.OriginReduction
public import QED.FourLoop.PowerCounting.PlaneCertified
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single zero-momentum cancellation and sixteen certified discs
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Origin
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
open QED.OrderNine.Campaign.Source QED.OrderNine.Campaign.Source.Reduction
open QED.OrderNine.Campaign.Source.Reduction.Lines
open QED.GradedProof QED.GradedProof.GEx2

variable {a r : ℚ}

def Enclosed (a r : ℚ) :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ s : ℚ, 0 < s →
    Cutoffs P fun X => ∃ D, OrderNine.lower X D ∧ block X D lightInputs = 0 ∧
      ∃ b, SpinFlip.Covers b X (fixedCt X D) ∧ SpinFlip.fits b a (s+r) = true

theorem rational : Window a r ↔ Enclosed a r := by
  rw [Plane.rational]
  constructor
  · intro h P he hm t ht
    apply Cutoffs.zip (regulated he hm) (h P he hm t ht)
    rintro X _ _ hx ⟨D,hd,hz,hb⟩
    exact ⟨D,hd,(matching hx hd).mp hz,hb⟩
  · intro h P he hm t ht
    apply Cutoffs.zip (regulated he hm) (h P he hm t ht)
    rintro X _ _ hx ⟨D,hd,hz,hb⟩
    exact ⟨D,hd,(matching hx hd).mpr hz,hb⟩

theorem error (h : Enclosed a r) (ht : Target A) :
    |A - (a:ℝ)| ≤ (r:ℝ) :=
  Plane.error (Plane.rational.mp (rational.mpr h)) ht

def Cancellation : Prop :=
  ∀ P : Params, Regulated P → ∀ D : Ct, OrderNine.lower P D → block P D lightInputs = 0

theorem Cancellation.exists (h : Cancellation) (hp : Regulated P) : ∃ D, through P D := by
  obtain ⟨D,hd⟩ := hp.lower_exists
  exact (extension hp hd).mpr (h P hp D hd)

end
end QED.PowerCounting.Origin
end
