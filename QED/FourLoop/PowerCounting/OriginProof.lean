/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarLedger
public import QED.FourLoop.PowerCounting.OriginCertificate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence of the third counterterm level at every admissible regulator point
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

theorem cancellation : Cancellation := by
  intro P hp D hd
  rw [Polarization.all_inputs,Polarization.Book.zero_all hp hd,mul_zero]

theorem vacuum_at_zero (hp : Regulated P) (hd : OrderNine.lower P D) :
    vacuum0 P (cleared D 2) 3 0 2 2 = 0 :=
  (direct hp hd).trans (cancellation P hp D hd)

theorem match_all (hp : Regulated P) (hd : OrderNine.lower P D) : PowerCounting.matching P D :=
  (matching hp hd).mpr (cancellation P hp D hd)

theorem counterterms (hp : Regulated P) (hd : OrderNine.lower P D) :
    through P (fixedCt P D) :=
  valid hp hd (cancellation P hp D hd)

theorem exists_through (hp : Regulated P) : ∃ D, through P D :=
  cancellation.exists hp

theorem available : Available := by
  intro P he hm
  exact Cutoffs.zip (regulated he hm) (regulated he hm) fun _ _ _ hp _ => exists_through hp

theorem supply : Supply := available_iff_supply.mp available

end
end QED.PowerCounting.Origin
end
