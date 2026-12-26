/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SourceCharge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Five scalar tests equivalent to the entire next counterterm problem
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

def shell (P : Params) (D : Ct) := scalar P.m (self0 P (cleared D 2) 3) (-P.m)
def charge (P : Params) (D : Ct) := temporal P.m (charge0 P (cleared D 2) 3)
def transverse (P : Params) (D : Ct) := vacuum0 P (cleared D 2) 3 0 2 2
def longitudinal (P : Params) (D : Ct) := vacuum0 P (cleared D 2) 3 PowerCounting.ray 0 0

theorem sources (hp : Regulated P) (hd : OrderNine.lower P D) :
    Sources P D s a c b ↔
      (shell P D = s ∧ massReading P D = a) ∧ charge P D = c ∧
        transverse P D = 0 ∧ longitudinal P D = b :=
  and_congr (mass_iff hp hd) (and_congr (charge_iff hp hd) (light_iff hp hd))

theorem real_iff (z : ℂ) : z = (z.re : ℂ) ↔ z.im = 0 :=
  ⟨fun h => by simpa only [ofReal_im] using congrArg Complex.im h,
   fun h => Complex.ext rfl h⟩

/-- The four readings that have to be real in the order-six sources. -/
def Reality (P : Params) (D : Ct) :=
  ((shell P D).im = 0 ∧ (massReading P D).im = 0) ∧
  (charge P D).im = 0 ∧ (longitudinal P D).im = 0

theorem tests (hp : Regulated P) (hd : OrderNine.lower P D) :
    matching P D ↔ Reality P D ∧ transverse P D = 0 := by
  rw [matching_iff hp,← sources_iff hp hd,sources hp hd,slope_eq hp hd]
  change ((shell P D = ((shell P D).re:ℂ) ∧ _) ∧
    charge P D = ((charge P D).re:ℂ) ∧ _ ∧
    longitudinal P D = ((longitudinal P D).re:ℂ)) ↔ _
  simp only [real_iff,Reality]
  exact ⟨fun ⟨hs,hc,hz,hb⟩ => ⟨⟨hs,hc,hb⟩,hz⟩,fun ⟨⟨hs,hc,hb⟩,hz⟩ => ⟨hs,hc,hz,hb⟩⟩

theorem extension (hp : Regulated P) (hd : OrderNine.lower P D) :
    (∃ E, through P E) ↔ Reality P D ∧ transverse P D = 0 :=
  (fixed_iff hp hd).trans (tests hp hd)

end
end QED.PowerCounting.Source
end
