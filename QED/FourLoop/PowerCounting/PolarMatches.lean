/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarSchedule
public import QED.FourLoop.PowerCounting.PolarBook
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The eight contact cancellations for the 39 source integrals
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Polarization
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.Graded QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.OrderNine
open QED.Numerical.Level QED.GradedProof.RPi4
open QED.PowerCounting.Frame
open Matrix QED.Dirac QED.OneLoop
open Wick (FermionVertex PhotonSlot VertexKind)
variable {N t G d s l : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}
variable {P : Params} {D : Ct} {g : Grading κ}
open Minkowski (dot dot_eq)
variable {B : Env t G d s} {w : Word t G}
variable {X : Layout C G d s w.length}
open QED.TwoLoop.Bridge QED.GradedProof

namespace Book

def singleF : Word 0 0 := [⟨some (.inl 0), ![]⟩, ⟨none, ![]⟩]
def justA : Word 0 0 := [⟨some (.inl 0), ![]⟩]

theorem one_schedule : Schedule (cuts loop_one) [[loop_one],[singleF],[justA]] :=
  .step _ rfl rfl (.step _ rfl rfl (.step _ rfl rfl .done))

def justXY : Word 1 1 :=
  [⟨some (.inl 0), ![0]⟩, ⟨some (send 0), ![1]⟩, ⟨some (take 0), ![0]⟩]

theorem kin_schedule :
    Schedule (cuts loop_kin1 ++ cuts loop_kin2 ++ cuts loop_kin3)
      [[loop_kin1,loop_kin2,loop_kin3],[justXY]] :=
  .step _ rfl rfl (.step _ rfl rfl .done)

theorem contact0_schedule : Schedule (cuts loop_contact0) [[loop_contact0]] :=
  .step _ rfl rfl .done

theorem contact1_schedule : Schedule (cuts loop_contact1) [[loop_contact1]] :=
  .step _ rfl rfl .done

theorem double_schedule : Schedule (cuts loop_double) [[loop_double]] :=
  .step _ rfl rfl .done

theorem bare0_schedule : Schedule (cuts loop_bare0) [[loop_bare0]] :=
  .step _ rfl rfl .done

theorem bare1_schedule : Schedule (cuts loop_bare1) [[loop_bare1]] :=
  .step _ rfl rfl .done

theorem bare2_schedule : Schedule (cuts loop_bare2) [[loop_bare2]] :=
  .step _ rfl rfl .done

end Book

end
end QED.PowerCounting.Polarization
end
