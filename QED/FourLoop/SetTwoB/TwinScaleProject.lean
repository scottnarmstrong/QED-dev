/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinScaleMark
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The longitudinal part of the one-loop vertex has zero Pauli numerator
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Link
noncomputable section
variable {P : Params} {D : Ct} {m ε : ℝ}
open QED.Dirac
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {p' p : Vec} {k l : CVec} {T U : ℝ}

open QED.ChainProof.CtLoB
open QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZero
open QED.PowerCounting.Polarization (companion companion_prod num_prod slash_add_complex)

open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Mixed (realize)
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance

open Tube (turn strip)
variable {r b B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

open Axial
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB
open scoped Real
variable {u : ℝ}

theorem slash_zero (h : Axial.External P.m p' p)
    (ha : denC P.m 0 (cv p+k) ≠ 0) (hb : denC P.m 0 (cv p'+k) ≠ 0) :
    pauliNum P.m p' p (fun μ => slashC k * chain P p' p k μ * slashC k) = 0 := by
  have he : pauliNum P.m p' p (fun μ => slashC k * chain P p' p k μ * slashC k) =
      pauliNum P.m p' p gamma := by
    apply pauliNum_congr_sandwich
    intro μ
    simp only [chain,← mul_assoc,(external h.left hb).1]
    simp only [mul_assoc]
    rw [← mul_assoc (S P.m _), (external h.right ha).2]
  exact he.trans (pauliNum_gamma h.mass.ne' h.left h.right h.transfer)

theorem project (hp : Regulated P) (hb : band P p' p) (h : Axial.External P.m p' p)
    (T : ℝ) (x : Vec) :
    pauliNum P.m p' p (value P T p' p x) = coupling P * vertex P T p' p x := by
  have ha := (heavy hp hb.1).ne x
  have hc := (heavy hp hb.2).ne x
  have he : attach (shifted P x) = fun Z => dotC (shifted P x) (shifted P x) •
      wrap Z - slashC (shifted P x) * Z * slashC (shifted P x) :=
    funext (attach_eq _)
  unfold value
  simp only [he]
  rw [pauliNum_smul,pauli_sub,pauliNum_smul,slash_zero h ha hc,sub_zero]
  unfold Axial.vertex remaining
  simp only [Axial.metric,chain,mul_assoc]

theorem average (hp : Regulated P) (ht : 4 ≤ T) (hb : band P p' p) (μ : Id) :
    Gives (fun x : E 1 => zeta • value P T p' p (x 0) μ) (bridge P T p' p μ) := by
  intro i j
  have hi := (Drive.charge 1).good (probe P) (i,j,μ) hp hb (large hp ht)
  let t : Ends := (i,j,μ)
  have he : (fun x : E 1 => (zeta • value P T p' p (x 0) μ) i j) =
      fun x => zeta * (Ports.current 1).unit P (probe P) p' p t x T := by
    funext x
    rw [current_unit hp]
    rfl
  rw [he]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul]
  simp only [bridge,Unity.read,Matrix.of_apply,Plate.value,Nat.zero_add,pow_one,t]
end
end QED.ChainPilot.Twin.Ward.Link
end
