/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardFree
public import QED.FourLoop.SetTwoB.TwinWardSafe
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Cancellation of the doubly longitudinal term on the common contour
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward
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

def doubleAt (P : Params) (T U : ℝ) (p' p : Vec) (x : E 2) :=
  let k := mainLine P 2 x 0
  let l := mainLine P 2 x 1
  radial P T k * radial P U l * pauliNum P.m p' p (long P.m p' p k l)

theorem double_zero (hp : Regulated P) (ht : 4 ≤ T) (hu : 4 ≤ U)
    (hb : band P p' p) (hs : QED.Minkowski.dot p p = -P.m^2)
    (hs' : QED.Minkowski.dot p' p' = -P.m^2)
    (hq : 0 < QED.Minkowski.dot (p'-p) (p'-p)) :
    Integrable (doubleAt P T U p' p) ∧ (∫ x, doubleAt P T U p' p x) = 0 := by
  have h := ((pauli_zero hp ht hu hb).add (pauli_zero hp hu ht hb).swap).transfer
  let f := weighted P T U (fun k l => pauliNum P.m p' p (free P.m p' p k l))
  let g := weighted P U T (fun k l => pauliNum P.m p' p (free P.m p' p k l))
  have e : doubleAt P T U p' p = fun x => f (x 0,x 1) + g (x 1,x 0) := by
    funext x
    dsimp [doubleAt]
    rw [projected hp.hm.ne' hs hs' hq (shift_clear hp hb.1 x) (shift_clear hp hb.2 x),
        mul_add]
    congr 1
    rw [mul_comm (radial P T _) (radial P U _)]
    rfl
  rw [e]
  exact h
end
end QED.ChainPilot.Twin.Ward
end
