/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardPoint
public import QED.FourLoop.SetTwo.DriveRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The incoming, outgoing and overlap denominators stay off the contour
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

theorem shift_clear (hp : Regulated P) (hv : |p 0-P.m| < Marked.Coil.delta P / 2) (x : E 2) :
    Clear P.m p (mainLine P 2 x 0) (mainLine P 2 x 1) := by
  let t : Times 2 := fun _ => -Marked.Coil.delta P
  let v : Linear 2 := basis (.inr false)
  let e (i : Fin 2) : Linear 2 := basis (.inl i)
  have h1 : 0 < Marked.Coil.delta P := (width hp).1
  have h2 := (width hp).2.1
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hv
  have ev : realize p p (base t) v = p := by simp [v,realize,basis]
  have ew (i : Fin 2) : realize p p (base t) (e i) 0 = -Marked.Coil.delta P := by
    fin_cases i <;> simp [e,realize,basis,base,t]
  have hs (i : Fin 2) : QED.ChainPilot.Marked.Coil.At p p t (v + e i) P.m := by
    rw [QED.ChainPilot.Marked.Coil.At,map_add,Pi.add_apply,ev,ew,abs_lt]
    constructor <;> linarith
  have hb : QED.ChainPilot.Marked.Coil.At p p t (v+e 1+e 0) P.m := by
    rw [QED.ChainPilot.Marked.Coil.At,map_add,map_add,Pi.add_apply,Pi.add_apply,ev,ew,ew,abs_lt]
    constructor <;> linarith
  have hV : applyRow p p (point t x) v = cv p := by simp [v,applyRow,basis]
  have he (i : Fin 2) : applyRow p p (point t x) (e i) = mainLine P 2 x i :=
    Drive.apply_basis _ _ _ i
  constructor
  · simpa only [map_add,hV,he] using QED.ChainPilot.Marked.Coil.off hp.hm (hs 0) le_rfl x
  · simpa only [map_add,hV,he] using QED.ChainPilot.Marked.Coil.off hp.hm (hs 1) le_rfl x
  · simpa only [map_add,hV,he] using QED.ChainPilot.Marked.Coil.off hp.hm hb le_rfl x
end
end QED.ChainPilot.Twin.Ward
end
