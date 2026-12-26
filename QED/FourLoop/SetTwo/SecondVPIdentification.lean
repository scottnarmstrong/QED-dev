/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPPaths
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The continued zero-prescription integrand is exactly the routed Wick insertion
-/

@[expose] public section
open QED.WickModel MeasureTheory Filter Topology Complex
open QED.ChainProof.RepsIntBB QED.Dirac QED.OrderNine
open QED.ChainPilot.Mixed QED.TwoLoop QED.TwoLoop.Bridge
open QED.TwoLoop.Insertion
namespace QED.ChainPilot.Marked.Coil.Tube.Second
noncomputable section
open QED.ChainPilot.Energy (Mom)
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {P : Params} {D : Ct} {m M : ℝ}
variable {Y : Type} {S R : Radius Y} {q : Y → Mom} {ε : Y → ℝ}
open QED.PowerCounting (Vec Space pack zeta)
open QED.ChainProof.RepsIntBB (mk)
variable {V : ℝ} {x : Y → Vec}
variable {z : Y → ℂ} {u : Space} {k : Y → Mom}
variable {d : ℕ} {w : Y → E d}
open QED.PowerCounting.Frame (Continues prescriptionAt axis_entire axis_inv)
open QED.ChainProof.SetALinkV
open QED.ChainProof.SetCLink
variable {k' l : Mom} {e : ℝ}

theorem leg_up (h : SafeAt P 0 k') (D : Ct) (a : Duo) (A : Piece) (w : E A.d) :
    Continues (fun t => leg (path P t) D a A (project t k') (project t ∘ zero _ w))
      (leg {P with ε:=0} D a A k' (zero _ w)) := by
  cases A with
  | tree g j =>
    have h : Differentiable ℂ (fun q => contactC P D g a q Fin.elim0) := by
      unfold contactC dotC
      fun_prop
    exact axis_entire k' h
  | bubble => exact (Continues.const (gaugeC P P.e)).mul (one_up h w a.swap none false)
  | G0 | G1 => exact (Continues.const (currentC P D)).mul (one_up h w a.swap none false)
  | F0 => exact (Continues.const (fermionC P)).mul (one_up h w a.swap (kineticC P D) false)
  | F1 => exact (Continues.const (fermionC P)).mul (one_up h w a (kineticC P D) true)
  | VA => exact (Continues.const (exchangeC P)).mul (double_up h w a .a)
  | VB => exact (Continues.const (exchangeC P)).mul (double_up h w a .b)
  | VC => exact (Continues.const (exchangeC P)).mul (double_up h w a .c)

theorem identifies (h : SafeAt P 0 k') (hd : OrderNine.lower P D) (A : Piece) (a : Duo) (w : E A.d) :
    bead P D A k' a w = entry P D A a 0 k' w := by
  unfold bead entry
  refine congrArg (I * ·) ((lift_inner (h.allowed A w) D a).unique (leg_up h D a A w) ?_)
  intro t
  have he := unrotated (P:=path P t) (QED.PowerCounting.uniform hd _) a A
  exact congrFun (congrFun he (ax t k')) (ax t ∘ zero _ w)
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
