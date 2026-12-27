/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinScaleBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Use the marked current with coefficient one as a Pauli probe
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

def probe (P : Params) : Ct :=
  { Campaign.Source.Reduction.off with d₁ := fun _ _ => (P.e^2)⁻¹ }

theorem unit (hp : Regulated P) : Local.d₁ P (probe P) = 1 :=
  mul_inv_cancel₀ (pow_ne_zero _ hp.he)

def bridge (P : Params) (T : ℝ) := Unity.read (Ports.current 1) P (probe P) T

theorem limit (hp : Regulated P) (ht : 4 ≤ T) :
    PiecePauli P.m (bridge P T) (Unity.divisor P * Local.cg P T) := by
  have h := Local.current_limit hp (large hp ht) (probe P) 1
  rw [unit hp,ofReal_one,mul_one,Local.unit_g hp (large hp ht)] at h
  exact h

theorem spin_eq (hp : Regulated P) (t : Ends) (l : Fin 2 → Id) (p' p : Vec)
    (w : CLoops 1) :
    (Ports.current 1).spin P (probe P) p' p t 0 w l =
      Local.normal P * Local.chain t l (S P.m (cv p'+w 0)) (S P.m (cv p+w 0)) := by
  let u (b : Bool) := applyRow p' p w (basis (.inr b) + basis (.inl 0))
  have he (a : Bool) : u a = cv (if a then p' else p) + w 0 := by
    unfold u
    rw [ map_add,Drive.apply_basis]
    cases a <;> simp [applyRow,basis]
  have h (k : CVec) : Local.line P 0 k = (1/I) • S P.m k := rfl
  change (node P (probe P) l t (u true) (.gauge (some 1)) *
    Local.line P 0 (u true) * node P (probe P) l t (u false) (.current none) *
    Local.line P 0 (u false) * node P (probe P) l t (cv p) (.gauge (some 0))) t.1 t.2.1 = _
  simp only [he,Local.gauge_node,Local.charge_node,unit hp,one_mul,h,Matrix.smul_mul,
    Matrix.mul_smul,
    Matrix.smul_apply,smul_eq_mul,Local.normal,Local.chain,Option.elim,Bool.false_eq_true,
    ite_false,ite_true]
  ring

def index : Duo ≃ (Fin 2 → Id) where
  toFun d := ![d.1,d.2]
  invFun l := (l 0,l 1)
  left_inv _ := rfl
  right_inv l := by funext i;fin_cases i <;> rfl
end
end QED.ChainPilot.Twin.Ward.Link
end
