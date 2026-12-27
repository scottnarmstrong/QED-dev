/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxisTip
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Absolute convergence of products along one electron line
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Axial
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

variable {f g : Vec → ℂ} {n a : ℤ} {i j : Id}

def Cost (n : ℤ) (H : Vec → Mat) := ∀ i j, Order n (fun x => H x i j)

namespace Cost

variable {F G : Vec → Mat}

theorem const (M : Mat) : Cost 0 (fun _ => M) := fun i j => Order.const (M i j)

theorem mul (hf : Cost n F) (hg : Cost a G) : Cost (n+a) (fun x => F x * G x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Order.sum (f:=fun k x => F x i k * G x k j) fun k => (hf i k).mul (hg k j)

theorem left (M : Mat) (hf : Cost n F) : Cost n (fun x => M * F x) := by
  simpa only [zero_add] using (const M).mul hf

theorem right (M : Mat) (hf : Cost n F) : Cost n (fun x => F x * M) := by
  simpa only [add_zero] using hf.mul (const M)

theorem smul (hf : Cost n F) (hg : Order a g) :
    Cost (a+n) (fun x => g x • F x) :=
  fun i j => hg.mul (hf i j)

theorem contracted (hf : Cost n F) : Cost n (fun x => wrap (F x)) := by
  intro i j
  simp only [wrap,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact Order.sum (f:=fun a x => signAt a * (gamma a * F x * gamma a) i j)
    fun a => (((hf.left _).right _) i j).left _

theorem electron (hp : Regulated P) (hv : |p 0-P.m| < Marked.Coil.delta P / 2) :
    Cost (-1) (fun x => S P.m (cv p + shifted P x)) := by
  intro i j
  exact ((heavy hp hv).inv (denom_cont _ _ _)).mul (grow hp (cv p) (Drive.Growth.num P.m i j))

theorem gives (hf : Cost n F) (hn : n ≤ -5) : ∃ M, Gives F M :=
  ⟨Matrix.of (fun i j => ∫ x, F x i j),fun i j => ⟨(hf i j).int hn,rfl⟩⟩

end Cost
end
end QED.ChainPilot.Twin.Ward.Axial
end
