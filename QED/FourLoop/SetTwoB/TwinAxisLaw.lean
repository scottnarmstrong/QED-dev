/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxisSquare
public import QED.FourLoop.SetTwoB.TwinAxisFact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A product rule for contour weights depending on a single invariant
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

variable {q : CVec}

structure Invariant (P : Params) (q : CVec) (n : ℤ) (f : Vec → ℂ) : Prop where
  size : Order n f
  grad : ∃ A, Order (n-2) A ∧ ∀ i, Tracks i f (fun x => A x * cov (q+shifted P x) i)

namespace Invariant

theorem eq (hf : Invariant P q n f) (h : ∀ x, g x = f x) :
    Invariant P q n g := (funext h).symm ▸ hf

theorem mul (hf : Invariant P q n f) (hg : Invariant P q a g) :
    Invariant P q (n+a) (fun x => f x * g x) := by
  obtain ⟨A,hA,hf'⟩ := hf.grad
  obtain ⟨B,hB,hg'⟩ := hg.grad
  refine ⟨hf.size.mul hg.size,fun x => A x * g x + f x * B x,?_,fun i =>
    ((hf' i).mul (hg' i)).eq (fun x => by ring)⟩
  exact ((hA.mul hg.size).mono (by omega)).add ((hf.size.mul hB).mono (by omega))

theorem left (hf : Invariant P q n f) (c : ℂ) :
    Invariant P q n (fun x => c*f x) := by
  obtain ⟨A,hA,hf'⟩ := hf.grad
  refine ⟨hf.size.left _,_,hA.left c,fun i => ((hf' i).left c).eq (fun x => ?_)⟩
  exact mul_assoc _ _ _

theorem square (hp : Regulated P) (q : CVec) :
    Invariant P q 2 (Q P q) :=
  ⟨grow hp q Drive.Growth.square,_,Order.const 2,Axial.grad P q⟩

theorem inv_den {M : ℝ} (h : Apart (lawDen q M P)) :
    Invariant P q (-2) (fun x => (lawDen q M P x)⁻¹) := by
  have hv := h.inv (denom_cont P q M)
  refine ⟨hv,_,(hv.mul hv).left (-2),fun i => ?_⟩
  have hd : Tracks i (lawDen q M P) (fun x => 2 * cov (q+shifted P x) i) := by
    unfold lawDen
    simpa only [denC,ofReal_zero,zero_mul,sub_zero,add_zero,Q] using
      (Axial.grad P q i).add (Tracks.const i ((M:ℂ)^2))
  exact (hd.inv h.ne).eq fun x => by ring

end Invariant
end
end QED.ChainPilot.Twin.Ward.Axial
end
