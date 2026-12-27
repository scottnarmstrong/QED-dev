/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardMoment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Separable zero-integral contributions on the product space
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

abbrev plane := (volume : Measure Vec).prod (volume : Measure Vec)
def Vanishes (f : Vec × Vec → ℂ) := Integrable f plane ∧ (∫ x, f x ∂plane) = 0

variable {f g : Vec × Vec → ℂ}

theorem Vanishes.add (hf : Vanishes f) (hg : Vanishes g) :
    Vanishes (fun x => f x + g x) :=
  ⟨hf.1.add hg.1,by rw [integral_add hf.1 hg.1,hf.2,hg.2,add_zero]⟩

theorem Vanishes.smul (c : ℂ) (hf : Vanishes f) :
    Vanishes (fun x => c * f x) :=
  ⟨hf.1.const_mul c,by rw [integral_const_mul,hf.2,mul_zero]⟩

theorem Vanishes.sum {ι : Type*} [Fintype ι] {f : ι → Vec × Vec → ℂ}
    (h : ∀ i, Vanishes (f i)) : Vanishes (fun x => ∑ i, f i x) := by
  have hi : ∀ i ∈ (Finset.univ : Finset ι), Integrable (f i) plane := fun i _ => (h i).1
  exact ⟨integrable_finsetSum _ hi,by
    rw [integral_finsetSum _ hi]
    exact Finset.sum_eq_zero (fun i _ => (h i).2)⟩

theorem Vanishes.swap (hf : Vanishes f) : Vanishes (fun x => f x.swap) :=
  ⟨hf.1.swap,(integral_prod_swap f).trans hf.2⟩

theorem Vanishes.transfer (hf : Vanishes f) :
    Integrable (fun x : E 2 => f (x 0,x 1)) ∧ (∫ x : E 2, f (x 0,x 1)) = 0 := by
  have h := volume_preserving_finTwoArrow Vec
  rw [Measure.volume_eq_prod] at h
  exact ⟨h.integrable_comp_of_integrable hf.1,(h.integral_comp' f).trans hf.2⟩

theorem separable {a b : Vec → ℂ} (ha : Integrable a ∧ (∫ x, a x) = 0) (hb : Integrable b) :
    Vanishes (fun x => a x.1 * b x.2) :=
  ⟨ha.1.mul_prod hb,by rw [integral_prod_mul,ha.2,zero_mul]⟩
end
end QED.ChainPilot.Twin.Ward
end
