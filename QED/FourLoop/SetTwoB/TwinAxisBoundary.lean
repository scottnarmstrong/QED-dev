/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxisLaw
public import QED.Integration.LoopWickLineIBP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Vanishing boundary flux on a non-real time contour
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

theorem along_growth (x : Vec) (i : Id) {l : Filter ℝ}
    (h : Tendsto (fun u => |x i+u|) l atTop) :
    Tendsto (fun u : ℝ => 1+‖x+u • step i‖) l atTop := by
  refine tendsto_atTop_mono (fun u => ?_) h
  have he : (x + u • step i) i = x i + u := by simp [step]
  rw [← he,← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans (le_add_of_nonneg_left zero_le_one)

theorem Tracks.integral_zero (hd : Tracks i f g) (hf : Order n f) (hn : n ≤ -1)
    (hg : Order a g) (ha : a ≤ -5) : (∫ x, g x) = 0 := by
  have hz := QED.Integration.LoopWick.integral_eq_zero_of_line_decay_loopWick
    (v:=step i) (F:=f) ((hg.int ha).const_mul (speed i)) hd
    (fun x => hf.zero_at hn (along_growth x i (tendsto_abs_atBot_atTop.comp
      (tendsto_atBot_add_const_left _ _ tendsto_id))))
    (fun x => hf.zero_at hn (along_growth x i (tendsto_abs_atTop_atTop.comp
      (tendsto_atTop_add_const_left _ _ tendsto_id))))
  rw [integral_const_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (speed_ne i)

def NullIntegral (f : Vec → ℂ) := Integrable f ∧ (∫ x, f x) = 0

theorem NullIntegral.add (hf : NullIntegral f) (hg : NullIntegral g) :
    NullIntegral (fun x => f x + g x) :=
  ⟨hf.1.add hg.1,by rw [integral_add hf.1 hg.1,hf.2,hg.2,add_zero]⟩

theorem NullIntegral.sub (hf : NullIntegral f) (hg : NullIntegral g) :
    NullIntegral (fun x => f x - g x) :=
  ⟨hf.1.sub hg.1,by rw [integral_sub hf.1 hg.1,hf.2,hg.2,sub_zero]⟩

theorem NullIntegral.eq (hf : NullIntegral f) (h : ∀ x, g x = f x) : NullIntegral g :=
  (funext h).symm ▸ hf

theorem NullIntegral.left (c : ℂ) (hf : NullIntegral f) : NullIntegral (fun x => c*f x) :=
  ⟨hf.1.const_mul _,by rw [integral_const_mul,hf.2,mul_zero]⟩
end
end QED.ChainPilot.Twin.Ward.Axial
end
