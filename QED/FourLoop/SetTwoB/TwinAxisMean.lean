/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxisRotate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Entrywise averages and absolutely integrable products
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

variable {α : Type*} [MeasureSpace α] {r s : α → ℂ} {w : ℂ}
    {F G : α → Mat} {M N : Mat}

def Average (r : α → ℂ) (z : ℂ) := Integrable r ∧ (∫ x, r x) = z

def Gives (F : α → Mat) (M : Mat) :=
  ∀ i j, Average (fun x => F x i j) (M i j)

namespace Average

theorem eq (h : Average r z) (he : ∀ x, s x = r x) : Average s z := (funext he).symm ▸ h

theorem add (hr : Average r z) (hs : Average s w) :
    Average (fun x => r x + s x) (z+w) :=
  ⟨hr.1.add hs.1,by rw [integral_add hr.1 hs.1,hr.2,hs.2]⟩

theorem sub (hr : Average r z) (hs : Average s w) :
    Average (fun x => r x - s x) (z-w) :=
  ⟨hr.1.sub hs.1,by rw [integral_sub hr.1 hs.1,hr.2,hs.2]⟩

theorem left (c : ℂ) (hr : Average r z) : Average (fun x => c*r x) (c*z) :=
  ⟨hr.1.const_mul _,by rw [integral_const_mul,hr.2]⟩

theorem right (c : ℂ) (hr : Average r z) : Average (fun x => r x*c) (z*c) :=
  ⟨hr.1.mul_const _,by rw [integral_mul_const,hr.2]⟩

theorem sum {ι : Type*} [Fintype ι] {r : ι → α → ℂ} {z : ι → ℂ}
    (h : ∀ i, Average (r i) (z i)) : Average (fun x => ∑ i, r i x) (∑ i, z i) := by
  have hi (i : ι) (_ : i ∈ Finset.univ) := (h i).1
  exact ⟨integrable_finsetSum _ hi,by
    rw [integral_finsetSum _ hi]
    exact Finset.sum_congr rfl fun i _ => (h i).2⟩

theorem prod (hf : Average f z) (hg : Average g w) :
    Average (fun x : E 2 => f (x 0) * g (x 1)) (z*w) := by
  have h := volume_preserving_finTwoArrow Vec
  rw [Measure.volume_eq_prod] at h
  have he := h.integral_comp' (fun x => f x.1 * g x.2)
  rw [integral_prod_mul,hf.2,hg.2] at he
  exact ⟨h.integrable_comp_of_integrable (hf.1.mul_prod hg.1),he⟩

theorem prod' (hf : Average f z) (hg : Average g w) :
    Average (fun x : E 2 => f (x 1) * g (x 0)) (z*w) := by
  rw [mul_comm]
  exact (hg.prod hf).eq fun _ => mul_comm _ _

end Average
end
end QED.ChainPilot.Twin.Ward.Axial
end
