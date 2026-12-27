/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardKernels
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Polynomial growth and decay on a translated four-momentum contour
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

structure Order (n : ℤ) (f : Vec → ℂ) : Prop where
  cont : Continuous f
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * (1+‖x‖)^n

namespace Order

theorem mono (hf : Order n f) (h : n ≤ a) : Order a f := by
  obtain ⟨C,hC,hf'⟩ := hf.bound
  exact ⟨hf.cont,C,hC,fun x => (hf' x).trans (mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right₀ (le_add_of_nonneg_right (norm_nonneg x)) h) hC)⟩

theorem eq (hf : Order n f) (h : ∀ x, g x = f x) : Order n g :=
  (funext h).symm ▸ hf

theorem const (c : ℂ) : Order 0 (fun _ => c) :=
  ⟨continuous_const,‖c‖,norm_nonneg _,by simp⟩

theorem add (hf : Order n f) (hg : Order n g) : Order n (fun x => f x + g x) := by
  obtain ⟨C,hC,hf'⟩ := hf.bound
  obtain ⟨D,hD,hg'⟩ := hg.bound
  refine ⟨hf.cont.add hg.cont,C+D,by positivity,fun x => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf' x) (hg' x))

theorem sub (hf : Order n f) (hg : Order n g) : Order n (fun x => f x - g x) := by
  obtain ⟨C,hC,hf'⟩ := hf.bound
  obtain ⟨D,hD,hg'⟩ := hg.bound
  refine ⟨hf.cont.sub hg.cont,C+D,by positivity,fun x => ?_⟩
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hf' x) (hg' x))

theorem mul (hf : Order n f) (hg : Order a g) : Order (n+a) (fun x => f x * g x) := by
  obtain ⟨C,hC,hf'⟩ := hf.bound
  obtain ⟨D,hD,hg'⟩ := hg.bound
  refine ⟨hf.cont.mul hg.cont,C*D,by positivity,fun x => ?_⟩
  rw [norm_mul,zpow_add₀ (by positivity : 1+‖x‖ ≠ 0),mul_mul_mul_comm C]
  exact mul_le_mul (hf' x) (hg' x) (norm_nonneg _) ((norm_nonneg _).trans (hf' x))

theorem left (c : ℂ) (hf : Order n f) : Order n (fun x => c*f x) := by
  simpa only [zero_add] using (const c).mul hf

theorem right (c : ℂ) (hf : Order n f) : Order n (fun x => f x*c) := by
  simpa only [add_zero] using hf.mul (const c)

theorem sum {ι : Type*} [Fintype ι] {f : ι → Vec → ℂ}
    (h : ∀ i, Order n (f i)) : Order n (fun x => ∑ i, f i x) := by
  classical
  have H (s : Finset ι) : Order n (fun x => ∑ i ∈ s, f i x) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨continuous_const,0,le_rfl,by simp⟩
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i).add ih
  exact H _

theorem int (hf : Order n f) (hn : n ≤ -5) : Integrable f := by
  obtain ⟨C,_,h⟩ := (hf.mono hn).bound
  refine ((integrable_jb (le_refl 5)).const_mul C).mono' hf.cont.aestronglyMeasurable
    (.of_forall fun x => ?_)
  simpa only [jb,zpow_neg,zpow_ofNat] using h x

theorem zero_at {α : Type*} {l : Filter α} {w : α → Vec}
    (hf : Order n f) (hn : n ≤ -1) (hw : Tendsto (fun t => 1+‖w t‖) l atTop) :
    Tendsto (fun t => f (w t)) l (𝓝 0) := by
  obtain ⟨C,_,h⟩ := (hf.mono hn).bound
  refine squeeze_zero_norm (fun t => h (w t)) ?_
  simpa only [zpow_neg,zpow_one,mul_zero,Function.comp_def] using
    (tendsto_inv_atTop_zero.comp hw).const_mul C

end Order
end
end QED.ChainPilot.Twin.Ward.Axial
end
