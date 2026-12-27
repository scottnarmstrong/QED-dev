/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxisMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Collapse an integrated end to the identity and the external slash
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

variable {A B : Vec → ℂ}

def Shape (p : Vec) (M : Mat) : Prop :=
  ∃ a b : ℂ, M = a • (1:Mat) + b • slash p

theorem Density.slash_mean (h : Density P p f A B) (hp : Regulated P) (hs : Plane p) :
    ∃ z : ℂ, Gives (fun x => f x • slashC (shifted P x)) (z • QED.Dirac.slash p) := by
  obtain ⟨z,hz⟩ := h.moment hp hs
  have he (i : Id) :
      Average (fun x => f x * cov (shifted P x) i) (z * cov (cv p) i) := by
    have hi : Average (fun x => shifted P x i * f x) (z * cv p i) :=
      ⟨((coordinate hp i).mul h.size).int (by decide),hz i⟩
    rw [cov,mul_left_comm]
    exact (hi.left _).eq fun x => by unfold cov; ring
  refine ⟨z,?_⟩
  simp only [← slashC_cv,slash_form,Finset.smul_sum,smul_smul]
  exact Gives.sum (F:=fun i x => (f x * cov (shifted P x) i) • gamma i)
    fun i => (he i).smul _

theorem Density.spin (h : Density P p f A B) (hp : Regulated P) (hs : Plane p) (m : ℝ) :
    ∃ M, Gives (fun x => f x • numC m (cv p + shifted P x)) M ∧ Shape p M := by
  let b := ∫ x, f x
  have hb : Average f b := ⟨h.size.int (by decide),rfl⟩
  obtain ⟨z,hz⟩ := h.slash_mean hp hs
  have hv := (hb.smul ((m:ℂ) • (1:Mat))).sub ((hb.smul (slash p)).add hz)
  refine ⟨_,hv.eq ?_,b*m,-(b+z),?_⟩
  · intro x
    simp only [numC,slash_add_complex,slashC_cv,smul_sub,smul_add]
  · rw [smul_smul,neg_smul,add_smul,sub_eq_add_neg]

theorem end_shape (hp : Regulated P) (hs : Plane p)
    (hv : |p 0-P.m| < Marked.Coil.delta P / 2)
    (hf : Invariant P 0 n f) (hn : n ≤ -6) :
    ∃ M, Gives (fun x => f x • S P.m (cv p + shifted P x)) M ∧ Shape p M := by
  obtain ⟨A,B,h⟩ := density hf (Invariant.inv_den (heavy hp hv)) (by omega)
  obtain ⟨M,hM,hS⟩ := h.spin hp hs P.m
  exact ⟨M,hM.eq (fun x => by simp only [lawDen,S,epC,smul_smul]),hS⟩
end
end QED.ChainPilot.Twin.Ward.Axial
end
