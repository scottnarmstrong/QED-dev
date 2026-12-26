/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CoilFactors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Real slices and pole tests for the marked routing
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked.Coil
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {gr : Graded.Grading κ}
open Complex MeasureTheory Filter Topology
open QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.PowerCounting QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.TwoLoop
open Mixed (Linear Col basis realize)
noncomputable section
variable {P : Params} {D : Ct} {p' p : Momentum} {L : ℕ}

def ax (t : ℝ) : CVec →+ Vec where
  toFun v := Frame.axis v t
  map_zero' := by ext; simp [Frame.axis]
  map_add' := by intros; ext; simp [Frame.axis]; ring

theorem ax_cv (t : ℝ) (p : Vec) : ax t (cv p) = p := by
  ext; simp [ax,Frame.axis,cv]

def applyRow (p' p : Vec) (w : CLoops L) : Linear L →+ CVec where
  toFun a := (∑ j, a (.inl j) • w j) + (a (.inr false) • cv p + a (.inr true) • cv p')
  map_zero' := by simp
  map_add' := by intro x y; simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]; abel

theorem applyRow_ax (p' p : Vec) (w : CLoops L) (a : Linear L) (t : ℝ) :
    ax t (applyRow p' p w a) = realize p' p (ax t ∘ w) a := by
  simp only [applyRow,realize,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_add,map_sum,
    map_zsmul,ax_cv,Function.comp_apply]

theorem path_real (p' p : Vec) (b : Times L) (x : PowerCounting.Loops L)
    (a : Linear L) (t : ℝ) :
    realize p' p (path b x t) a = Frame.axis (applyRow p' p (point b x) a) t :=
  (applyRow_ax p' p _ a t).symm

theorem equal_lc (p' p : Vec) (w : CLoops L) (a : Linear L) :
    applyRow p' p w a = lc (fun i => a (.inl i))
      (a (.inr false) • p + a (.inr true) • p') w := by
  funext i
  simp only [applyRow,AddMonoidHom.coe_mk,ZeroHom.coe_mk,PowerCounting.lc,cv,Pi.add_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  simp only [zsmul_eq_mul]
  push_cast
  rfl

def At (p' p : Vec) (b : Times L) (a : Linear L) (m : ℝ) :=
  |realize p' p (base b) a 0| < m

theorem off {b : Times L} {a : Linear L} {m M : ℝ} (hm : 0 < m)
    (h : At p' p b a m) (hl : m ≤ M) (x : PowerCounting.Loops L) :
    denC M 0 (applyRow p' p (point b x) a) ≠ 0 := by
  let r := fun i => a (.inl i)
  let v := a (.inr false) • p + a (.inr true) • p'
  let d := realize p' p (base b) a 0
  have h₁ : d^2 < (1-sq3 0)*m^2 := by
    have hh : |d| < m := h
    simpa [sq3,sq_abs] using pow_lt_pow_left₀ hh (abs_nonneg _) (show 2 ≠ 0 by decide)
  have h₂ (z : Spaces L) : PowerCounting.offset r v (fun _ => b) z =
      project 0 (reading r z + Fin.tail v) + d := by
    simp [PowerCounting.offset,PowerCounting.project,d,reading,realize,Finset.sum_apply,base,r,v]
  obtain ⟨δ,hδ⟩ := give_gap hm h₁ h₂
  rw [equal_lc]
  exact hδ.final_ne (pow_le_pow_left₀ hm.le hl 2) le_rfl _
end
end QED.ChainPilot.Marked.Coil
end
