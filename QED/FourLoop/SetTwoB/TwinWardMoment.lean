/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardWeight
public import QED.FourLoop.SetTwo.DriveGrowth
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Odd first moments vanish for each Pauli–Villars mass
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

theorem drop_three (x : Vec) : jb 8 x * (1+‖x‖) ≤ jb 5 x := by
  have h : 1 ≤ 1+‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hp := zero_lt_one.trans_le h
  unfold jb
  rw [inv_mul_eq_div,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← pow_succ']
  exact pow_le_pow_right₀ h (by decide)

theorem translates (hp : Regulated P) (ht : 4 ≤ T) (hf : Drive.Growth 1 F) :
    ∃ B, Translates (radius P) B (fun k => radial P T k * F k) := by
  obtain ⟨L,hL,h⟩ := hf.price
  have hr := (room hp).1
  have hpr := price_nn P
  refine ⟨price P * (L * (7+|radius P|)), by positivity,
    fun b hb x => (smooth hp ht hb x).mul (hf.diff _),?_⟩
  intro b hb x
  rw [norm_mul]
  have hv := h (turn b x)
  rw [pow_one] at hv
  have h' := hv.trans (mul_le_mul_of_nonneg_left (Tube.size hr hb x) hL)
  have hn : 0 ≤ jb 8 x := by unfold jb; positivity
  refine (mul_le_mul (radial_bound hp ht hb x) h' (norm_nonneg _) (by positivity)).trans ?_
  convert mul_le_mul_of_nonneg_left (drop_three x)
    (show 0 ≤ price P * (L * (7+|radius P|)) by positivity) using 1
  ring

def shifted (P : Params) := turn (-Marked.Coil.delta P)

def first (P : Params) (T : ℝ) (i j : Id) (x : Vec) :=
  radial P T (shifted P x) * slashC (shifted P x) i j

theorem first_zero (hp : Regulated P) (ht : 4 ≤ T) (i j : Id) :
    Integrable (first P T i j) ∧ (∫ x, first P T i j x) = 0 := by
  obtain ⟨_,h⟩ := translates hp ht (Drive.Growth.slash i j)
  refine ⟨h.int (in_room hp), odd h (in_room hp) ?_⟩
  intro k
  have hn : slashC (-k) = -slashC k := by
    simp only [slashC, Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,neg_smul]
  rw [radial_neg,hn,Matrix.neg_apply,mul_neg]
end
end QED.ChainPilot.Twin.Ward
end
