/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.OneMarkFixed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The actual shell line as a linear functional of the analytic insertion
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}

open QED.ChainPilot.Dispersion.Continuation (link Matches Expansion)
open Tube.Second (threshold)
variable {f : ℂ → ℂ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Dispersion.Continuation (inside region)
open Tube.Second (threshold_pos)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform (Cover)
variable {T : ℝ} {L : ℕ} {C : Plate n r s}
variable {B : ℝ}
open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger
open QED.ChainPilot.Dispersion.Continuation (exists_expansion)
open QED.ChainProof.SetANestedAt QED.ChainProof.SetAPauli
open QED.GradedProof.RPi4 QED.ChainProof.SetCRegDisp
open scoped Real
open QED.TwoLoop.UnitVPLink
open Set
variable {a b x : ℝ}

def radial (P : Params) (f : ℂ → ℂ) (x : ℝ) :=
  units P * (f ↑(max x (0:ℝ))).re * max x 0 * photonD P.mγ P.Λ (max x 0) ^ 2

theorem real_mem (hp : Regulated P) (hx : 0 ≤ x) : (x:ℂ) ∈ zone P := by
  change -(Tube.Second.threshold P ^ 2) < QFT.Fold.Extension.height (x:ℂ)
  simpa only [QFT.Fold.Extension.height,ofReal_re,ofReal_im,mul_zero,sub_zero] using
    (neg_lt_zero.mpr (sq_pos_of_pos (threshold_pos hp))).trans_le hx

theorem Valid.line_eq (h : Valid P f) (hp : Regulated P) : line P = radial P f := by
  funext x
  unfold line radial setAR
  by_cases hx : 0 < x
  · rw [ite_eq_left hx,max_eq_left hx.le,
      h.2 x ((neg_lt_zero.mpr (sq_pos_of_pos (threshold_pos hp))).trans hx)]
    unfold Tube.Second.form
    ring
  simp [hx,max_eq_right (not_lt.mp hx)]

theorem Test.continuous (h : Test P B f) (hp : Regulated P) : Continuous (radial P f) := by
  have hf : Continuous fun x : ℝ => f ↑(max x (0:ℝ)) :=
    h.cont.comp_continuous (by fun_prop) (fun _ => real_mem hp (le_max_right _ _))
  have hd : Continuous fun x : ℝ => photonD P.mγ P.Λ (max x 0) := by
    have hg := hp.hγ
    have hl := hp.hΛ
    unfold photonD
    refine Continuous.sub (continuous_const.div (by fun_prop) fun x => ?_)
      (continuous_const.div (by fun_prop) fun x => ?_)
    all_goals
      have : 0 ≤ max x 0 := le_max_right _ _
      positivity
  exact ((continuous_const.mul (Complex.continuous_re.comp hf)).mul (continuous_id.max continuous_const)).mul (hd.pow 2)

theorem Test.real_le (h : Test P B f) (hp : Regulated P) (hx : 0 ≤ x) :
    |(f x).re| ≤ B * (1+x) := by
  refine (abs_re_le_norm _).trans ?_
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx] using h.bound x (real_mem hp hx)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
