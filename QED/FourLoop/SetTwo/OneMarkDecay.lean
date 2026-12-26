/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.OneMarkRadial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A common integrable envelope for all shell arguments at fixed masses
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

def loss (a : ℝ) := 1 + 1 / a^2

theorem loss_pos (a : ℝ) : 0 < loss a := by unfold loss; positivity

theorem ratio_le (ha : 0 < a) (hx : 0 ≤ x) : (1+x)/(x+a^2) ≤ loss a := by
  have h := sq_pos_of_pos ha
  rw [div_le_iff₀ (by positivity)]
  unfold loss
  rw [add_mul,one_mul,mul_add,one_div,inv_mul_cancel₀ h.ne']
  linarith [mul_nonneg (inv_nonneg.mpr h.le) hx]

def costD (P : Params) := |P.Λ^2-P.mγ^2| * loss P.mγ * loss P.Λ

theorem costD_nn (P : Params) : 0 ≤ costD P :=
  mul_nonneg (mul_nonneg (abs_nonneg _) (loss_pos _).le) (loss_pos _).le

theorem d_le (hp : Regulated P) (hx : 0 ≤ x) :
    (1+x)^2 * |photonD P.mγ P.Λ x| ≤ costD P := by
  have hg := hp.hγ
  have hl := hp.hΛ
  have e : photonD P.mγ P.Λ x =
      (P.Λ^2-P.mγ^2) / (x+P.mγ^2) / (x+P.Λ^2) := by
    unfold photonD
    field_simp
    ring
  rw [e,abs_div,abs_div,abs_of_pos (show 0 < x+P.mγ^2 by positivity),
    abs_of_pos (show 0 < x+P.Λ^2 by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_mul
    (mul_le_mul_of_nonneg_left (ratio_le hg hx) (abs_nonneg (P.Λ^2-P.mγ^2)))
    (ratio_le hl hx) (by positivity) (mul_nonneg (abs_nonneg _) (loss_pos _).le))
  ring

def cap (P : Params) (B : ℝ) := |units P| * B * costD P ^ 2

theorem cap_nn (P : Params) (h : 0 ≤ B) : 0 ≤ cap P B := by unfold cap; positivity

theorem Test.decay (h : Test P B f) (hp : Regulated P) (hx : 0 ≤ x) :
    ‖radial P f x‖ ≤ cap P B * (1+x^2)⁻¹ := by
  have hb := h.positive
  rw [Real.norm_eq_abs,radial,max_eq_left hx,abs_mul,abs_mul,abs_mul,abs_of_nonneg hx,
    abs_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ ≤ |units P| * (B*(1+x)) * (1+x) * |photonD P.mγ P.Λ x|^2 * (1+x)^2 := by
        have h₁ : 1+x^2 ≤ (1+x)^2 := by nlinarith
        gcongr
        · exact h.real_le hp hx
        · linarith
    _ = |units P| * B * ((1+x)^2 * |photonD P.mγ P.Λ x|)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (d_le hp hx) _) (by positivity)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
