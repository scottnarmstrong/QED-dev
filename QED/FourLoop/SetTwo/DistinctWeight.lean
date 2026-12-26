/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DistinctBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Independent spectral weights with endpoint cancellation on each photon
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QFT.Fold.Extension QFT.Fold
open QFT.Corner (J μ square inside)
open QED.ChainPilot.Same.Folded
open Tube (strip turn totalAt tensor)
open QED.ChainPilot.KS (Physical)
variable {k : CVec} {y : Space} {b : ℝ}
open Tube (oneLoop)
open QED.ChainPilot.Mixed (basis Ends)
open QED.OrderNine.Campaign
variable {r : ℕ} {p' p : Vec} {S : Outer r}

open QFT.Corner (one_has)
open QED.ChainProof.SetALinkV QED.ChainProof.SetANest QED.PowerCounting.Detour
open QED.OrderNine.Campaign.Ledger
variable {N : ℕ} {H : Host}
variable {q : ℂ} {u : ℝ} {i : Fin 6}

def density (P : Params) (u : ℝ) := simple (profileAt P) u / u^4

theorem weight_int (hp : Regulated P) : Integrable (density P) μ := by
  have hm : Measurable (density P) :=
    (simple_meas (suitable hp)).div (measurable_id.pow_const _)
  refine (one_has.1.const_mul (4*endpoint P)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [inside] with u hu
  have hv := hu.1
  rw [density,simple,Real.norm_eq_abs,abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),
    abs_of_pos (pow_pos hv 3),abs_of_pos (pow_pos hv 4),mul_one,div_le_iff₀ (pow_pos hv 4)]
  have hb := endpoint_pos P
  refine (mul_le_mul_of_nonneg_left (fourth hp u) (by positivity : (0:ℝ) ≤ 4*u^3)).trans ?_
  rw [show 4*u^3*(endpoint P*u^4) = 4*endpoint P*u^4*u^3 by ring]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hv.le hu.2.le)

def part (P : Params) (q : ℂ) (u : ℝ) := (simple (profileAt P) u : ℂ) * frac q u

theorem integrate (hp : Regulated P) (hq : q ∈ region) :
    Integrable (part P q) μ ∧ (∫ u, part P q u ∂μ) = QFT.Fold.Extension.one (profileAt P) q :=
  ⟨estimate (simple_meas (suitable hp)) measurable_id (simple_int (suitable hp)) inside hq,rfl⟩

theorem bound (P : Params) (hq : q ∈ region) (hu : u ∈ J) :
    ‖part P q u‖ ≤ 5 * |density P u| := by
  rw [part,norm_mul,norm_real,Real.norm_eq_abs,density,abs_div,abs_of_pos (pow_pos hu.1 4),
    ←mul_div_assoc,le_div_iff₀ (pow_pos hu.1 4)]
  refine le_trans (b:=u^4*‖frac q u‖*|simple (profileAt P) u|) (le_of_eq (by ring)) ?_
  exact mul_le_mul_of_nonneg_right (frac_cancel hq hu) (abs_nonneg _)

def weight (P : Params) (v : ℝ × ℝ) := density P v.1 * density P v.2

theorem integrable (hp : Regulated P) : Integrable (weight P) square :=
  (weight_int hp).mul_prod (weight_int hp)
end
end QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct
end
