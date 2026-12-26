/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SpectraTail
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Absolute spectral weight after extracting the inverse square of the spectral coordinate
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Photon
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QFT.Fold.Extension QFT.Fold
open QFT.Corner (J μ square inside)
open QED.ChainPilot.Same.Folded
open Tube (strip turn totalAt tensor)
open QED.ChainPilot.KS (Physical)
variable {k : CVec} {y : Space} {b : ℝ}
variable {q : ℂ} {x u s A : ℝ}
open QFT.Corner (one_has)

def amount (P : Params) := 1 + (|P.c₁| * 1 + |P.c₂| * 1)
def adjusted (P : Params) (v : ℝ × ℝ) := weight (profileAt P) v / v.1^2

theorem corrected (hp : Regulated P) (hx : x ∈ J) (ht : u ∈ J) :
    |adjusted P (x,u)| ≤ 64*endpoint P*amount P / Real.sqrt (1-u) := by
  have hg := gaps ht
  have ha : 0 ≤ amount P := (suitable hp).positive
  have hb := endpoint_pos P
  have hh := hg.1.trans_le hg.2.1
  have hl := Real.sqrt_pos.mpr hg.1
  have hs := Real.sqrt_pos.mpr hh
  have hu := flux_bound (suitable hp) (div_pos hx.1 ht.1) ht
  have hx' : 0 < x^2 := sq_pos_of_pos hx.1
  have hk : |profileAt P x| ≤ endpoint P * x^2 :=
    (fourth hp _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx.1.le hx.2.le (show 2 ≤ 4 by decide)) hb.le)
  change |32 * profileAt P x * flux (profileAt P) (x/u) u / (1-u^4) / x^2| ≤ _
  rw [abs_div,abs_div,abs_mul,abs_mul,abs_of_pos hh,abs_of_pos hx',
    abs_of_pos (by norm_num : (0:ℝ)<32)]
  refine le_trans (b:=64*endpoint P*amount P / Real.sqrt (1-u^4)) ?_
    (div_le_div_of_nonneg_left (by positivity) hl (Real.sqrt_le_sqrt hg.2.1))
  refine le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 32))
      hu (abs_nonneg _) (by positivity)) hh.le) hx'.le) ?_
  change 32 * (endpoint P * x^2) * (2*amount P * Real.sqrt (1-u^4)) / _ / _ ≤ _
  field_simp
  rw [Real.sq_sqrt hh.le]
  rw [div_le_iff₀ hx.1]
  exact le_of_eq (by ring)

theorem adjusted_int (hp : Regulated P) : Integrable (adjusted P) square := by
  have h := (one_has.prod sqrt_moment).mul (64*endpoint P*amount P)
  have hm : Measurable (adjusted P) :=
    (weight_meas (suitable hp)).div (measurable_fst.pow_const _)
  refine h.1.mono' hm.aestronglyMeasurable ?_
  filter_upwards [QFT.Corner.both] with v hv
  rw [Real.norm_eq_abs]
  exact (corrected hp hv.1 hv.2).trans_eq (by ring)

theorem dominates (P : Params) {v : ℝ × ℝ} (hq : q ∈ region) (hx : v.1 ∈ J) :
    ‖sample (profileAt P) q v‖ ≤ 5 * |adjusted P v| := by
  have hv := hx.1
  rw [QFT.Fold.Extension.sample,QFT.Fold.Extension.response,norm_mul,norm_mul,norm_pow,norm_real,norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hv,adjusted,abs_div,abs_of_pos (sq_pos_of_pos hv)]
  rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hv)]
  refine le_trans (b:=v.1^4 * ‖frac q v.1‖ * |weight (profileAt P) v|) (le_of_eq (by ring)) ?_
  exact mul_le_mul_of_nonneg_right (frac_cancel hq hx) (abs_nonneg _)
end
end QED.ChainPilot.Marked.Coil.Panel.Photon
end
