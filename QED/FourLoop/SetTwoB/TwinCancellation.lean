/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A bound independent of the separation between the two regulator masses
-/

@[expose] public section
open Real MeasureTheory Filter Topology Set
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin
noncomputable section
open QED.ChainPilot.Same (PV)
open QED.ChainPilot.Same.Folded
open QED.ChainPilot.Same.Spectral (fourth fourth_pos fourth_nn fourth_sq)
open QFT.Corner (J μ square inside both one_has)
variable {a b c d u v L : ℝ}

theorem ratio {x y : ℝ} (hy : 0 < y) (hx : y ≤ x) (hc : 0 ≤ c)
    (h : c * (x^4 - y^4) ≤ y^4) :
    c * (area / y - area / x) ≤ area / y := by
  have hx' := hy.trans_le hx
  have hh := mul_le_mul_of_nonneg_left
    (show (x-y)*y^3 ≤ x^4-y^4 from sub_nonneg.mp (by
      rw [show x^4-y^4-(x-y)*y^3=(x-y)*x*(x^2+x*y+y^2) by ring]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) hx'.le) (by positivity))) hc
  have h₁ : c * (x-y) ≤ y := by
    apply le_of_mul_le_mul_right _ (pow_pos hy 3)
    rw [mul_assoc,← pow_succ']
    exact hh.trans h
  have h₂ := mul_le_mul_of_nonneg_left (h₁.trans hx) area_bounds.1
  field_simp
  linarith only [h₂]

theorem ordered (hb : 1 ≤ b) (ha : b ≤ a) (hc : 0 ≤ c) (he : c*(a-b) = b-1)
    (hl : 0 < L) (hL : L^4 ≤ b) :
    (∫ u, |c*(profile a u - profile b u) - profile b u| ∂μ) ≤ 2 / L := by
  have hi := finite hb
  have hj := finite (hb.trans ha)
  have hn : (fun u => |c*(profile a u-profile b u)-profile b u|) =
      fun u => profile b u + c*(profile b u - profile a u) := by
    funext u
    have h := mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr (decreasing hb ha u))
    rw [abs_of_nonpos (sub_nonpos.mpr (h.trans (positive_profile hb _)))]
    ring
  have h₁ := zero_lt_one.trans_le hb
  have h₂ := h₁.trans_le ha
  have hs : fourth b ≤ fourth a := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ha)
  have he' : c*(fourth a ^ 4 - fourth b ^ 4) ≤ fourth b ^ 4 := by
    rw [fourth_power h₂.le,fourth_power h₁.le,he]
    linarith
  have hu : area / fourth b ≤ 1 / L :=
    div_le_div₀ (by norm_num) area_bounds.2 hl (Same.Spectral.lower hl hL)
  have hk : Integrable (fun u => profile b u - profile a u) μ := hi.sub hj
  rw [hn,integral_add hi (hk.const_mul c),integral_const_mul,integral_sub hi hj,
    scale hb,scale (hb.trans ha)]
  linarith only [ratio (fourth_pos h₁) hs hc he',hu,show 2/L = 1/L+1/L by ring]
end
end QED.ChainPilot.Twin
end
