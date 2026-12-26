/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendBoost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An explicit transfer interval common to all graphs of bounded size
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}

open OrderNine

/-- b is a strict upper bound for the vertex count. -/
def fraction (P : Params) (b : ℕ) : ℝ :=
  min (1/b) (min P.mγ P.Λ / (4 * b * P.m))

def interval (P : Params) (b : ℕ) := fraction P b * P.m^2

variable {P : Params} {b : ℕ}

theorem fraction_pos (h : Regulated P) (hb : 0 < b) : 0 < fraction P b := by
  have := h.hm
  have := lt_min h.hγ h.hΛ
  unfold fraction
  positivity

theorem interval_pos (h : Regulated P) (hb : 0 < b) : 0 < interval P b :=
  mul_pos (fraction_pos h hb) (sq_pos_of_pos h.hm)

theorem fraction_le (P : Params) (hb : 0 < b) :
    (b:ℝ) * fraction P b ≤ 1 := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have ha : fraction P b ≤ 1/b := min_le_left _ _
  rw [mul_comm]
  exact (le_div_iff₀ hb').mp ha

theorem fraction_small (h : Regulated P) (hb : 0 < b) : fraction P b ≤ 1 := by
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  exact le_trans (one_mul (fraction P b)).symm.le
    ((mul_le_mul_of_nonneg_right hb' (fraction_pos h hb).le).trans (fraction_le P hb))

theorem photon_reserve (h : Regulated P) (hb : 0 < b) :
    (b:ℝ) * fraction P b * (2 * P.m) < min P.mγ P.Λ := by
  have hm := h.hm
  have hu := (le_div_iff₀ (show 0 < 4*(b:ℝ)*P.m by positivity)).mp
    (show fraction P b ≤ min P.mγ P.Λ / (4 * b * P.m) from min_le_right _ _)
  linarith only [hu,lt_min h.hγ h.hΛ]

variable {t z D : ℝ}

theorem spin_slack (hp : Regulated P) (hb : 0 < b) (hD : 0 < D)
    (ht : t^2 < D * (P.m^2 + interval P b)) (hz : |z| ≤ 1 - fraction P b) :
    (t*z)^2 < D * P.m^2 := by
  have r := fraction_pos hp hb
  have h := fraction_small hp hb
  have hm := hp.hm
  have hz' : z^2 ≤ 1-fraction P b := by
    nlinarith [sq_abs z,abs_nonneg z]
  rw [mul_pow]
  calc
    _ ≤ D * (P.m^2 + interval P b) * (1-fraction P b) :=
      mul_le_mul ht.le hz' (sq_nonneg _) ((sq_nonneg _).trans ht.le)
    _ = D * P.m^2 * (1-fraction P b ^2) := by unfold interval; ring
    _ < D * P.m^2 := mul_lt_of_lt_one_right (by positivity) (by nlinarith [sq_pos_of_pos r])

theorem photon_slack (hp : Regulated P) (hb : 0 < b) (hD : 0 < D)
    (ht : t^2 < D * (P.m^2 + interval P b)) (hz : |z| ≤ (b:ℝ) * fraction P b) :
    (t*z)^2 < D * (min P.mγ P.Λ)^2 := by
  have hm := hp.hm
  have hf : interval P b ≤ P.m^2 := mul_le_of_le_one_left (sq_nonneg _) (fraction_small hp hb)
  have ht' : t^2 ≤ D * (2 * P.m)^2 :=
    ht.le.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg P.m]) hD.le)
  have hz' : |z| * (2 * P.m) < min P.mγ P.Λ :=
    (mul_le_mul_of_nonneg_right hz (by positivity)).trans_lt (photon_reserve hp hb)
  calc
    _ = t^2 * z^2 := mul_pow ..
    _ ≤ D * (2*P.m)^2 * z^2 := mul_le_mul_of_nonneg_right ht' (sq_nonneg _)
    _ = D * (|z| * (2*P.m))^2 := by rw [mul_pow |z|,sq_abs];ring
    _ < _ := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hz' (by positivity) (by decide)) hD

end
end QED.PowerCounting
end
