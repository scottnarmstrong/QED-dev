/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLineBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A common dimensionless opening for the two photon masses
-/

@[expose] public section

open MeasureTheory Filter Topology Complex Metric Set QED.WickModel
open scoped Real
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.TwoLoop.UnitVPLink (photonD)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
noncomputable section
open Resolvent (Fits Rule)
variable {P : Params} {f g : ℂ → ℂ} {z : ℂ} {r B C K a b s t x y : ℝ}
variable {R S : ℝ → ℝ} {ι : Type} {l : Filter ι}

open Tube.Second (threshold threshold_pos)

def lo (P : Params) := P.mγ/P.m
def hi (P : Params) := P.Λ/P.m
def opening (P : Params) := (threshold P/P.m)^2

theorem opening_pos (hp : Regulated P) : 0 < opening P :=
  sq_pos_of_pos (div_pos (threshold_pos hp) hp.hm)

theorem opening_le (hp : Regulated P) : opening P ≤ 1 := by
  have h : threshold P / P.m ≤ 1 := (div_le_one hp.hm).mpr (min_le_left _ _)
  simpa only [opening,one_pow] using pow_le_pow_left₀ (div_pos (threshold_pos hp) hp.hm).le h 2

theorem opening_lo (hp : Regulated P) : opening P ≤ lo P ^ 2 :=
  pow_le_pow_left₀ (div_pos (threshold_pos hp) hp.hm).le
    (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hp.hm.le) 2

theorem opening_hi (hp : Regulated P) : opening P ≤ hi P ^ 2 :=
  pow_le_pow_left₀ (div_pos (threshold_pos hp) hp.hm).le
    (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hp.hm.le) 2

theorem opening_eq (hp : Regulated P) : P.m^2 * opening P = threshold P ^ 2 := by
  have := hp.hm
  unfold opening
  field_simp

def Near (P : Params) (s : ℝ) (z : ℂ) :=
  z ∈ closedBall (s:ℂ) (2 * (opening P / 8 * (1+s)))

theorem Near.small (h : Near P s z) : ‖z-(s:ℂ)‖ ≤ opening P * (1+s)/4 := by
  rw [Near,mem_closedBall,dist_eq_norm] at h
  linarith

theorem Near.norm (h : Near P s z) (hp : Regulated P) (hs : 0 < s) :
    ‖z‖ ≤ 2*(1+s) := by
  have he : ‖(s:ℂ)‖ = s := by rw [norm_real,Real.norm_eq_abs,abs_of_pos hs]
  nlinarith [h.small,norm_sub_norm_le z (s:ℂ),opening_le hp]
theorem Near.real (h : Near P s z) : s - opening P * (1+s)/4 ≤ z.re := by
  have he := (abs_re_le_norm (z-(s:ℂ))).trans h.small
  rw [sub_re,ofReal_re,abs_le] at he
  linarith

theorem Near.lower (h : Near P s z) (hp : Regulated P) (hs : 0 < s)
    (ha : opening P ≤ a) : opening P / 2 * (1+s) ≤ ‖z+(a:ℂ)‖ := by
  apply le_trans _ (re_le_norm _)
  rw [Complex.add_re,ofReal_re]
  nlinarith [opening_le hp,opening_pos hp,h.real]

theorem Near.nz (h : Near P s z) (hp : Regulated P) (hs : 0 < s)
    (ha : opening P ≤ a) : z+(a:ℂ) ≠ 0 := by
  have := opening_pos hp
  exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (h.lower hp hs ha))

theorem Near.mem (h : Near P s z) (hp : Regulated P) (hs : 0 < s) :
    (P.m^2:ℝ) * z ∈ zone P := by
  have hi := (abs_im_le_norm (z-(s:ℂ))).trans h.small
  rw [sub_im,ofReal_im,sub_zero,abs_le] at hi
  have he : -opening P < z.re - 2*z.im := by
    nlinarith [opening_le hp,opening_pos hp,h.real]
  have hh := mul_lt_mul_of_pos_left he (sq_pos_of_pos hp.hm)
  rw [mul_neg,opening_eq hp] at hh
  change -(threshold P ^ 2) < QFT.Fold.Extension.height _
  simp only [QFT.Fold.Extension.height,Complex.mul_re,Complex.mul_im,ofReal_re,ofReal_im,
    zero_mul,add_zero,sub_zero]
  linarith

end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end
