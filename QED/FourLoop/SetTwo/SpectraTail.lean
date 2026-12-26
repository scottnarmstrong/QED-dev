/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SpectraDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The regulated spectral profile vanishes at fourth order at the high-mass endpoint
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

theorem profile_delta (hs : 0 ≤ s) (x : ℝ) :
    |profile s x - slow 1| ≤ s*x^4 := by
  have hv := speed_range hs x
  have hh : 1-s*x^4 ≤ speed s x ^ 2 := by
    rcases le_total 0 (1-s*x^4) with h|h
    · exact (Real.sq_sqrt h).symm.le
    exact h.trans (sq_nonneg _)
  refine (slow_delta hv ⟨zero_le_one,le_rfl⟩).trans ?_
  rw [abs_of_nonpos (sub_nonpos.mpr hv.2)]
  nlinarith [hv.1,hv.2]

def endpoint (P : Params) :=
  1 + |P.c₁| * (P.M₁^2/P.m^2) + |P.c₂| * (P.M₂^2/P.m^2)

theorem endpoint_pos (P : Params) : 0 < endpoint P := by unfold endpoint; positivity

theorem fourth (hp : Regulated P) (x : ℝ) : |profileAt P x| ≤ endpoint P * x^4 := by
  have h (a t : ℝ) (ht : 0 ≤ t) : |a * (profile t x - slow 1)| ≤ |a| * (t*x^4) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (profile_delta ht _) (abs_nonneg _)
  have he : profileAt P x = (profile 1 x - slow 1) +
      (P.c₁ * (profile (P.M₁^2/P.m^2) x - slow 1) +
       P.c₂ * (profile (P.M₂^2/P.m^2) x - slow 1)) := by
    unfold profileAt
    linear_combination slow 1 * hp.ha
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (profile_delta zero_le_one _)
    ((abs_add_le _ _).trans (add_le_add (h _ _ (by positivity)) (h _ _ (by positivity))))).trans_eq ?_)
  unfold endpoint; ring

theorem frac_cancel (hq : q ∈ region) (hx : x ∈ J) : x^4 * ‖frac q x‖ ≤ 5 := by
  have hv := safe hq hx
  have hh := gap hq hx
  have hg : ‖q * (x:ℂ)^4‖ ≤ ‖q * (x:ℂ)^4 + 4‖ + 4 := by
    have h := norm_sub_le (q * (x:ℂ)^4+(4:ℂ)) (4:ℂ)
    rw [add_sub_cancel_right] at h
    simpa only [Complex.norm_ofNat] using h
  rw [norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos hx.1] at hg
  rw [frac,norm_div,← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr hv)]
  linarith
end
end QED.ChainPilot.Marked.Coil.Panel.Photon
end
