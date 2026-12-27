/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSecantBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Divided differences between two shifted copies and a moving fifth pole
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line.Contacts
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

open Ward.Host
open Nodes (Step Panel Gaps End triple left right center rate approx)
open Difference (Range recover recover_bend)
variable {h k l u v : ℝ}

theorem difference (H : ℝ → ℝ) (hx : 0 < x) (hk : k < l) (hh : 0 < h) :
    Probe.slope H (shift x k h) (shift x l h) =
    (l*Probe.slope H x (shift x l h) - k*Probe.slope H x (shift x k h))/(l-k) := by
  have hp := sub_pos.mpr hk
  have ha := recover H x (shift x k h)
  have hb := recover H x (shift x l h)
  have hc := recover H (shift x k h) (shift x l h)
  rw [shift_eq] at ha hb
  rw [shift_diff] at hc
  apply (eq_div_iff hp.ne').mpr
  apply mul_right_cancel₀ (show h*x ≠ 0 by positivity)
  linarith

theorem collinear (hd : Smooth H x) (hx : 0 < x) (hk : 0 < k) (hl : k < l) :
    Tendsto (fun h => Probe.slope H (shift x k h) (shift x l h))
      (𝓝[>] 0) (𝓝 (Probe.right H x)) := by
  have ha := hd.slope.comp (shift_right hx hk)
  have hb := hd.slope.comp (shift_right hx (hk.trans hl))
  have ht := ((hb.const_mul l).sub (ha.const_mul k)).div_const (l-k)
  rw [← sub_mul,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hl.ne')] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact (difference _ hx hl hh).symm

theorem fifth (h₁ : Smooth H x) (h₂ : Smooth H U) (hx : 0 < x) (hu : 0 < U)
    (hk : k ∈ Ioc (0:ℝ) 2) :
    Tendsto (fun h => Probe.slope H (shift x k h) (center B U h))
      (𝓝[>] 0) (𝓝 (Probe.slope H x U)) := by
  by_cases he : U = x
  · subst U
    by_cases hm : x < B
    · have ht := h₁.slope.comp (shift_right hx hk.1)
      rw [show Probe.slope H x x = Probe.right H x from ite_eq_left rfl]
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have hn : x < shift x k h := by
        rw [← sub_pos,shift_eq]
        exact mul_pos hk.1 (mul_pos hh hx)
      simp only [Function.comp_apply,Nodes.center,rate,ite_eq_left hm,zero_mul,add_zero,one_mul,
        Probe.slope,ite_eq_right hn.ne,ite_eq_right hn.ne']
      rw [← neg_div_neg_eq,neg_sub,neg_sub]
    rw [show Probe.slope H x x = Probe.right H x from ite_eq_left rfl]
    simp only [Nodes.center,rate,ite_eq_right hm]
    exact collinear h₁ hx hk.1 (show k < 3 by linarith [hk.2])
  have hs := shift_lim U (rate B U)
  have hv := (h₂.value hu (Nodes.rate_range B U).1).sub (h₁.value hx hk.1.le)
  have hw := hs.sub (shift_lim x k)
  rw [show Probe.slope H x U = (H U-H x)/(U-x) from ite_eq_right he]
  refine (hv.div hw (sub_ne_zero.mpr he)).congr' ?_
  filter_upwards [hw.eventually (eventually_ne_nhds (sub_ne_zero.mpr he))] with h hh
  exact (ite_eq_right (sub_ne_zero.mp hh)).symm
end
end QED.ChainPilot.Twin.Line.Contacts
end
