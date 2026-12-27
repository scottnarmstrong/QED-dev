/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSecantTerms
public import QED.FourLoop.SetTwoB.TwinSecantSlopes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Limits of the two mixed terms and of the separated repeated pole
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

theorem first (hx : Smooth H x) (hu : Smooth H U) (hp : 0 < x) (ht : 0 < U) (B : ℝ) :
    Tendsto (fun h => Probe.slope H (left x h) (center B U h))
      (𝓝[>] 0) (𝓝 (Probe.slope H x U)) := by
  have he (h : ℝ) : left x h = shift x 1 h := by rw [left,shift,one_mul]
  simp_rw [he]
  exact fifth hx hu hp ht ⟨by norm_num,by norm_num⟩

theorem second (hx : Smooth H x) (hu : Smooth H U) (hp : 0 < x) (ht : 0 < U) (B : ℝ) :
    Tendsto (fun h => Probe.slope H (right x h) (center B U h))
      (𝓝[>] 0) (𝓝 (Probe.slope H x U)) :=
  fifth hx hu hp ht ⟨by norm_num,le_rfl⟩

theorem mixed (hx : Smooth H x) (hy : Smooth H y) (hu : Smooth H U)
    (hp : 0 < x) (hq : 0 < y) (ht : 0 < U) (he : x ≠ y) (B : ℝ) :
    Tendsto (fun h => exposure H (left x h) (right y h) (center B U h)) (𝓝[>] 0)
      (𝓝 (exposure H x y U)) := by
  have hl : Tendsto (left x) (𝓝[>] 0) (𝓝 x) := by
    rw [show left x = shift x 1 by funext h; rw [left,shift,one_mul]]
    exact shift_lim _ _
  exact ((first hx hu hp ht B).sub (second hy hu hq ht B)).div
    ((shift_lim y 2).sub hl) (sub_ne_zero.mpr he.symm)

theorem doubled (r : Range A B) (ht : 4 ≤ U) (e : End A B x)
    (hx : Smooth H x) (hu : Smooth H U) (he : U ≠ x) :
    Tendsto (fun h => exposure H (left x h) (right x h) (center B U h))
      (𝓝[>] 0) (𝓝 (Probe.bend H x U)) := by
  have hp := e.pos r
  have hl : left x = shift x 1 := by funext h;rw [left,shift,one_mul]
  have h1 := collinear hx hp zero_lt_one (by norm_num : (1:ℝ)<2)
  rw [← hl] at h1
  have h2 := second hx hu hp (by linarith) B
  have h3 := (shift_lim U (rate B U)).sub (show Tendsto (left x) (𝓝[>] 0) (𝓝 x)
    by rw [hl];exact shift_lim _ _)
  have hv := (h1.sub h2).div h3 (sub_ne_zero.mpr he)
  rw [show (Probe.right H x - Probe.slope H x U)/(U-x) = Probe.bend H x U by
    rw [← recover_bend,mul_div_cancel_left₀ _ (sub_ne_zero.mpr he)]] at hv
  refine hv.congr' ?_
  filter_upwards [approach] with h hh
  have g : Gaps A B U h x x := ⟨r,hh,ht,e,e⟩
  exact (transfer H g.distinct.1 g.distinct.2.1).symm
end
end QED.ChainPilot.Twin.Line.Contacts
end
