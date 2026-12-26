/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.KsFubini
public import QED.Polylog.ConstBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A second fourth-loop scalar enclosure

This starts at the product of the given one- and two-loop polarizations.
MixResult.lean links this number to a selector in the order-nine vertex.
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QED.Polylog QED.Chain
namespace QED.ChainPilot.KS
noncomputable section

theorem exact_value : mixed =
     -36653/3600 + 470/243*π^2 - 1561/1350*zeta3 - 175/18*zeta5 - 7/6075*π^4 -
      1664/135*Li 4 (1/2) + 208/405*π^2 * log 2 ^ 2 - 70/27*π^2*zeta3 -
      208/405*log 2 ^ 4 + 5/9*π^4*log 2 := mixed_eq.trans mixed_closed

theorem enclosure :
    0.01532528290201293 < mixed ∧ mixed < 0.01532528290201343 := by
  have h2 := pi_sq_bounds
  have h4 := mul_bounds (by positivity) (by positivity) h2 h2
  have hl := log_two_bounds
  have hl2 := mul_bounds (by positivity) (by positivity) hl hl
  have hl4 := mul_bounds (by positivity) (by positivity) hl2 hl2
  have hpl := mul_bounds (by positivity) (by positivity) h2 hl2
  have hpz := mul_bounds (by positivity) (by positivity) h2
    (And.intro zeta3_gt_d18.le zeta3_lt_d18.le)
  have hp4 := mul_bounds (by positivity) (by positivity) h4 hl
  rw [exact_value]
  constructor <;> linarith only [h2.1,h2.2,h4.1,h4.2,hl4.1,hl4.2,hpl.1,hpl.2,hpz.1,hpz.2,
    hp4.1,hp4.2,zeta3_gt_d18,zeta3_lt_d18,zeta5_gt_d17,zeta5_lt_d17,
    Li_four_one_half_gt,Li_four_one_half_lt]

theorem mixed_integral_enclosure :
    let f := fun x : ℝ => 2 * (1-x) * piHat (x^2/(1-x)) * piHat4 (x^2/(1-x))
    IntervalIntegrable f volume 0 1 ∧
    0.01532528290201293 < (∫ x in (0:ℝ)..1, f x) ∧
    (∫ x in (0:ℝ)..1, f x) < 0.01532528290201343 :=
  ⟨mixed_integrable,enclosure⟩

end
end QED.ChainPilot.KS
end
