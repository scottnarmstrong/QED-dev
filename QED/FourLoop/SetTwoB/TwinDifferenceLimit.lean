/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinDifferenceBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Taking both photon limits with a moving spectator function
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Difference
noncomputable section
open Ward.Host
open Probe (right bend contract)
variable {a b x y A B U M T K : ℝ} {H : ℝ → ℝ} {P : Params}

def scale (B U : ℝ) := (1-U/B)⁻¹

theorem expansion (H : ℝ → ℝ) (A : ℝ) (hb : 0 < B) (hu : U < B) :
    contract A B U H = residue A B U H +
      (scale B U ^ 2 * (H B - H U) - scale B U * (B * right H B)) := by
  have hs : scale B U = B/(B-U) := by
    rw [scale,← div_self hb.ne',← sub_div,inv_div]
  have hv : B^2 * bend H B U =
      scale B U ^ 2 * (H B - H U) - scale B U * (B * right H B) := by
    have h₀ := sub_pos.mpr hu
    have h₁ := sub_ne_zero.mpr hu.ne
    rw [bend,Probe.slope,ite_eq_right hu.ne,Probe.slope,Probe.slope,
      ite_eq_right hu.ne,ite_eq_left rfl,hs]
    field_simp
    ring
  rw [Probe.contract,hv,residue,mixed]
  ring

variable {ι : Type*} {l : Filter ι} {α β : ι → ℝ} {F : ι → ℝ → ℝ}

theorem scale_one (hb : Tendsto β l atTop) (U : ℝ) :
    Tendsto (fun i => scale (β i) U) l (𝓝 1) := by
  simpa only [scale,sub_zero,inv_one] using
    ((hb.const_div_atTop U).const_sub (1:ℝ)).inv₀ (by norm_num)

theorem limit (hu : 4 ≤ U) (ha : Tendsto α l (𝓝 0)) (hb : Tendsto β l atTop)
    (h : ∀ᶠ i in l, Range (α i) (β i) ∧ Control (α i) (β i) M (F i))
    (hv : Tendsto (fun i => F i (β i) - F i U) l (𝓝 K))
    (hd : Tendsto (fun i => β i * right (F i) (β i)) l (𝓝 0)) :
    Tendsto (fun i => contract (α i) (β i) U (F i)) l (𝓝 K) := by
  have hz : Tendsto (fun i => residue (α i) (β i) U (F i)) l (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_
      (show Tendsto (fun i => 10*M*α i) l (𝓝 0) by simpa using ha.const_mul (10*M))
    exact h.mono fun _ hi => residue_bound hi.1 hi.2 hu
  have hs := scale_one hb U
  have he := hz.add (((hs.pow 2).mul hv).sub (hs.mul hd))
  rw [one_pow,one_mul,one_mul,sub_zero,zero_add] at he
  refine he.congr' ?_
  filter_upwards [h,hb.eventually (eventually_gt_atTop U)] with i hi hi'
  exact (expansion _ _ hi.1.upper hi').symm
end
end QED.ChainPilot.Twin.Difference
end
