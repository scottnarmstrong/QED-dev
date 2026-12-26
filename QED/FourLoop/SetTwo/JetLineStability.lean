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
# Pointwise convergence with one common curvature bound controls slopes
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

theorem Curve.quotient (h : Curve C R) (hs : 0 < s) (hr : 0 < r) :
    dist ((R (s+r)-R s)/r) (deriv R s) ≤ C * r := by
  have hs' : s < s+r := by linarith
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope R hs'
    (fun _ hu => (h.smooth _ (hs.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun _ hu => (h.smooth _ (hs.trans hu.1)).differentiableWithinAt)
  rw [add_sub_cancel_left] at he
  rw [← he,dist_comm,Real.dist_eq]
  refine (h.slope_diff hs hx.1.le).trans (mul_le_mul ?_ (by linarith [hx.2])
    (by linarith [hx.1]) h.nonneg)
  exact div_le_self h.nonneg (one_le_pow₀ (by linarith))

theorem Curve.stable (h : Curve C R) {U : ι → ℝ → ℝ}
    (hc : ∀ᶠ i in l, Curve C (U i))
    (ht : ∀ x, 0 < x → Tendsto (fun i => U i x) l (𝓝 (R x))) (hs : 0 < s) :
    Tendsto (fun i => deriv (U i) s) l (𝓝 (deriv R s)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h3 : 0 < ε/3 := by positivity
  have hr' : Tendsto (fun x : ℝ => C*x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
      (continuous_id.tendsto (0:ℝ))).const_mul C
  have hh : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨r,hr,hk⟩ := (hh.and (hr'.eventually (gt_mem_nhds h3))).exists
  have hh := ((ht (s+r) (by positivity)).sub (ht s hs)).div_const r
  filter_upwards [hc,Metric.tendsto_nhds.mp hh _ h3] with i hi hv
  have h₁ := (hi.quotient hs hr).trans_lt hk
  have h₂ := (h.quotient hs hr).trans_lt hk
  rw [dist_comm] at h₁
  exact (dist_triangle4 _ _ _ _).trans_lt ((add_lt_add (add_lt_add h₁ hv) h₂).trans_eq (by ring))
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end
