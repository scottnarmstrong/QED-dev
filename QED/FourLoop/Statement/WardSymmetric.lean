/-
Released under Apache 2.0.
-/
module


public import QED.FourLoop.Statement.WardCharge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A symmetric transfer test for the zero-momentum charge
-/

@[expose] public section

open Complex Filter Topology Matrix QED.Dirac
open QED.Graded QED.GradedProof.GEx2
open QED.WickModel (Params)
namespace QED.Numerical.Level.Ward
noncomputable section

/-- Uniformity for the even part of a sandwich. The ε threshold may depend on t. -/
def Nearby (V : ℝ → ℝ → ℂ) :=
  ∀ η : ℝ, 0 < η → ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    dist (V 0 ε) ((V t ε + V (-t) ε) / 2) < η

/-- Odd terms in t, including those with large ε-dependent coefficients,
are irrelevant to this estimate. -/
theorem Nearby.limit {V : ℝ → ℝ → ℂ} {g : ℝ → ℂ} {z : ℂ}
    (h : Nearby V)
    (hv : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      Tendsto (fun ε => (V t ε + V (-t) ε) / 2) (𝓝[>] 0) (𝓝 (g t)))
    (hg : Tendsto g (𝓝[≠] 0) (𝓝 z)) :
    Tendsto (V 0) (𝓝[>] 0) (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  have h3 : 0 < η/3 := by positivity
  obtain ⟨t,hv',ht,hg'⟩ :=
    (hv.and ((h (η/3) h3).and (Metric.tendsto_nhds.mp hg _ h3))).exists
  filter_upwards [ht, Metric.tendsto_nhds.mp hv' _ h3] with ε he hd
  have h₁ := dist_triangle (V 0 ε) ((V t ε + V (-t) ε)/2) z
  have h₂ := dist_triangle ((V t ε + V (-t) ε)/2) (g t) z
  linarith

def secant (S : ℝ → ℂ) (t : ℝ) := (t:ℂ)⁻¹ * (S t - S 0)

def average (S : ℝ → ℂ) (t : ℝ) := (secant S t + secant S (-t)) / 2

theorem flip : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)).neg
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact neg_ne_zero.mpr (show t ≠ (0:ℝ) from ht)

theorem average_deriv {S : ℝ → ℂ} {d : ℂ} (hd : HasDerivAt S d 0) :
    Tendsto (average S) (𝓝[≠] 0) (𝓝 d) := by
  have hs : Tendsto (secant S) (𝓝[≠] 0) (𝓝 d) := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at hd
    unfold secant
    simpa only [zero_add,Complex.real_smul,Complex.ofReal_inv] using hd
  have h := (hs.add (hs.comp flip)).div_const 2
  rwa [show (d+d)/2 = d by ring] at h

theorem average_even {S : ℝ → ℂ} (hh : ∀ t, S (-t) = S t) (t : ℝ) :
    average S t = 0 := by
  rw [average,secant,secant,hh,Complex.ofReal_neg,inv_neg]
  ring

end
end QED.Numerical.Level.Ward
end
