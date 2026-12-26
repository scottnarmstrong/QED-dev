/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicInterpolate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removal of the two exceptional spectral masses under the integral
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
namespace Sample

private theorem right_of (c x : ℝ) :
    ∀ᶠ y in 𝓝[>] c, x ≠ y := by
  by_cases h : c = x
  · subst x
    exact eventually_mem_nhdsWithin.mono fun _ hy => (show c < _ from hy).ne
  exact (eventually_ne_nhdsWithin h).mono fun _ h => h.symm

/-- Values at both exceptional masses are fixed by continuity. The
two poles of the integrand may vary with the integration point. -/
theorem extend {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℝ → X → ℝ} {g : ℝ → ℝ} {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : 0 < c) (hg : ContinuousAt g c)
    (hs : ∀ᵐ x ∂μ, Shape (fun t => f t x))
    (h : ∀ t, 0 < t → a ≠ t → b ≠ t → Integrable (f t) μ ∧ g t = ∫ x, f t x ∂μ) :
    Integrable (f c) μ ∧ g c = ∫ x, f c x ∂μ := by
  let n := b + 1
  have hn : b < n := lt_add_one _
  have hi {t : ℝ} (ht : n ≤ t) := (h t ((ha.trans hab).trans_lt (hn.trans_le ht))
    (hab.trans_lt (hn.trans_le ht)).ne (hn.trans_le ht).ne).1
  obtain ⟨A,B,C,D,hK⟩ := majorant (r := c+1) hc ((ha.trans hab).trans_lt hn)
  let K := fun x => A*‖f n x‖ + B*‖f (n+1) x‖ + C*‖f (n+2) x‖ + D*‖f (n+3) x‖
  have hI : Integrable K μ :=
    ((((hi le_rfl).norm.const_mul A).add
      ((hi (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))).norm.const_mul B)).add
      ((hi (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))).norm.const_mul C)).add
      ((hi (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3))).norm.const_mul D)
  have hbnd (t : ℝ) (ht : t ∈ Icc c (c+1)) : ∀ᵐ x ∂μ, ‖f t x‖ ≤ K x :=
    hs.mono fun x hx => hK _ hx t ht
  have he : ∀ᶠ t in 𝓝[>] c, 0 < t ∧ a ≠ t ∧ b ≠ t := by
    filter_upwards [eventually_mem_nhdsWithin, right_of c a, right_of c b] with t ht h₁ h₂
    exact ⟨hc.trans ht,h₁,h₂⟩
  have hp : ∀ᵐ x ∂μ, Tendsto (fun t => f t x) (𝓝[>] c) (𝓝 (f c x)) :=
    hs.mono fun _ hx => (hx.continuousAt hc).tendsto.mono_left nhdsWithin_le_nhds
  have hm : AEStronglyMeasurable (f c) μ := by
    let F := fun t => if 0 < t ∧ a ≠ t ∧ b ≠ t then f t else 0
    have hmF (t : ℝ) : AEStronglyMeasurable (F t) μ := by
      dsimp only [F]
      split
      · rename_i ht
        exact (h t ht.1 ht.2.1 ht.2.2).1.aestronglyMeasurable
      exact aestronglyMeasurable_zero
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] c) hmF ?_
    filter_upwards [hp] with x hx
    exact hx.congr' (he.mono fun t ht => by simp [F,ht])
  refine ⟨hI.mono' hm (hbnd c ⟨le_rfl,(lt_add_one c).le⟩), ?_⟩
  have hi' := tendsto_integral_filter_of_dominated_convergence K
    (he.mono fun t ht => (h t ht.1 ht.2.1 ht.2.2).1.aestronglyMeasurable)
    ((show ∀ᶠ t in 𝓝[>] c, t ∈ Icc c (c+1) from Icc_mem_nhdsGT (lt_add_one c)).mono hbnd)
    hI hp
  exact tendsto_nhds_unique_of_eventuallyEq (hg.tendsto.mono_left nhdsWithin_le_nhds)
    hi' (he.mono fun t ht => (h t ht.1 ht.2.1 ht.2.2).2)

end Sample

end
end QED.ChainPilot.Cubic
end
