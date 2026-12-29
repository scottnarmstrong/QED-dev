/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.ChangeOfVariables
public import QED.FourLoop.GroupV.HardLimit.PointwiseLimit
public import QED.FourLoop.GroupV.HardLimit.Majorant
public import QED.FourLoop.GroupV.HardLimit.WordIntegral

/-!
# The hard limit of a word

`tendsto_scaledWord`, `tendsto_scaledWord_charge`: if the photons of a set become hard at the same
rate, the integral of a word tends to the value that the rules for hard blocks give. The integrand
converges at each point (`tendsto_scaledIntegrand`) and has an integrable bound
(`exists_integrable_majorant_scaled`), and `integral_limitIntegrand` is the integral of the limit.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set Matrix
open QED.DimReg.DilVal QED.DimReg.FormalTrace
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- The integrand at a scale is measurable. -/
private theorem measurable_scaledIntegrand (S : Finset Photon) (v : PhotonWord) (d : ℝ) (t : Times)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) (τ : ℝ) :
    Measurable (scaledIntegrand S v d t F pr ki τ) := by
  have h : Continuous (scaledLengths S v τ) := by
    apply continuous_pi
    intro e
    have heval : Continuous (fun s : Fin (lineCount v) → ℝ => s e) := continuous_apply e
    by_cases he : IsHardLine S v e
    · simpa only [scaledLengths, ite_eq_left he] using heval.const_mul (τ ^ 2)
    · simpa only [scaledLengths, ite_eq_right he] using heval
  exact measurable_const.mul ((measurable_gaussianWeight_mul_traceMoment v d _ F pr ki).comp
      h.measurable)

/-- The integral of a word tends to the integral of the limit of the integrand. -/
private theorem tendsto_scaledWord_integral {S : Finset Photon} {v : PhotonWord}
    (hv : IsClosedCovered v) (hsmall : HasFewLines v) {d : ℝ} (hd : d ∈ dimBand) {t : Times}
    (ht : t ∈ orth Photon) {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (hF : HasClosedIndices F pr ki v) :
    Tendsto (scaledWord S v d t F pr ki) (𝓝[>] 0)
      (𝓝 (∫ s in orth (Fin (lineCount v)), limitIntegrand S v d t F pr ki s)) := by
  obtain ⟨G, hG, hBound⟩ := exists_integrable_majorant_scaled v hv hsmall S F pr ki hF d hd t ht
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (orth (Fin (lineCount v)))) (F := scaledIntegrand S v d t F pr ki)
    (f := limitIntegrand S v d t F pr ki) G
    (Filter.Eventually.of_forall fun τ => (measurable_scaledIntegrand S v d t F pr ki
        τ).aestronglyMeasurable)
    (hBound.mono fun τ hτ => (ae_restrict_mem measurableSet_orth).mono fun s hs =>
      (Real.norm_eq_abs _).symm ▸ hτ s hs)
    hG ((ae_restrict_mem measurableSet_orth).mono fun s hs => tendsto_scaledIntegrand S v hv d t ht
        F pr ki s hs)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (scaledWord_eq_integral S v d t F pr ki τ hτ).symm

/-- **The hard limit of a word** for the vertex projections and for the self-energy at rest. -/
theorem tendsto_scaledWord :
    ∀ N, WardIdentityUpTo N → ∀ d ∈ dimBand, ∀ t ∈ orth Photon, ∀ S : Finset Photon,
      ∀ v, IsClosedCovered v → HasFewLines v → HasShortCores N S v →
        (∀ F a, IsOuterFactor v F a →
          Tendsto (scaledWord S v d t F (.idx 0) a) (𝓝[>] 0)
            (𝓝 (hardLimitValue (hardNumbers d t) S (slowValue d t F (.idx 0) a) v))) ∧
        (v.count .external = 0 → v.count .transfer = 0 →
          Tendsto (fun τ => scaledWord S v d t [restFactor] (.idx 0) (.idx 1) τ / 4) (𝓝[>] 0)
            (𝓝 (hardLimitAtRest (hardNumbers d t) S
              (fun w => slowValue d t [restFactor] (.idx 0) (.idx 1) w / 4) v))) := by
  intro N hL d hd t ht S v hv hsmall hcores
  obtain ⟨hIn, hRest⟩ := integral_limitIntegrand N hL d hd t ht S v hv hcores
  constructor
  · intro F a hOuter
    rw [← hIn F a hOuter]
    exact tendsto_scaledWord_integral hv hsmall hd ht (IsOuterFactor.hasClosedIndices hv hOuter)
  · intro hp hk
    rw [← hRest hp hk]
    exact (tendsto_scaledWord_integral (S := S) hv hsmall hd ht (hasClosedIndices_rest hv hp
        hk)).div_const 4

/-- **The hard limit of a word** for the charge. -/
theorem tendsto_scaledWord_charge :
    ∀ N, WardIdentityUpTo N → ∀ d ∈ dimBand, ∀ t ∈ orth Photon, ∀ S : Finset Photon,
      ∀ v, IsClosedCovered v → HasFewLines v → HasShortCores N S v →
        v.count .external = 1 → v.count .transfer = 0 →
          Tendsto (scaledWord S v d t [restFactor] (.vec 1) (.idx 1)) (𝓝[>] 0)
            (𝓝 (hardLimitValue (hardNumbers d t) S
              (slowValue d t [restFactor] (.vec 1) (.idx 1)) v)) := by
  intro N hL d hd t ht S v hv hsmall hcores hp hk
  rw [← integral_limitIntegrand_charge N hL d hd t ht S v hv hcores hp hk]
  exact tendsto_scaledWord_integral hv hsmall hd ht (hasClosedIndices_charge hv hk)

end

end QED.FourLoop.GroupV.Word

end
