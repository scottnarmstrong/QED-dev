/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelPositiveLaplace
public import QED.DimReg.TwoLoopBridgeLPChange

/-!
# Orthant form of the normalized Schwinger exchange

The cone change of variables uses the radial Jacobian and the open simplex.
The boundary of the closed simplex has volume zero. Joint absolute convergence
of the rational kernel yields integrability of the orthant Gaussian moment.
-/

public section

open MeasureTheory Set Complex Filter
open QED.DimReg (posOrthant)
open QED.DimReg.LPChange
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.ChengWu (openSimplex simplexSet_ae_eq_openSimplex)

namespace QED.ChainProof.SetDModel

private theorem integrable_rayMoment {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (L n : ℕ) (D : X → Y → ℝ) (P : X → Y → ℂ) (w : X → ℂ)
    (hD : ∀ᵐ q ∂μ.prod ν, 0 < D q.1 q.2)
    (hd : Measurable (fun q : X × Y => D q.1 q.2))
    (hp : Measurable (fun q : X × Y => P q.1 q.2)) (hw : Measurable w)
    (hI : Integrable (fun q : X × Y => w q.1 * (P q.1 q.2 *
      ((D q.1 q.2 : ℂ) ^ (n + 1))⁻¹)) (μ.prod ν)) :
    Integrable (fun q : ℝ × X => (q.1 : ℂ) ^ n *
      (w q.2 * sdModelNormalizedRayMoment L ν D P q.2 q.1))
      ((volume.restrict (Ioi 0)).prod μ) := by
  let τ : Measure ℝ := volume.restrict (Ioi 0)
  let d : X × Y → ℝ := fun q => D q.1 q.2
  let p : X × Y → ℂ := fun q => w q.1 * P q.1 q.2
  have hQ : Integrable (fun q => p q * ((d q : ℂ) ^ (n + 1))⁻¹) (μ.prod ν) := by
    simpa only [d, p, mul_assoc] using hI
  have hk :=
    (sdModel_integral_laplace_moment n d p hD hd ((hw.comp measurable_fst).mul hp) hQ).1
  let f (q : (ℝ × X) × Y) : ℂ := p (q.1.2, q.2) *
    ((q.1.1 ^ n * Real.exp (-(d (q.1.2, q.2) * q.1.1)) : ℝ) : ℂ)
  have hρθ : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × X) × Y ≃ᵐ ℝ × X × Y)
      ((τ.prod μ).prod ν)
      (τ.prod (μ.prod ν)) := measurePreserving_prodAssoc τ μ ν
  have hf : Integrable f ((τ.prod μ).prod ν) :=
    (hρθ.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr
      (integrable_swap_iff.mpr hk)
  refine (hf.integral_prod_left.const_mul (((Real.pi : ℂ) ^ (2 * L))⁻¹)).congr
    (Eventually.of_forall fun q => ?_)
  simp only [f, sdModelNormalizedRayMoment, p, d, ofReal_mul, ofReal_pow, ofReal_exp, ofReal_neg,
    mul_assoc, ← integral_const_mul]
  congr 1 with y
  ring

/-- Orthant Schwinger exchange for a moment whose cone restriction is the normalized ray
moment times the angular weight. The ray identity uses all positive radial parameters and
all open-simplex angles. -/
theorem sdModel_integral_orthantMoment_of_pos {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [SFinite ν] {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) (L : ℕ)
    (D : (Fin m → ℝ) → Y → ℝ) (P : (Fin m → ℝ) → Y → ℂ) (w : (Fin m → ℝ) → ℂ)
    (H : (Fin (m + 1) → ℝ) → ℂ)
    (hD : ∀ᵐ q ∂(volume.restrict (simplexSet m)).prod ν, 0 < D q.1 q.2)
    (hd : Measurable (fun q : (Fin m → ℝ) × Y => D q.1 q.2))
    (hp : Measurable (fun q : (Fin m → ℝ) × Y => P q.1 q.2)) (hw : Measurable w)
    (hI : Integrable (fun q : (Fin m → ℝ) × Y => w q.1 *
      (P q.1 q.2 * ((D q.1 q.2 : ℂ) ^ (n + 1))⁻¹)) ((volume.restrict (simplexSet m)).prod ν))
    (hH : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ openSimplex m,
      H (t • simplexPoint x) =
        (t : ℂ) ^ (n - m) * (w x * sdModelNormalizedRayMoment L ν D P x t)) :
    IntegrableOn H (posOrthant (m + 1)) ∧
      ((n.factorial : ℂ) * I ^ L) *
        (∫ x in simplexSet m, w x * ∫ y, P x y * ((D x y : ℂ) ^ (n + 1))⁻¹ ∂ν) =
      (I ^ L * (Real.pi : ℂ) ^ (2 * L)) * ∫ z in posOrthant (m + 1), H z := by
  let r (q : ℝ × (Fin m → ℝ)) := (q.1 : ℂ) ^ n *
    (w q.2 * sdModelNormalizedRayMoment L ν D P q.2 q.1)
  have hre : volume.restrict (simplexSet m) = volume.restrict (openSimplex m) :=
    Measure.restrict_congr_set (simplexSet_ae_eq_openSimplex ⟨0, hm⟩)
  have hr : Integrable r ((volume.restrict (Ioi 0)).prod (volume.restrict (openSimplex m))) := by
    rw [← hre]
    exact integrable_rayMoment L n D P w hD hd hp hw hI
  have he (q : ℝ × (Fin m → ℝ)) (hq : q ∈ Ioi (0 : ℝ) ×ˢ openSimplex m) :
      r q = coneIntegrand H q := by
    rw [coneIntegrand, hH _ hq.1 _ hq.2, Complex.real_smul, ofReal_pow, ← mul_assoc, ← pow_add,
      Nat.add_sub_of_le hmn]
  have hr' : IntegrableOn r (Ioi 0 ×ˢ openSimplex m) ((volume : Measure ℝ).prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact hr
  have hmeas : MeasurableSet (Ioi (0 : ℝ) ×ˢ openSimplex m) :=
    measurableSet_Ioi.prod measurableSet_openSimplex
  have hH' : IntegrableOn H (posOrthant (m + 1)) :=
    (integrableOn_posOrthant_iff H).mpr (hr'.congr_fun he hmeas)
  refine ⟨hH', (sdModel_integral_normalizedRayMoment_of_pos L n D P w hD hd hp hw hI).trans ?_⟩
  congr 1
  rw [integral_posOrthant_eq_prod, setIntegral_congr_fun hmeas (fun q hq => (he q hq).symm),
    ← Measure.prod_restrict, integral_prod _ hr]
  simp only [r, ← hre, integral_const_mul]

end QED.ChainProof.SetDModel
