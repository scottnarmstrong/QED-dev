/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong

The theorems of this file were proved in an audit of the group theorem for I(c).
-/
module

public import QED.FourLoop.SetOneC.Assembly
public import QED.FourLoop.SetOneC.Decouple
public import QED.FourLoop.SetOneC.UnitBound

/-!
# Group I(c): the integrals in the coefficient converge absolutely

The coefficient `coefficientIc` is an iterated integral. This file shows that each of its integrals
converges absolutely, so that none of them takes the value `0` of an integral that does not exist.
From the outside to the inside:

* `integrableOn_coefficientIc`: the integral over `y`;
* `integrable_dressedPol_integrand`: the integral over `v` in `dressedPol`;
* `integrableOn_unitDensity`: the integral over the squared photon mass, from every positive lower
  limit;
* `integrableOn_unitNestA`, `integrableOn_unitNestA_inner`: the self-energy class;
* `integrableOn_unitNestB`, `integrableOn_unitNestB_inner`: the vertex class;
* `intervalIntegrable_massShare`, `intervalIntegrable_ksDm`: the mass counterterm.

The proofs of the first two use the estimates `unitBound` for the density.
-/

@[expose] public section

open Filter Topology MeasureTheory Set QED.ChainProof.SetAKS
open QED.ChainPilot.Same.Folded (profile mass mass_pos)
open QED.Integration.Feynman (simplexSet simplexPoint measurableSet_simplexSet isCompact_simplexSet)
open QED.TwoLoop.UnitVPLink (photonVar)
open QED.Chain.ChainB (photonVar_pos)
open QED.FourLoop.DressedLoop.UnitBound

namespace QED.FourLoop.DressedLoop

/-! ### The integrals over the photon masses -/

/-- The density in the squared photon mass is integrable over `(T, ∞)` for every `T > 0`. In
`dressedPol` the lower limit is `T = mass v`. -/
theorem integrableOn_unitDensity {s : ℝ} (hs : 0 ≤ s) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (unitDensity s) (Ioi T) := by
  obtain ⟨C, β, h⟩ := exists_tameDensity unitBound
  exact tail_integrable h.pos ((h.continuousOn hs).aestronglyMeasurable measurableSet_Ioi)
    (fun u hu => h.le hs hu) hT

/-- The integrand of the `v`-integral in `dressedPol` is integrable. -/
theorem integrable_dressedPol_integrand {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun v => 4 / v * profile 1 v * ∫ u in Ioi (mass v), unitDensity s u)
      QFT.Corner.μ := by
  obtain ⟨C, β, h⟩ := exists_tameDensity unitBound
  exact plain_integrable h.pos (integrableOn_unitDensity hs four_pos)
    (fun T hT => abs_tail_le h.pos (fun u hu => h.le hs hu) hT)

/-- `dressedPol` is Lipschitz continuous on `[0, ∞)`. -/
theorem exists_abs_dressedPol_sub_le :
    ∃ K, 0 ≤ K ∧ ∀ s t, 0 ≤ s → s ≤ t → |dressedPol t - dressedPol s| ≤ K * (t - s) := by
  obtain ⟨C, β, h⟩ := exists_tameDensity unitBound
  have hB : 0 ≤ bubbleSize β := integral_nonneg_of_ae (by
    filter_upwards [QFT.Corner.inside] with v hv
    exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (mass_pos hv).le _))
  refine ⟨C / β * bubbleSize β, mul_nonneg (div_nonneg h.nonneg h.pos.le) hB, fun s t hs hst => ?_⟩
  have ht := hs.trans hst
  rw [dressedPol, dressedPol,
    ← integral_sub (integrable_dressedPol_integrand ht) (integrable_dressedPol_integrand hs),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((plainWeight_integrable h.pos).mul_const (C * (t - s) / β)) ?_).trans_eq ?_
  · filter_upwards [QFT.Corner.inside] with v hv
    rw [← mul_sub, ← integral_sub (integrableOn_unitDensity ht (mass_pos hv))
      (integrableOn_unitDensity hs (mass_pos hv)), norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (abs_tail_le h.pos
      (fun u hu => h.momentum s t u hs hst hu) (mass_pos hv)) (abs_nonneg _)).trans_eq ?_
    rw [plainWeight]
    ring
  · rw [integral_mul_const, bubbleSize]
    ring

/-- The dressed polarization vanishes at zero momentum. -/
theorem dressedPol_zero : dressedPol 0 = 0 := by simp [dressedPol, unitDensity_at_zero]

/-- The dressed polarization without regulators is continuous on `[0, ∞)`. -/
theorem continuousOn_dressedPol : ContinuousOn dressedPol (Ici 0) := by
  obtain ⟨K, hK, hl⟩ := exists_abs_dressedPol_sub_le
  have : LipschitzOnWith (Real.toNNReal K) dressedPol (Ici 0) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    rw [Real.coe_toNNReal _ hK, Real.dist_eq, Real.dist_eq]
    rcases le_total a b with hab | hab
    · rw [abs_sub_comm, abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact hl a b ha hab
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      exact hl b a hb hab
  exact this.continuousOn

/-- **The integral over `y` in `coefficientIc` converges absolutely.** -/
theorem integrableOn_coefficientIc :
    IntegrableOn (fun y => (1 - y) * dressedPol (photonVar y)) (Ioo 0 1) := by
  obtain ⟨K, hK, hl⟩ := exists_abs_dressedPol_sub_le
  have hm : ContinuousOn (fun y => (1 - y) * dressedPol (photonVar y)) (Ioo 0 1) :=
    (continuousOn_const.sub continuousOn_id).mul
      (continuousOn_dressedPol.comp continuousOn_photonVar fun y hy => (photonVar_pos hy).le)
  refine (integrableOn_const (C := K) (by simp)).mono'
    (hm.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have h1 : 0 < 1 - y := sub_pos.mpr hy.2
  have h := hl 0 (photonVar y) le_rfl (photonVar_pos hy).le
  rw [dressedPol_zero, sub_zero, sub_zero] at h
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos h1]
  calc (1 - y) * |dressedPol (photonVar y)| ≤ (1 - y) * (K * photonVar y) := by gcongr
    _ = K * y ^ 2 := by
      unfold photonVar
      field_simp
    _ ≤ K := mul_le_of_le_one_right hK (pow_le_one₀ hy.1.le hy.2.le)

/-! ### The self-energy class -/

/-- The integral over the triangle in `unitNestA` converges absolutely. -/
theorem integrableOn_unitNestA_inner {s u x : ℝ} (hs : 0 ≤ s) (hu : 0 < u)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun y => ksDGA 1 u x s (simplexPoint y) - ksDGA 1 u x 0 (simplexPoint y))
      (simplexSet 2) :=
  (ksD_integrableOn_ksDGA one_pos (by linarith) hx hu).sub
    (ksD_integrableOn_ksDGA one_pos (by norm_num) hx hu)

/-- The integral over `x` in `unitNestA` converges absolutely. -/
theorem integrableOn_unitNestA {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u) :
    IntegrableOn (fun x => x⁻¹ * ∫ y in simplexSet 2,
      (ksDGA 1 u x s (simplexPoint y) - ksDGA 1 u x 0 (simplexPoint y))) (Ioo 0 1) := by
  have hI := (slope_nestA hs hu).1
  rw [square_eq] at hI
  refine hI.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h1 : -(4 * (1 : ℝ) ^ 2) < s := by linarith
  have h0 : -(4 * (1 : ℝ) ^ 2) < 0 := by norm_num
  have c1 := (ksD_continuousOn_ksDYA one_pos h1 hx hu).intervalIntegrable_of_Icc zero_le_one
    (μ := volume)
  have c0 := (ksD_continuousOn_ksDYA one_pos h0 hx hu).intervalIntegrable_of_Icc zero_le_one
    (μ := volume)
  simp only [← mul_sub, integral_const_mul]
  congr 1
  rw [integral_sub (ksD_integrableOn_ksDGA one_pos h1 hx hu)
    (ksD_integrableOn_ksDGA one_pos h0 hx hu), ksD_integral_ksDGA one_pos h1 hx hu,
    ksD_integral_ksDGA one_pos h0 hx hu, ← intervalIntegral.integral_sub c1 c0,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-! ### The vertex class -/

/-- The inner integral over the triangle in `unitNestB` converges absolutely at every point of the
open triangle of the outer integral. -/
theorem integrableOn_unitNestB_inner {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u) {q : Fin 2 → ℝ}
    (hq : q ∈ QED.Integration.ChengWu.openSimplex 2) :
    IntegrableOn (fun y => ksDGB 1 u (simplexPoint q) s (simplexPoint y) -
      ksDGB 1 u (simplexPoint q) 0 (simplexPoint y)) (simplexSet 2) :=
  ((ksD_ksDGB_aux one_pos (by linarith) hq hu).1.integrableOn_compact (isCompact_simplexSet 2)).sub
    ((ksD_ksDGB_aux one_pos (by norm_num) hq hu).1.integrableOn_compact (isCompact_simplexSet 2))

/-- The outer integral over the triangle in `unitNestB` converges absolutely. -/
theorem integrableOn_unitNestB {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u) :
    IntegrableOn (fun q => (1 - simplexPoint q 2)⁻¹ * ∫ y in simplexSet 2,
      (ksDGB 1 u (simplexPoint q) s (simplexPoint y) -
        ksDGB 1 u (simplexPoint q) 0 (simplexPoint y))) (simplexSet 2) := by
  have hI := (slope_nestB hs hu).1
  have h1 : -(4 * (1 : ℝ) ^ 2) < s := by linarith
  have h0 : -(4 * (1 : ℝ) ^ 2) < 0 := by norm_num
  let g : (Fin 3 → ℝ) → ℝ := fun x => (1 - x 2)⁻¹ *
    ((∫ w in (0 : ℝ)..1, ksDYB 1 u x s w) - ∫ w in (0 : ℝ)..1, ksDYB 1 u x 0 w)
  have hg : IntegrableOn (fun q => g (simplexPoint q)) (simplexSet 2) := by
    rw [ksU_integrableOn_simplex_iff]
    unfold cube at hI
    refine hI.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurable_square] with p hp
    have c1 := (continuousOn_ksDYB hu hp.1 hp.2 hs).intervalIntegrable_of_Icc zero_le_one
      (μ := volume)
    have c0 := (continuousOn_ksDYB hu hp.1 hp.2 le_rfl).intervalIntegrable_of_Icc zero_le_one
      (μ := volume)
    simp only [g]
    rw [ksU_ksUPtB_two, ← mul_assoc, mul_inv_cancel₀ hp.1.1.ne', one_mul,
      ← intervalIntegral.integral_sub c1 c0, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
  refine Integrable.congr hg ?_
  have h := QED.Integration.ChengWu.simplexSet_ae_eq_openSimplex (⟨0, two_pos⟩ : Fin 2)
  filter_upwards [ae_restrict_of_ae h.mem_iff, ae_restrict_mem (measurableSet_simplexSet 2)]
    with q hq hqs
  have hq' := hq.mp hqs
  have a1 := ksD_ksDGB_aux one_pos h1 hq' hu
  have a0 := ksD_ksDGB_aux one_pos h0 hq' hu
  rw [integral_sub (a1.1.integrableOn_compact (isCompact_simplexSet 2))
    (a0.1.integrableOn_compact (isCompact_simplexSet 2)), a1.2, a0.2]

/-! ### The mass counterterm -/

/-- The integral in `massShare` converges absolutely. -/
theorem intervalIntegrable_massShare {u : ℝ} (hu : 0 < u) :
    IntervalIntegrable (fun x : ℝ => (1 - x ^ 2) / (x ^ 2 + (1 - x) * u)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_)
  rw [uIcc_of_le zero_le_one] at hx
  rcases hx.1.eq_or_lt with rfl | h
  · simpa using hu.ne'
  · have := mul_nonneg (sub_nonneg.2 hx.2) hu.le
    positivity

/-- The integral in the mass derivative `ksDm` of the bubble converges absolutely. -/
theorem intervalIntegrable_ksDm {s : ℝ} (hs : 0 ≤ s) :
    IntervalIntegrable (ksDmKer s) volume 0 1 := by
  unfold ksDmKer
  refine ContinuousOn.intervalIntegrable (ContinuousOn.mul (by fun_prop)
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_))
  rw [uIcc_of_le zero_le_one] at ht
  have := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) hs
  positivity

end QED.FourLoop.DressedLoop

end
