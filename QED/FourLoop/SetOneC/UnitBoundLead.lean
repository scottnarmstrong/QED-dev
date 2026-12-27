/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.UnitBoundNodeB

/-!
# The terms of order `1/u` of the two-loop density

* `integral_slope`: an integral of differences `f n s - f n 0` is the integral over `(0, s)` of the
  integral of the derivatives.
* `slopeD`: the derivative of the one-loop function `ksDm` that multiplies the mass counterterm.
* `lead_total`: the terms of order `1/u` of the two classes add up to `12 slopeD s / u`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set QED.ChainProof.SetAKS

namespace QED.FourLoop.DressedLoop.UnitBound

noncomputable section

/-! ### Integration of a derivative under an integral -/

theorem integral_slope {N : Type*} [MeasurableSpace N] {ν : Measure N} [SFinite ν]
    {f G : N → ℝ → ℝ} {B : N → ℝ} (hB : Integrable B ν)
    (hG : Measurable fun p : ℝ × N => G p.2 p.1)
    (h : ∀ᵐ n ∂ν, ContinuousOn (G n) (Ici 0) ∧
      ∀ t, 0 ≤ t → HasDerivAt (f n) (G n t) t ∧ |G n t| ≤ B n) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun n => f n s - f n 0) ν ∧
      ∫ n, (f n s - f n 0) ∂ν = ∫ t in (0 : ℝ)..s, ∫ n, G n t ∂ν := by
  have hI : Integrable (Function.uncurry fun t n => G n t)
      ((volume.restrict (Ioc 0 s)).prod ν) := by
    refine (hB.comp_snd (volume.restrict (Ioc 0 s))).mono' hG.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae h,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (measurableSet_Ioc
        (a := (0 : ℝ)) (b := s)))] with p hp hq
    exact (hp.2 p.1 hq.1.le).2
  have e : ∀ᵐ n ∂ν, ∫ t in Ioc 0 s, G n t = f n s - f n 0 := by
    filter_upwards [h] with n hn
    rw [← intervalIntegral.integral_of_le hs]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) ?_
    · rw [uIcc_of_le hs] at ht
      exact (hn.2 t ht.1).1
    · refine (hn.1.mono fun t ht => ?_).intervalIntegrable
      rw [uIcc_of_le hs] at ht
      exact ht.1
  refine ⟨hI.integral_prod_right.congr e, ?_⟩
  rw [intervalIntegral.integral_of_le hs, integral_integral_swap hI]
  exact (integral_congr_ae e).symm

theorem continuousOn_slope {N : Type*} [MeasurableSpace N] {ν : Measure N}
    {G : N → ℝ → ℝ} {B : N → ℝ} (hB : Integrable B ν)
    (hG : Measurable fun p : ℝ × N => G p.2 p.1)
    (h : ∀ᵐ n ∂ν, ContinuousOn (G n) (Ici 0) ∧ ∀ t, 0 ≤ t → |G n t| ≤ B n) :
    ContinuousOn (fun t => ∫ n, G n t ∂ν) (Ici 0) :=
  continuousOn_of_dominated (fun _ _ => (hG.comp measurable_prodMk_left).aestronglyMeasurable)
    (fun _ ht => h.mono fun _ hn => hn.2 _ ht) hB (h.mono fun _ hn => hn.1)

/-! ### The one-loop function of the counterterm -/

/-- The derivative of `ksDm`. -/
def slopeD (s : ℝ) : ℝ := ∫ t in Ioo (0 : ℝ) 1, -4 * (hump t ^ 2 / loopA t s ^ 2)

theorem slope_kernel {t s : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hs : 0 ≤ s) :
    |-4 * (hump t ^ 2 / loopA t s ^ 2)| ≤ 4 := by
  have h1 := loopA_ge ht hs
  obtain ⟨k0, k1⟩ := hump_mem ht
  have h2 : hump t ^ 2 / loopA t s ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact pow_le_pow_left₀ k0.le (k1.trans h1) 2
  have h3 : 0 ≤ hump t ^ 2 / loopA t s ^ 2 := by positivity
  rw [abs_le]
  constructor <;> linarith

theorem measurable_kernel :
    Measurable fun p : ℝ × ℝ => -4 * (hump p.2 ^ 2 / loopA p.2 p.1 ^ 2) := by
  unfold loopA hump
  fun_prop

theorem continuousOn_kernel {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun s => -4 * (hump t ^ 2 / loopA t s ^ 2)) (Ici 0) :=
  continuousOn_const.mul (continuousOn_const.div ((continuous_loopA t).continuousOn.pow 2)
    fun _ hs => pow_ne_zero 2 (zero_lt_one.trans_le (loopA_ge ht hs)).ne')

theorem slopeD_bound {s : ℝ} (hs : 0 ≤ s) : |slopeD s| ≤ 4 := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1)
    (f := fun t => -4 * (hump t ^ 2 / loopA t s ^ 2)) (C := 4) (by simp)
    fun t ht => slope_kernel ht hs
  simpa [slopeD] using h

theorem continuousOn_slopeD : ContinuousOn slopeD (Ici 0) := by
  refine continuousOn_slope (B := fun _ => 4) (integrable_const _) measurable_kernel ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact ⟨continuousOn_kernel ht, fun s hs => slope_kernel ht hs⟩

theorem ksDm_eq {s : ℝ} (hs : 0 ≤ s) : ksDm s = ∫ t in (0 : ℝ)..s, slopeD t := by
  have h := (integral_slope (ν := volume.restrict (Ioo (0 : ℝ) 1))
    (f := fun t s => -4 * ksDmKer s t) (B := fun _ => 4) (integrable_const _) measurable_kernel
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine ⟨continuousOn_kernel ht, fun s hs => ⟨?_, slope_kernel ht hs⟩⟩
      have hA := (zero_lt_one.trans_le (loopA_ge ht hs)).ne'
      have e : (fun s => -4 * ksDmKer s t) = fun s => -4 * (hump t ^ 2 * (s / loopA t s)) := by
        funext x
        unfold ksDmKer hump loopA hump
        ring
      rw [e]
      refine ((((hasDerivAt_id' s).fun_div (hasDerivAt_loopA t s) hA).const_mul
        (hump t ^ 2)).const_mul (-4)).congr_deriv ?_
      field_simp
      unfold loopA
      ring) hs).2
  rw [show (∫ t in (0 : ℝ)..s, slopeD t) = _ from h.symm, ksDm,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [ksDmKer]

/-! ### The terms of order `1/u` -/

/-- Twice the integral over `x` of `leadA`, plus `leadB`. -/
def leadSum (s σ : ℝ) : ℝ :=
  hump σ * (1 - σ) / loopA σ s * (16 * σ * (5 * σ - 3) - 112 * hump σ / loopA σ s -
    16 * σ ^ 2 * (1 - 1 / loopA σ s)) + leadB σ s

theorem continuousOn_leadB {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (fun σ => 1 / loopA σ s) (Icc 0 1) := by
  refine continuousOn_const.div (Continuous.continuousOn (by unfold loopA hump; fun_prop))
    fun σ hσ => ?_
  have : 0 ≤ hump σ * s := mul_nonneg (mul_nonneg hσ.1 (by linarith [hσ.2])) hs
  unfold loopA
  linarith

theorem integral_leadSum {s : ℝ} (hs : 0 ≤ s) :
    IntervalIntegrable (leadSum s) volume 0 1 ∧ ∫ σ in (0 : ℝ)..1, leadSum s σ = 12 * slopeD s := by
  have hi := continuousOn_leadB hs
  have hk : Continuous hump := by unfold hump; fun_prop
  have hc : ContinuousOn (leadSum s) (Icc 0 1) := by
    have e : leadSum s = fun σ => hump σ * (1 - σ) * (1 / loopA σ s) * (16 * σ * (5 * σ - 3) -
        112 * hump σ * (1 / loopA σ s) - 16 * σ ^ 2 * (1 - 1 / loopA σ s)) +
        16 * hump σ ^ 2 * (1 / loopA σ s) := by
      funext σ
      unfold leadSum leadB
      ring
    rw [e]
    fun_prop
  have hI := hc.intervalIntegrable_of_Icc zero_le_one (μ := volume)
  refine ⟨hI, ?_⟩
  have hI' : IntervalIntegrable (fun σ => leadSum s (1 - σ)) volume 0 1 := by
    have := (hI.comp_sub_left 1).symm
    simpa using this
  have hr : ∫ σ in (0 : ℝ)..1, leadSum s (1 - σ) = ∫ σ in (0 : ℝ)..1, leadSum s σ := by
    rw [intervalIntegral.integral_comp_sub_left (leadSum s) 1]
    simp
  have hadd : ∫ σ in (0 : ℝ)..1, (leadSum s σ + leadSum s (1 - σ)) =
      ∫ σ in (0 : ℝ)..1, 24 * (-4 * (hump σ ^ 2 / loopA σ s ^ 2)) := by
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [uIcc_of_le zero_le_one] at hσ
    have h1 : 0 ≤ hump σ * s := mul_nonneg (mul_nonneg hσ.1 (by linarith [hσ.2])) hs
    have hA : loopA σ s ≠ 0 := by unfold loopA; linarith
    have k' : hump (1 - σ) = hump σ := by unfold hump; ring
    have A' : loopA (1 - σ) s = loopA σ s := by unfold loopA; rw [k']
    simp only [leadSum, leadB, A', k']
    field_simp
    unfold hump
    ring
  rw [intervalIntegral.integral_add hI hI', hr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one (f := fun σ => -4 * (hump σ ^ 2 / loopA σ s ^ 2)),
    integral_Ioc_eq_integral_Ioo] at hadd
  unfold slopeD
  linarith

/-- The unit square. -/
def square : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1

theorem measurable_square : MeasurableSet square := measurableSet_Ioo.prod measurableSet_Ioo

theorem square_eq : (volume.restrict square : Measure (ℝ × ℝ)) =
    (volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioo 0 1)) := by
  rw [Measure.prod_restrict]; rfl

instance : IsFiniteMeasure (volume.restrict square : Measure (ℝ × ℝ)) := by
  rw [square_eq]; infer_instance

theorem integrable_leadA {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun p : ℝ × ℝ => leadA p.1 p.2 s) (volume.restrict square) := by
  refine (integrable_const (128 : ℝ)).mono' (Measurable.aestronglyMeasurable (by
    unfold leadA coefA coefA' loopA hump
    fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurable_square] with p hp using leadA_bound hp.1 hp.2 hs

theorem integral_unit_affine (a b : ℝ) : ∫ x in Ioo (0 : ℝ) 1, (a + x * b) = a + b / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add (f := fun _ => a) (g := fun x => x * b)
      intervalIntegrable_const ((by fun_prop : Continuous fun x => x * b).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const]
  simp
  ring

theorem leadB_bound {w s : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) (hs : 0 ≤ s) : |leadB w s| ≤ 16 := by
  obtain ⟨k0, k1⟩ := hump_mem hw
  have hA := loopA_ge hw hs
  unfold leadB
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
  nlinarith

/-- **The sum of the leading terms** is the one of the mass counterterm. -/
theorem lead_total {s : ℝ} (hs : 0 ≤ s) :
    2 * (∫ p in square, leadA p.1 p.2 s) + ∫ w in Ioo (0 : ℝ) 1, leadB w s = 12 * slopeD s := by
  have hIA := integrable_leadA hs
  have hIB : IntegrableOn (fun w => leadB w s) (Ioo 0 1) := by
    refine (integrable_const (16 : ℝ)).mono' (Measurable.aestronglyMeasurable (by
      unfold leadB loopA hump
      fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw using leadB_bound hw hs
  rw [square_eq] at hIA ⊢
  rw [integral_prod_symm _ hIA, ← integral_const_mul,
    ← integral_add (hIA.integral_prod_right.const_mul 2) hIB,
    ← (integral_leadSum hs).2, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun σ hσ => ?_
  have hA := (zero_lt_one.trans_le (loopA_ge hσ hs)).ne'
  have e : ∀ x, leadA x σ s =
      hump σ * (1 - σ) / loopA σ s * (16 * σ * (5 * σ - 3) - 48 * hump σ / loopA σ s -
        16 * σ ^ 2 * (1 - 1 / loopA σ s)) +
      x * (hump σ * (1 - σ) / loopA σ s * (-(16 * σ * (5 * σ - 3)) - 16 * hump σ / loopA σ s +
        16 * σ ^ 2 * (1 - 1 / loopA σ s))) := by
    intro x
    unfold leadA coefA coefA'
    field_simp
    ring
  simp only [e, integral_unit_affine]
  unfold leadSum
  ring

/-! ### The layer at `r = 1` -/

theorem q_pos_closed {r u a : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hu : 0 < u) (ha : 1 ≤ a) :
    min 1 u / 2 ≤ r ^ 2 * a + (1 - r) * u := by
  have h1 := min_le_left 1 u
  have h2 := min_le_right 1 u
  have h0 : 0 < min 1 u := lt_min one_pos hu
  have h3 : r ^ 2 * min 1 u ≤ r ^ 2 * a :=
    mul_le_mul_of_nonneg_left (h1.trans ha) (sq_nonneg r)
  have h4 : (1 - r) * min 1 u ≤ (1 - r) * u :=
    mul_le_mul_of_nonneg_left h2 (by linarith [hr.2])
  nlinarith [mul_nonneg h0.le (sq_nonneg (r - 1 / 2))]

/-- The integral over the layer: `∫ r (2 - r) / q² = 1 / (u a)`. -/
theorem integral_layer {u a : ℝ} (hu : 0 < u) (ha : 1 ≤ a) :
    ∫ r in Ioo (0 : ℝ) 1, r * (2 - r) / (r ^ 2 * a + (1 - r) * u) ^ 2 = 1 / (u * a) := by
  have hq : ∀ r ∈ Icc (0 : ℝ) 1, 0 < r ^ 2 * a + (1 - r) * u := fun r hr =>
    lt_of_lt_of_le (by have := lt_min one_pos hu; linarith) (q_pos_closed hr hu ha)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => r ^ 2 / (u * (r ^ 2 * a + (1 - r) * u)))]
  · simp
  · intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    have h0 := hq r hr
    have d1 := (hasDerivAt_pow 2 r)
    have d2 := ((d1.mul_const a).fun_add (((hasDerivAt_id' r).const_sub 1).mul_const u)).const_mul u
    refine (d1.fun_div d2 (mul_pos hu h0).ne').congr_deriv ?_
    push_cast
    field_simp
    ring
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => pow_ne_zero 2 (hq r hr).ne'

theorem layerB_bound {r b w s u : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hw : w ∈ Ioo (0 : ℝ) 1) (hs : 0 ≤ s) (hu : 0 < u) :
    |layerB r b w s u| ≤ 16 * (2 / (min 1 u / 2) ^ 2) := by
  have hq := q_pos_closed (Ioo_subset_Icc_self hr) hu (loopA_ge hb hs)
  have hm : 0 < min 1 u / 2 := by have := lt_min one_pos hu; linarith
  have hY0 := (ksU_ksDYmax_pos hb hw).le
  have hY1 := ksU_ksDYmax_le_one (w := w) hb
  obtain ⟨k0, k1⟩ := hump_mem hb
  obtain ⟨r0, r1⟩ := hr
  have hq0 : 0 < denQ r (loopA b) s u := hm.trans_le hq
  have h1 : 0 ≤ r * (2 - r) := mul_nonneg r0.le (by linarith)
  have h2 : r * (2 - r) ≤ 2 := by nlinarith
  have h3 : r * (2 - r) / denQ r (loopA b) s u ^ 2 ≤ 2 / (min 1 u / 2) ^ 2 := by
    gcongr
    exact hq
  have h4 : 0 ≤ r * (2 - r) / denQ r (loopA b) s u ^ 2 := by positivity
  have h5 : hump b ^ 2 * ksDYmax b w ≤ 1 :=
    (mul_le_mul (pow_le_one₀ k0.le k1) hY1 hY0 zero_le_one).trans_eq (one_mul 1)
  have h6 : 0 ≤ hump b ^ 2 * ksDYmax b w := by positivity
  unfold layerB
  rw [abs_of_nonneg (by positivity)]
  calc _ = 16 * (hump b ^ 2 * ksDYmax b w * (r * (2 - r) / denQ r (loopA b) s u ^ 2)) := by ring
    _ ≤ 16 * (1 * (2 / (min 1 u / 2) ^ 2)) := by gcongr
    _ = _ := by ring

/-- The unit cube, as a measure. -/
def cube : Measure ((ℝ × ℝ) × ℝ) := (volume.restrict square).prod (volume.restrict (Ioo 0 1))

instance : IsFiniteMeasure cube := by unfold cube; infer_instance

theorem cube_mem : ∀ᵐ p ∂cube, p.1.1 ∈ Ioo (0 : ℝ) 1 ∧ p.1.2 ∈ Ioo (0 : ℝ) 1 ∧
    p.2 ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurable_square),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)] with p h1 h2
  exact ⟨h1.1, h1.2, h2⟩

theorem integrable_layerB {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u) :
    Integrable (fun p : (ℝ × ℝ) × ℝ => layerB p.1.1 p.1.2 p.2 s u) cube := by
  refine (integrable_const (16 * (2 / (min 1 u / 2) ^ 2))).mono' (Measurable.aestronglyMeasurable
    (by unfold layerB denQ loopA hump ksDYmax; fun_prop)) ?_
  filter_upwards [cube_mem] with p hp using layerB_bound hp.1 hp.2.1 hp.2.2 hs hu

theorem integral_first {s : ℝ} : ∫ p, p.1.1 * leadB p.2 s ∂cube =
    1 / 2 * ∫ w in Ioo (0 : ℝ) 1, leadB w s := by
  unfold cube
  rw [integral_prod_mul (fun q : ℝ × ℝ => q.1) (fun w => leadB w s), square_eq]
  have h := integral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (ν := volume.restrict (Ioo (0 : ℝ) 1)) (fun r : ℝ => r) (fun _ : ℝ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h]
  have h2 := integral_unit_affine 0 1
  simp only [zero_add, mul_one] at h2
  rw [h2]
  simp

theorem integral_layerB {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u) :
    ∫ p, layerB p.1.1 p.1.2 p.2 s u ∂cube =
      1 / 2 * (∫ w in Ioo (0 : ℝ) 1, leadB w s) / u := by
  have hI := integrable_layerB hs hu
  have hI2 := hI.integral_prod_left
  unfold cube at hI ⊢
  rw [integral_prod _ hI]
  rw [square_eq] at hI2 ⊢
  rw [integral_prod_symm _ hI2, ← integral_const_mul, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioo fun b hb => ?_
  have hY := ksW_integral_ksDYmax hb
  have hl := integral_layer hu (loopA_ge hb hs)
  have hA := (zero_lt_one.trans_le (loopA_ge hb hs)).ne'
  simp only [layerB, denQ, integral_mul_const, integral_const_mul, hY, hl]
  unfold leadB
  field_simp

end

end QED.FourLoop.DressedLoop.UnitBound

end
