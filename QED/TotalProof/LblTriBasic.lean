/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Integration on the open triangle

The triangle `tri = {(x, y) | 0 < x, 0 < y, x + y < 1}` with `z = 1 - x - y`, and the quadratic
form `triD s₁ s₂ s₃ x y = s₁ x y + s₂ x z + s₃ y z`, which is positive on the triangle and on the
open edges and vanishes at the three corners.

* `setIntegral_tri`: Fubini;
* `setIntegral_tri_dy`, `setIntegral_tri_dx`: integration of a derivative in one variable;
* `integrableOn_tri_of_bound`: a continuous function bounded by `C (1 + 1 / D)` is integrable.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.TotalProof.Lbl

/-- The open triangle `0 < x`, `0 < y`, `x + y < 1`. -/
def tri : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

/-- The quadratic form `s₁ x y + s₂ x z + s₃ y z` with `z = 1 - x - y`. -/
def triD (s₁ s₂ s₃ x y : ℝ) : ℝ :=
  s₁ * (x * y) + s₂ * (x * (1 - x - y)) + s₃ * (y * (1 - x - y))

theorem isOpen_tri : IsOpen tri :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

theorem measurableSet_tri : MeasurableSet tri := isOpen_tri.measurableSet

private theorem indicator_tri (f : ℝ × ℝ → ℝ) (x y : ℝ) :
    tri.indicator f (x, y) =
      (Ioo (0 : ℝ) 1).indicator (fun x => (Ioo 0 (1 - x)).indicator (fun y => f (x, y)) y) x := by
  by_cases h : (x, y) ∈ tri
  · obtain ⟨h1, h2, h3⟩ := h
    simp only at h1 h2 h3
    rw [indicator_of_mem (show (x, y) ∈ tri from ⟨h1, h2, h3⟩),
      indicator_of_mem (show x ∈ Ioo (0 : ℝ) 1 from ⟨h1, by linarith⟩),
      indicator_of_mem (show y ∈ Ioo 0 (1 - x) from ⟨h2, by linarith⟩)]
  · rw [indicator_of_notMem h]
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hx, indicator_of_notMem]
      exact fun hy => h ⟨hx.1, hy.1, by simp only; linarith [hy.2]⟩
    · rw [indicator_of_notMem hx]

/-- Fubini on the triangle. -/
theorem setIntegral_tri {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f tri) :
    ∫ p in tri, f p = ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo 0 (1 - x), f (x, y) := by
  rw [← integral_indicator measurableSet_tri, Measure.volume_eq_prod,
    integral_prod _ ((integrable_indicator_iff measurableSet_tri).2 hf),
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [indicator_tri]
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · simp only [indicator_of_mem hx]
    rw [integral_indicator measurableSet_Ioo]
  · simp only [indicator_of_notMem hx, integral_zero]

/-- Fubini on the triangle, with interval integrals. -/
theorem setIntegral_tri_interval {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f tri) :
    ∫ p in tri, f p = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), f (x, y) := by
  rw [setIntegral_tri hf, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [intervalIntegral.integral_of_le (by linarith [hx.2]), integral_Ioc_eq_integral_Ioo]

/-- Almost every slice of an integrable function on the triangle is integrable. -/
theorem ae_integrableOn_slice {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f tri) :
    ∀ᵐ x : ℝ, x ∈ Ioo (0 : ℝ) 1 → IntegrableOn (fun y => f (x, y)) (Ioo 0 (1 - x)) := by
  have h := (integrable_indicator_iff measurableSet_tri).2 hf
  rw [Measure.volume_eq_prod] at h
  filter_upwards [h.prod_right_ae] with x hx hx1
  simp only [indicator_tri, indicator_of_mem hx1] at hx
  exact (integrable_indicator_iff measurableSet_Ioo).1 hx

/-- Integration of a `y`-derivative over the triangle. -/
theorem setIntegral_tri_dy {V V' : ℝ → ℝ → ℝ}
    (hc : ∀ x ∈ Ioo (0 : ℝ) 1, ContinuousOn (V x) (Icc 0 (1 - x)))
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo 0 (1 - x), HasDerivAt (V x) (V' x y) y)
    (hi : IntegrableOn (fun p : ℝ × ℝ => V' p.1 p.2) tri) :
    ∫ p in tri, V' p.1 p.2 = ∫ x in (0 : ℝ)..1, (V x (1 - x) - V x 0) := by
  rw [setIntegral_tri hi, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [ae_integrableOn_slice hi] with x hx hx1
  have h0 : (0 : ℝ) ≤ 1 - x := by linarith [hx1.2]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h0]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0 (hc x hx1) (hd x hx1) ?_
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h0]
  exact hx hx1

theorem swap_preimage_tri : Prod.swap ⁻¹' tri = tri := by
  ext ⟨x, y⟩
  simp only [tri, mem_preimage, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, by linarith⟩

private theorem mp_swap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) := by
  rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap

theorem setIntegral_tri_swap (f : ℝ × ℝ → ℝ) : ∫ p in tri, f p.swap = ∫ p in tri, f p := by
  have h := mp_swap.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding f tri
  rwa [swap_preimage_tri] at h

theorem integrableOn_tri_swap {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f tri) :
    IntegrableOn (fun p => f p.swap) tri := by
  have h := (mp_swap.integrableOn_comp_preimage
    MeasurableEquiv.prodComm.measurableEmbedding (f := f) (s := tri)).2 hf
  rwa [swap_preimage_tri] at h

/-- Integration of an `x`-derivative over the triangle. -/
theorem setIntegral_tri_dx {V V' : ℝ → ℝ → ℝ}
    (hc : ∀ y ∈ Ioo (0 : ℝ) 1, ContinuousOn (fun x => V x y) (Icc 0 (1 - y)))
    (hd : ∀ y ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo 0 (1 - y), HasDerivAt (fun x => V x y) (V' x y) x)
    (hi : IntegrableOn (fun p : ℝ × ℝ => V' p.1 p.2) tri) :
    ∫ p in tri, V' p.1 p.2 = ∫ y in (0 : ℝ)..1, (V (1 - y) y - V 0 y) := by
  rw [← setIntegral_tri_swap]
  exact setIntegral_tri_dy (V := fun y x => V x y) (V' := fun y x => V' x y) hc hd
    (integrableOn_tri_swap hi)

/-! ### The majorant -/

/-- The shear `(x, y) ↦ (x, 1 - x - y)`, which permutes the corners `(0, 1)` and `(0, 0)`. -/
def triShear (p : ℝ × ℝ) : ℝ × ℝ := (p.1, 1 - p.1 - p.2)

private theorem triShear_invol (p : ℝ × ℝ) : triShear (triShear p) = p := by
  ext <;> simp [triShear]

private theorem measurable_triShear : Measurable triShear := by unfold triShear; fun_prop

/-- The shear as a measurable equivalence. -/
private def shearEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun := triShear
  invFun := triShear
  left_inv := triShear_invol
  right_inv := triShear_invol
  measurable_toFun := measurable_triShear
  measurable_invFun := measurable_triShear

private theorem mp_shear : MeasurePreserving triShear := by
  rw [Measure.volume_eq_prod]
  refine (MeasurePreserving.id volume).skew_product (g := fun x y => 1 - x - y) (by fun_prop) ?_
  exact .of_forall fun x => (Measure.measurePreserving_sub_left volume (1 - x)).map_eq

theorem shear_preimage_tri : triShear ⁻¹' tri = tri := by
  ext ⟨x, y⟩
  simp only [tri, triShear, mem_preimage, mem_ofPred_eq]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

theorem integrableOn_tri_shear {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f tri) :
    IntegrableOn (fun p => f (triShear p)) tri := by
  have h := (mp_shear.integrableOn_comp_preimage shearEquiv.measurableEmbedding
    (f := f) (s := tri)).2 hf
  rwa [shear_preimage_tri] at h

theorem setIntegral_tri_shear (f : ℝ × ℝ → ℝ) :
    ∫ p in tri, f (triShear p) = ∫ p in tri, f p := by
  have h := mp_shear.setIntegral_preimage_emb shearEquiv.measurableEmbedding f tri
  rwa [shear_preimage_tri] at h

private theorem integrableOn_inv_x : IntegrableOn (fun p : ℝ × ℝ => (1 - p.1)⁻¹) tri := by
  have hm : Measurable (fun p : ℝ × ℝ => (1 - p.1)⁻¹) := by fun_prop
  rw [← integrable_indicator_iff measurableSet_tri, Measure.volume_eq_prod,
    integrable_prod_iff (hm.indicator measurableSet_tri).aestronglyMeasurable]
  constructor
  · refine .of_forall fun x => ?_
    simp only [indicator_tri]
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · simp only [indicator_of_mem hx]
      rw [integrable_indicator_iff measurableSet_Ioo]
      exact integrableOn_const (by simp)
    · simp only [indicator_of_notMem hx]; exact integrable_zero _ _ _
  · have : (fun x => ∫ y, ‖tri.indicator (fun p : ℝ × ℝ => (1 - p.1)⁻¹) (x, y)‖) =
        (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) := by
      funext x
      simp only [indicator_tri]
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · have h1 : 0 < 1 - x := by linarith [hx.2]
        simp only [indicator_of_mem hx, norm_indicator_eq_indicator_norm]
        rw [integral_indicator measurableSet_Ioo, setIntegral_const]
        simp [abs_of_pos h1, h1.le, h1.ne']
      · simp only [indicator_of_notMem hx, norm_zero, integral_zero]
    rw [this, integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by simp)

/-- The sum of the three corner singularities. -/
theorem integrableOn_corners :
    IntegrableOn (fun p : ℝ × ℝ => (1 - p.1)⁻¹ + (1 - p.2)⁻¹ + (p.1 + p.2)⁻¹) tri := by
  have h2 := integrableOn_tri_swap integrableOn_inv_x
  have h3 := integrableOn_tri_shear h2
  refine (integrableOn_inv_x.add h2).add (h3.congr_fun (fun p _ => ?_) measurableSet_tri)
  simp only [triShear, Prod.fst_swap]
  congr 1; ring

variable {s₁ s₂ s₃ : ℝ}

theorem triD_pos (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y ≤ 1) (h : 0 < x * y + x * (1 - x - y) + y * (1 - x - y)) :
    0 < triD s₁ s₂ s₃ x y := by
  have hz : 0 ≤ 1 - x - y := by linarith
  set m := min s₁ (min s₂ s₃)
  have hm : 0 < m := lt_min h₁ (lt_min h₂ h₃)
  have a1 := mul_le_mul_of_nonneg_right (min_le_left s₁ (min s₂ s₃)) (mul_nonneg hx hy)
  have a2 := mul_le_mul_of_nonneg_right
    ((min_le_right s₁ (min s₂ s₃)).trans (min_le_left _ _)) (mul_nonneg hx hz)
  have a3 := mul_le_mul_of_nonneg_right
    ((min_le_right s₁ (min s₂ s₃)).trans (min_le_right _ _)) (mul_nonneg hy hz)
  have := mul_pos hm h
  unfold triD
  linarith

theorem triD_pos_tri (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) {p : ℝ × ℝ} (hp : p ∈ tri) :
    0 < triD s₁ s₂ s₃ p.1 p.2 := by
  obtain ⟨h1, h2, h3⟩ := hp
  have h4 : 0 < 1 - p.1 - p.2 := by linarith
  exact triD_pos h₁ h₂ h₃ h1.le h2.le h3.le (by positivity)

/-- The form is positive on every closed vertical slice over `0 < x < 1`. -/
theorem triD_pos_slice (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Icc 0 (1 - x)) : 0 < triD s₁ s₂ s₃ x y := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  refine triD_pos h₁ h₂ h₃ h1.le h3 (by linarith) ?_
  have := mul_pos h1 (sub_pos.2 h2)
  have := mul_nonneg h3 (sub_nonneg.2 h4)
  nlinarith

/-- The form is positive on every closed horizontal slice over `0 < y < 1`. -/
theorem triD_pos_slice' (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) {x y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Icc 0 (1 - y)) : 0 < triD s₁ s₂ s₃ x y := by
  have := triD_pos_slice h₁ h₃ h₂ hy hx
  unfold triD at this ⊢
  linarith

theorem continuous_triD : Continuous fun p : ℝ × ℝ => triD s₁ s₂ s₃ p.1 p.2 := by
  unfold triD; fun_prop

/-- `1 / D` is integrable on the triangle. -/
theorem integrableOn_inv_triD (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) :
    IntegrableOn (fun p : ℝ × ℝ => (triD s₁ s₂ s₃ p.1 p.2)⁻¹) tri := by
  set m := min s₁ (min s₂ s₃) with hm'
  have hm : 0 < m := lt_min h₁ (lt_min h₂ h₃)
  refine (integrableOn_corners.const_mul (3 / m)).mono'
    ((continuous_triD.continuousOn.inv₀ fun p hp =>
      (triD_pos_tri h₁ h₂ h₃ hp).ne').aestronglyMeasurable measurableSet_tri) ?_
  refine (ae_restrict_iff' measurableSet_tri).2 (.of_forall fun p hp => ?_)
  have hD := triD_pos_tri h₁ h₂ h₃ hp
  obtain ⟨hx, hy, hxy⟩ := hp
  obtain ⟨x, y⟩ := p
  simp only at hx hy hxy hD ⊢
  have hz : 0 < 1 - x - y := by linarith
  have k1 : 0 < 1 - x := by linarith
  have k2 : 0 < 1 - y := by linarith
  have a1 := mul_le_mul_of_nonneg_right (min_le_left s₁ (min s₂ s₃)) (mul_pos hx hy).le
  have a2 := mul_le_mul_of_nonneg_right
    ((min_le_right s₁ (min s₂ s₃)).trans (min_le_left _ _)) (mul_pos hx hz).le
  have a3 := mul_le_mul_of_nonneg_right
    ((min_le_right s₁ (min s₂ s₃)).trans (min_le_right _ _)) (mul_pos hy hz).le
  have hDm : m * (x * y + x * (1 - x - y) + y * (1 - x - y)) ≤ triD s₁ s₂ s₃ x y := by
    unfold triD; linarith
  rw [Real.norm_of_nonneg (inv_pos.2 hD).le]
  have key : ∀ w : ℝ, 0 < w →
      w / 3 ≤ x * y + x * (1 - x - y) + y * (1 - x - y) →
      (triD s₁ s₂ s₃ x y)⁻¹ ≤ 3 / m * w⁻¹ := by
    intro w hw h
    rw [show 3 / m * w⁻¹ = (m * (w / 3))⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) ((mul_le_mul_of_nonneg_left h hm.le).trans hDm)
  have b1 : 0 < 3 / m * (1 - x)⁻¹ := by positivity
  have b2 : 0 < 3 / m * (1 - y)⁻¹ := by positivity
  have b3 : 0 < 3 / m * (x + y)⁻¹ := by positivity
  rw [mul_add, mul_add]
  by_cases c1 : 1 / 3 ≤ x
  · have := key (1 - x) k1 (by nlinarith [mul_pos hy hz])
    linarith
  · by_cases c2 : 1 / 3 ≤ y
    · have := key (1 - y) k2 (by nlinarith [mul_pos hx hz])
      linarith
    · have := key (x + y) (by positivity) (by nlinarith [mul_pos hx hy])
      linarith

theorem volume_tri_lt_top : volume tri < ⊤ := by
  refine (measure_mono (t := Icc ((0 : ℝ), (0 : ℝ)) (1, 1)) fun p hp => ?_).trans_lt
    isCompact_Icc.measure_lt_top
  obtain ⟨h1, h2, h3⟩ := hp
  exact ⟨⟨h1.le, h2.le⟩, ⟨by simp only; linarith, by simp only; linarith⟩⟩

/-- A function continuous on the triangle and bounded by `C (1 + 1 / D)` is integrable there. -/
theorem integrableOn_tri_of_bound (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f tri) (C : ℝ)
    (hb : ∀ p ∈ tri, |f p| ≤ C * (1 + (triD s₁ s₂ s₃ p.1 p.2)⁻¹)) : IntegrableOn f tri := by
  refine (((integrableOn_const (C := (1 : ℝ)) volume_tri_lt_top.ne).add
    (integrableOn_inv_triD h₁ h₂ h₃)).const_mul C).mono'
    (hf.aestronglyMeasurable measurableSet_tri) ?_
  exact (ae_restrict_iff' measurableSet_tri).2 (.of_forall fun p hp => hb p hp)

/-- A continuous function is bounded on the triangle. -/
theorem exists_bound_tri {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ tri, |f p| ≤ C := by
  have hK := isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (1, 1))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun p hp => (hC p ?_).trans (le_max_left _ _)⟩
  obtain ⟨h1, h2, h3⟩ := hp
  exact ⟨⟨h1.le, h2.le⟩, ⟨by simp only; linarith, by simp only; linarith⟩⟩

theorem integrableOn_tri_continuous {f : ℝ × ℝ → ℝ} (hf : Continuous f) : IntegrableOn f tri := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_tri hf
  refine integrableOn_tri_of_bound one_pos one_pos one_pos hf.continuousOn C fun p hp => ?_
  have := inv_pos.2 (triD_pos_tri (s₁ := 1) (s₂ := 1) (s₃ := 1) one_pos one_pos one_pos hp)
  nlinarith [hC p hp]

/-- `f / D` is integrable for continuous `f`. -/
theorem integrableOn_div_triD (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) : IntegrableOn (fun p => f p / triD s₁ s₂ s₃ p.1 p.2) tri := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_tri hf
  refine integrableOn_tri_of_bound h₁ h₂ h₃ (hf.continuousOn.div continuous_triD.continuousOn
    fun p hp => (triD_pos_tri h₁ h₂ h₃ hp).ne') C fun p hp => ?_
  have := inv_pos.2 (triD_pos_tri h₁ h₂ h₃ hp)
  rw [div_eq_mul_inv, abs_mul, abs_of_pos this]
  nlinarith [mul_le_mul_of_nonneg_right (hC p hp) this.le]

/-- `f ln D` is integrable for continuous `f`. -/
theorem integrableOn_mul_log_triD (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) :
    IntegrableOn (fun p => f p * Real.log (triD s₁ s₂ s₃ p.1 p.2)) tri := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_tri hf
  obtain ⟨B, hB0, hB⟩ := exists_bound_tri (continuous_triD (s₁ := s₁) (s₂ := s₂) (s₃ := s₃))
  refine integrableOn_tri_of_bound h₁ h₂ h₃ (hf.continuousOn.mul
    (continuous_triD.continuousOn.log fun p hp => (triD_pos_tri h₁ h₂ h₃ hp).ne'))
    (C * (B + 1)) fun p hp => ?_
  have hD := triD_pos_tri h₁ h₂ h₃ hp
  have hi := inv_pos.2 hD
  have hl : |Real.log (triD s₁ s₂ s₃ p.1 p.2)| ≤ B + (triD s₁ s₂ s₃ p.1 p.2)⁻¹ := by
    have e1 := Real.log_le_sub_one_of_pos hD
    have e2 := Real.log_le_sub_one_of_pos hi
    rw [Real.log_inv] at e2
    have e3 := (le_abs_self _).trans (hB p hp)
    rw [abs_le]; constructor <;> linarith
  rw [abs_mul]
  calc _ ≤ C * (B + (triD s₁ s₂ s₃ p.1 p.2)⁻¹) :=
        mul_le_mul (hC p hp) hl (abs_nonneg _) hC0
    _ ≤ C * ((B + 1) * (1 + (triD s₁ s₂ s₃ p.1 p.2)⁻¹)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC0
        nlinarith [mul_nonneg hB0 hi.le]
    _ = _ := by ring

/-- `x y z f / D²` is integrable for continuous `f`; the factor `x y z / D²` is bounded. -/
theorem integrableOn_div_triD_sq (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) :
    IntegrableOn (fun p => p.1 * p.2 * (1 - p.1 - p.2) * f p / triD s₁ s₂ s₃ p.1 p.2 ^ 2) tri := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_tri hf
  set m := min s₁ (min s₂ s₃)
  have hm : 0 < m := lt_min h₁ (lt_min h₂ h₃)
  refine integrableOn_tri_of_bound h₁ h₂ h₃ (ContinuousOn.div (by fun_prop)
    (continuous_triD.continuousOn.pow 2) fun p hp =>
      (pow_pos (triD_pos_tri h₁ h₂ h₃ hp) 2).ne') (C / m ^ 2) fun p hp => ?_
  have hD := triD_pos_tri h₁ h₂ h₃ hp
  have hi := inv_pos.2 hD
  have hCp := hC p hp
  obtain ⟨hx, hy, hxy⟩ := hp
  obtain ⟨x, y⟩ := p
  simp only at hx hy hxy hD hi hCp ⊢
  have hz : 0 < 1 - x - y := by linarith
  have hDm : m * (x * y + x * (1 - x - y) + y * (1 - x - y)) ≤ triD s₁ s₂ s₃ x y := by
    have a1 := mul_le_mul_of_nonneg_right (min_le_left s₁ (min s₂ s₃)) (mul_pos hx hy).le
    have a2 := mul_le_mul_of_nonneg_right
      ((min_le_right s₁ (min s₂ s₃)).trans (min_le_left _ _)) (mul_pos hx hz).le
    have a3 := mul_le_mul_of_nonneg_right
      ((min_le_right s₁ (min s₂ s₃)).trans (min_le_right _ _)) (mul_pos hy hz).le
    unfold triD; linarith
  have hq : m ^ 2 * (x * y * (1 - x - y)) ≤ triD s₁ s₂ s₃ x y ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hDm 2)
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [mul_pos (mul_pos hx hy) hz, mul_pos (mul_pos hx hy) (mul_pos hx hy),
      mul_pos (mul_pos hx hz) (mul_pos hx hz), mul_pos (mul_pos hy hz) (mul_pos hy hz)]
  rw [abs_div, abs_mul, abs_of_pos (mul_pos (mul_pos hx hy) hz), abs_of_pos (pow_pos hD 2),
    div_le_iff₀ (pow_pos hD 2)]
  calc _ ≤ x * y * (1 - x - y) * C := mul_le_mul_of_nonneg_left hCp (by positivity)
    _ = C / m ^ 2 * (m ^ 2 * (x * y * (1 - x - y))) := by field_simp
    _ ≤ C / m ^ 2 * triD s₁ s₂ s₃ x y ^ 2 := mul_le_mul_of_nonneg_left hq (by positivity)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : 0 ≤ C / m ^ 2 := by positivity
      nlinarith

end QED.TotalProof.Lbl
