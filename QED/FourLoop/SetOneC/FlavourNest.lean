/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.Interfaces

/-!
# Group I(c): the nested integrals of one flavour

The library states the two-loop density with the sum over the flavours inside the nested integrals
`ksDNestA`, `ksDNestB`. Here each flavour is shown to be integrable on its own at `s ≥ 0` and
`u > 0`, so the sum can be taken out:

* `integrable_A`, `integrable_B`: joint integrability of the two integrands for one mass;
* `nestA`, `nestB`: the nested integrals for one mass;
* `ksDNestA_eq_sum`, `ksDNestB_eq_sum`: the sum over the flavours taken out of the integrals;
* `nestA_scale`, `nestB_scale`: the scaling to mass `1`;
* `unitClasses_eq`: `unitClasses` in terms of `nestA` and `nestB`.
-/

@[expose] public section

open MeasureTheory Set QED.ChainProof.SetAKS
open QED.Integration.Feynman (simplexSet simplexPoint)
open QED.Integration.ChengWu (openSimplex mem_openSimplex)

namespace QED.FourLoop.DressedLoop.Flavour

noncomputable section

/-! ### Nested integrals of finite sums -/

section Nested

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [SFinite μ] [SFinite ν]

theorem nested_eq (w : α → ℝ) (F : α → β → ℝ)
    (h : Integrable (fun p : α × β => w p.1 * F p.1 p.2) (μ.prod ν)) :
    ∫ x, w x * ∫ y, F x y ∂ν ∂μ = ∫ p, w p.1 * F p.1 p.2 ∂(μ.prod ν) := by
  rw [integral_prod _ h]
  simp only [integral_const_mul]

theorem nested_sum [Fintype ι] (w : α → ℝ) (c : ι → ℝ) (F : ι → α → β → ℝ)
    (h : ∀ i, Integrable (fun p : α × β => w p.1 * F i p.1 p.2) (μ.prod ν)) :
    ∫ x, w x * ∫ y, ∑ i, c i * F i x y ∂ν ∂μ = ∑ i, c i * ∫ x, w x * ∫ y, F i x y ∂ν ∂μ := by
  have e : (fun p : α × β => w p.1 * ∑ i, c i * F i p.1 p.2) =
      fun p => ∑ i, c i * (w p.1 * F i p.1 p.2) := by
    funext p
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hs : Integrable (fun p : α × β => w p.1 * ∑ i, c i * F i p.1 p.2) (μ.prod ν) := by
    rw [e]
    exact integrable_finsetSum _ fun i _ => (h i).const_mul _
  rw [nested_eq w (fun x y => ∑ i, c i * F i x y) hs, e,
    integral_finsetSum _ fun i _ => (h i).const_mul _]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, nested_eq w (F i) (h i)]

theorem nested_sub (w : α → ℝ) (F G : α → β → ℝ)
    (hF : Integrable (fun p : α × β => w p.1 * F p.1 p.2) (μ.prod ν))
    (hG : Integrable (fun p : α × β => w p.1 * G p.1 p.2) (μ.prod ν)) :
    ∫ x, w x * ∫ y, (F x y - G x y) ∂ν ∂μ =
      (∫ x, w x * ∫ y, F x y ∂ν ∂μ) - ∫ x, w x * ∫ y, G x y ∂ν ∂μ := by
  have e : (fun p : α × β => w p.1 * (F p.1 p.2 - G p.1 p.2)) =
      fun p => w p.1 * F p.1 p.2 - w p.1 * G p.1 p.2 := by
    funext p
    ring
  have hs : Integrable (fun p : α × β => w p.1 * (F p.1 p.2 - G p.1 p.2)) (μ.prod ν) := by
    rw [e]
    exact hF.sub hG
  rw [nested_eq w (fun x y => F x y - G x y) hs, nested_eq w F hF, nested_eq w G hG, e,
    integral_sub hF hG]

end Nested

/-! ### Weights on the triangle -/

/-- Lebesgue measure on the triangle. -/
abbrev tri : Measure (Fin 2 → ℝ) := volume.restrict (simplexSet 2)

theorem tri_eq : tri = volume.restrict (openSimplex 2) :=
  Measure.restrict_congr_set (QED.Integration.ChengWu.simplexSet_ae_eq_openSimplex (0 : Fin 2))

theorem measurable_open : MeasurableSet (openSimplex 2) := ksN_measurableSet_openSimplex 2

theorem measurable_point (i : Fin 3) : Measurable fun l : Fin 2 → ℝ => simplexPoint l i :=
  (QED.TwoLoop.VPHalfAtLimit.continuous_simplexPoint_apply i).measurable

theorem point_zero (l : Fin 2 → ℝ) : simplexPoint l 0 = l 0 :=
  QED.Integration.TwoLoop.simplexPoint_castSucc l 0

theorem point_one (l : Fin 2 → ℝ) : simplexPoint l 1 = l 1 :=
  QED.Integration.TwoLoop.simplexPoint_castSucc l 1

/-- The coordinates of a point of the open triangle. -/
theorem point_pos {l : Fin 2 → ℝ} (hl : l ∈ openSimplex 2) :
    0 < simplexPoint l 0 ∧ 0 < simplexPoint l 1 ∧ 0 < simplexPoint l 2 ∧
      simplexPoint l 0 + simplexPoint l 1 + simplexPoint l 2 = 1 := by
  have h := (mem_openSimplex.1 hl).1
  have h2 := ksN_simplexPoint_two_pos hl
  have h1 : simplexPoint l 2 = 1 - ∑ i, l i := QED.Integration.TwoLoop.simplexPoint_last l
  rw [Fin.sum_univ_two] at h1
  rw [point_zero, point_one]
  exact ⟨h 0, h 1, h2, by linarith⟩

theorem sqrt_inv_int : IntegrableOn (fun x : ℝ => (√x)⁻¹) (Ioo 0 1) := by
  have h : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioo
  simp only [Real.rpow_neg hx.1.le, Real.sqrt_eq_rpow]

theorem weight_int (f : Fin 2 → ℝ → ℝ) (hf : ∀ i, IntegrableOn (f i) (Ioo 0 1)) :
    Integrable (fun l : Fin 2 → ℝ => f 0 (l 0) * f 1 (l 1)) tri := by
  have h := Integrable.fintype_prod (f := f) (μ := fun _ => volume.restrict (Ioo (0 : ℝ) 1)) hf
  simp only [Fin.prod_univ_two] at h
  rw [← Measure.restrict_pi_pi, ← volume_pi] at h
  rw [tri_eq]
  refine IntegrableOn.mono_set (μ := volume) h fun l hl => ?_
  obtain ⟨h0, h1, h2, h3⟩ := point_pos hl
  rw [point_zero] at h0 h3
  rw [point_one] at h1 h3
  intro i _
  fin_cases i
  · exact ⟨h0, by simp only [Fin.zero_eta]; linarith⟩
  · exact ⟨h1, by simp only [Fin.mk_one]; linarith⟩

theorem edge_int : Integrable (fun l => (√(simplexPoint l 0))⁻¹ * (√(simplexPoint l 1))⁻¹) tri := by
  simp only [point_zero, point_one]
  exact weight_int (fun _ x => (√x)⁻¹) fun _ => sqrt_inv_int

theorem last_int : Integrable (fun l => (√(simplexPoint l 2))⁻¹) tri := by
  have h : Integrable (fun l => (√(simplexPoint l 0))⁻¹ * 1) tri := by
    simp only [point_zero]
    exact weight_int ![fun x => (√x)⁻¹, fun _ => 1] fun i => by
      fin_cases i
      · exact sqrt_inv_int
      · exact integrableOn_const (by simp)
  simp only [mul_one] at h
  exact (QED.Integration.SimplexMerge.integrableOn_simplex_comp_perm_iff
    (Equiv.swap (0 : Fin 3) 2) (fun p : Fin 3 → ℝ => (√(p 0))⁻¹)).2 h

/-! ### The self-energy class -/

variable {M u x s : ℝ}

/-- Lebesgue measure on the unit interval. -/
abbrev seg : Measure ℝ := volume.restrict (Ioo 0 1)

theorem measurable_A (M u s : ℝ) :
    Measurable fun p : ℝ × (Fin 2 → ℝ) => p.1⁻¹ * ksDGA M u p.1 s (simplexPoint p.2) := by
  have h : ∀ i, Measurable fun p : ℝ × (Fin 2 → ℝ) => simplexPoint p.2 i :=
    fun i => (measurable_point i).comp measurable_snd
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  unfold ksDGA
  fun_prop

theorem bound_A (hM : 0 < M) (hu : 0 < u) (hs : 0 ≤ s) (hx : x ∈ Ioo (0 : ℝ) 1) {y : Fin 3 → ℝ}
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : y 0 + y 1 + y 2 = 1) :
    |x⁻¹ * ksDGA M u x s y| ≤
      ((16 * (4 * M ^ 2 + s) / M ^ 2 + 64) * (√(M ^ 2 * u))⁻¹) * ((√x)⁻¹ * (√(y 2))⁻¹) := by
  obtain ⟨hx0, hx1⟩ := hx
  have hM2 : 0 < M ^ 2 := by positivity
  have hx' : 0 < 1 - x := by linarith
  simp only [ksDGA, h3, div_one, one_pow, inv_one, one_mul, mul_one]
  set D := y 1 * (y 0 + y 2) * s + (y 0 + y 1) * M ^ 2 + y 2 * (M ^ 2 / (1 - x) + u / x) with hD
  have hq : M ^ 2 ≤ M ^ 2 / (1 - x) := by
    rw [le_div_iff₀ hx']
    nlinarith
  have hux : 0 < u / x := by positivity
  have hs' : 0 ≤ y 1 * (y 0 + y 2) * s := by positivity
  have hD1 : M ^ 2 ≤ D := by
    have : M ^ 2 = (y 0 + y 1) * M ^ 2 + y 2 * M ^ 2 := by rw [← add_mul, h3, one_mul]
    have h4 := mul_le_mul_of_nonneg_left hq h2.le
    have h5 : 0 ≤ y 2 * (u / x) := by positivity
    rw [hD, mul_add]
    linarith
  have hD2 : y 2 * (u / x) ≤ D := by
    have h4 : 0 ≤ (y 0 + y 1) * M ^ 2 := by positivity
    have h5 : 0 ≤ y 2 * (M ^ 2 / (1 - x)) := by positivity
    rw [hD, mul_add]
    linarith
  have hDp : 0 < D := hM2.trans_le hD1
  have hroot : √(M ^ 2 * u) * √(y 2) ≤ √x * D := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hx0.le]
    have h4 := mul_le_mul hD1 hD2 (by positivity) hDp.le
    calc M ^ 2 * u * y 2 = x * (M ^ 2 * (y 2 * (u / x))) := by field_simp
      _ ≤ x * (D * D) := by gcongr
      _ = x * D ^ 2 := by ring
  have hinv : x⁻¹ * D⁻¹ ≤ (√(M ^ 2 * u))⁻¹ * ((√x)⁻¹ * (√(y 2))⁻¹) := by
    have a1 : 0 < √(M ^ 2 * u) := by positivity
    have a2 : 0 < √x := by positivity
    have a3 : 0 < √(y 2) := by positivity
    have hxx : x = √x * √x := (Real.mul_self_sqrt hx0.le).symm
    rw [← mul_inv, ← mul_inv, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    calc √(M ^ 2 * u) * (√x * √(y 2)) = √x * (√(M ^ 2 * u) * √(y 2)) := by ring
      _ ≤ √x * (√x * D) := by gcongr
      _ = x * D := by rw [← mul_assoc, ← hxx]
  have y0le : y 0 ≤ 1 := by linarith
  have y1le : y 1 ≤ 1 := by linarith
  have n1 : |16 * y 1 * (1 - y 1) * (4 * M ^ 2 - (1 - x) * M ^ 2 + (1 - x) * y 1 ^ 2 * s)| ≤
      16 * (4 * M ^ 2 + s) := by
    have b1 : 0 ≤ 4 * M ^ 2 - (1 - x) * M ^ 2 + (1 - x) * y 1 ^ 2 * s := by
      have : 0 ≤ (1 - x) * y 1 ^ 2 * s := by positivity
      nlinarith
    have b2 : (1 - x) * y 1 ^ 2 * s ≤ 1 * 1 * s := by
      gcongr
      · linarith
      · exact pow_le_one₀ h1.le y1le
    have b3 : 4 * M ^ 2 - (1 - x) * M ^ 2 + (1 - x) * y 1 ^ 2 * s ≤ 4 * M ^ 2 + s := by nlinarith
    have b4 : 0 ≤ y 1 * (1 - y 1) := mul_nonneg h1.le (by linarith)
    have b5 : y 1 * (1 - y 1) ≤ 1 := by nlinarith
    rw [mul_assoc 16, abs_of_nonneg (by positivity)]
    calc 16 * (y 1 * (1 - y 1)) * _ ≤ 16 * 1 * (4 * M ^ 2 + s) := by gcongr
      _ = _ := by ring
  have n2 : |2 * (-8 * (1 - x) * y 1 * (4 * y 1 - 3))| ≤ 64 := by
    have b1 : (1 - x) * y 1 ≤ 1 := by nlinarith
    have b2 : 0 ≤ (1 - x) * y 1 := by positivity
    rw [show 2 * (-8 * (1 - x) * y 1 * (4 * y 1 - 3)) =
      -16 * ((1 - x) * y 1) * (4 * y 1 - 3) by ring, abs_mul, abs_mul, abs_of_nonneg b2]
    have b3 : |4 * y 1 - 3| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
    have b4 : |(-16 : ℝ)| = 16 := by norm_num
    rw [b4]
    calc 16 * ((1 - x) * y 1) * |4 * y 1 - 3| ≤ 16 * 1 * 3 := by gcongr
      _ ≤ 64 := by norm_num
  have hDD : (D ^ 2)⁻¹ ≤ (M ^ 2)⁻¹ * D⁻¹ := by
    rw [← mul_inv]
    exact inv_anti₀ (by positivity) (by rw [pow_two D]; gcongr)
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hx0), abs_of_pos h0]
  have key : |16 * y 1 * (1 - y 1) * (4 * M ^ 2 - (1 - x) * M ^ 2 + (1 - x) * y 1 ^ 2 * s) / D ^ 2 +
      2 * (-8 * (1 - x) * y 1 * (4 * y 1 - 3)) / D| ≤
      (16 * (4 * M ^ 2 + s) / M ^ 2 + 64) * D⁻¹ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos hDp, abs_of_pos (pow_pos hDp 2), add_mul]
    refine add_le_add ?_ ?_
    · rw [div_eq_mul_inv]
      calc _ ≤ 16 * (4 * M ^ 2 + s) * ((M ^ 2)⁻¹ * D⁻¹) :=
            mul_le_mul n1 hDD (by positivity) (by positivity)
        _ = _ := by ring
    · rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right n2 (by positivity)
  have hC : 0 ≤ 16 * (4 * M ^ 2 + s) / M ^ 2 + 64 := by positivity
  calc _ ≤ x⁻¹ * (1 * ((16 * (4 * M ^ 2 + s) / M ^ 2 + 64) * D⁻¹)) := by gcongr
    _ = (16 * (4 * M ^ 2 + s) / M ^ 2 + 64) * (x⁻¹ * D⁻¹) := by ring
    _ ≤ (16 * (4 * M ^ 2 + s) / M ^ 2 + 64) * ((√(M ^ 2 * u))⁻¹ * ((√x)⁻¹ * (√(y 2))⁻¹)) := by
      gcongr
    _ = _ := by ring

/-- **The integrand of the self-energy class of one flavour is integrable.** -/
theorem integrable_A (hM : 0 < M) (hu : 0 < u) (hs : 0 ≤ s) :
    Integrable (fun p : ℝ × (Fin 2 → ℝ) => p.1⁻¹ * ksDGA M u p.1 s (simplexPoint p.2))
      (seg.prod tri) := by
  have h := (Integrable.mul_prod (μ := seg) (ν := tri) sqrt_inv_int last_int).const_mul
    ((16 * (4 * M ^ 2 + s) / M ^ 2 + 64) * (√(M ^ 2 * u))⁻¹)
  refine h.mono' (measurable_A M u s).aestronglyMeasurable ?_
  rw [tri_eq, seg, Measure.prod_restrict,
    ae_restrict_iff' (measurableSet_Ioo.prod measurable_open)]
  refine Filter.Eventually.of_forall fun p hp => ?_
  obtain ⟨h0, h1, h2, h3⟩ := point_pos hp.2
  exact bound_A hM hu hs hp.1 h0 h1 h2 h3

/-! ### The vertex class -/

theorem measurable_B (M u s : ℝ) :
    Measurable fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      (1 - simplexPoint p.1 2)⁻¹ * ksDGB M u (simplexPoint p.1) s (simplexPoint p.2) := by
  have h : ∀ i, Measurable fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => simplexPoint p.2 i :=
    fun i => (measurable_point i).comp measurable_snd
  have h' : ∀ i, Measurable fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => simplexPoint p.1 i :=
    fun i => (measurable_point i).comp measurable_fst
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have g0 := h' 0
  have g1 := h' 1
  have g2 := h' 2
  unfold ksDGB ksDDB ksNEB ksNeB ksNh00 ksNh01 ksNh11 ksNSigB0 ksNSigB1
  fun_prop

/-- The outer denominator of the vertex class dominates its value at `s = 0`. -/
theorem denom_ge (hs : 0 ≤ s) {q y : Fin 3 → ℝ}
    (q0 : 0 < q 0) (q1 : 0 < q 1) (q2 : 0 < q 2) (q3 : q 0 + q 1 + q 2 = 1)
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : y 0 + y 1 + y 2 = 1) :
    (y 0 + y 1) * M ^ 2 + y 2 * (((1 - q 2) * M ^ 2 + q 2 * u) / (q 2 * (1 - q 2))) ≤
      ksDDB M u q s y := by
  have hq : 0 < 1 - q 2 := by linarith
  set b := q 1 / (1 - q 2) with hb
  have hb0 : 0 ≤ b := by positivity
  have h4 : b ^ 2 ≤ q 1 * (1 - q 1) / (q 2 * (1 - q 2)) := by
    rw [hb, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ q 1 * (1 - q 2) * (1 - q 1 - q 2) := by
      have : 0 < 1 - q 1 - q 2 := by linarith
      positivity
    nlinarith
  have h5 : (y 1 + b * y 2) ^ 2 ≤ y 1 + y 2 * b ^ 2 := by
    have e : y 1 + y 2 * b ^ 2 - (y 1 + b * y 2) ^ 2 =
        y 0 * y 1 + y 0 * y 2 * b ^ 2 + y 1 * y 2 * (1 - b) ^ 2 := by
      have : y 0 = 1 - y 1 - y 2 := by linarith
      rw [this]
      ring
    have : 0 ≤ y 0 * y 1 + y 0 * y 2 * b ^ 2 + y 1 * y 2 * (1 - b) ^ 2 := by positivity
    linarith
  have h6 : (y 1 + b * y 2) ^ 2 * s ≤
      (y 1 + y 2 * (q 1 * (1 - q 1) / (q 2 * (1 - q 2)))) * s := by
    gcongr
    exact h5.trans (by gcongr)
  have e : ksDDB M u q s y = (y 0 + y 1) * M ^ 2 +
      y 2 * (((1 - q 2) * M ^ 2 + q 2 * u) / (q 2 * (1 - q 2))) +
      ((y 1 + y 2 * (q 1 * (1 - q 1) / (q 2 * (1 - q 2)))) * s - (y 1 + b * y 2) ^ 2 * s) := by
    simp only [ksDDB, ksNEB, h3, div_one, ← hb]
    ring
  rw [e]
  linarith

theorem sigma_mem {q y : Fin 3 → ℝ}
    (q0 : 0 < q 0) (q1 : 0 < q 1) (q2 : 0 < q 2) (q3 : q 0 + q 1 + q 2 = 1)
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : y 0 + y 1 + y 2 = 1) :
    ksNSigB0 q y ∈ Icc (0 : ℝ) 1 ∧ ksNSigB1 q y ∈ Icc (0 : ℝ) 1 := by
  have hq : 0 < 1 - q 2 := by linarith
  have b0 : q 0 / (1 - q 2) ≤ 1 := (div_le_one hq).2 (by linarith)
  have b1 : q 1 / (1 - q 2) ≤ 1 := (div_le_one hq).2 (by linarith)
  have c0 : 0 ≤ q 0 / (1 - q 2) := by positivity
  have c1 : 0 ≤ q 1 / (1 - q 2) := by positivity
  have d1 : 0 < 1 - q 1 := by linarith
  simp only [ksNSigB0, ksNSigB1, h3, div_one]
  refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
  · calc y 1 + q 1 / (1 - q 2) * y 2 ≤ y 1 + 1 * y 2 := by gcongr
      _ ≤ 1 := by linarith
  · calc (1 - q 1) * y 0 + q 0 * y 1 + q 0 / (1 - q 2) * y 2 ≤ 1 * y 0 + 1 * y 1 + 1 * y 2 := by
          gcongr <;> linarith
      _ = 1 := by linarith

theorem moment_bounds {a b z : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (0 : ℝ) 1) (M : ℝ) :
    |ksNeB M a b| ≤ 128 * M ^ 2 ∧ |ksNh11 a| ≤ 32 ∧
      |ksNh00 b + 2 * z * ksNh01 a b + z ^ 2 * ksNh11 a| ≤ 128 := by
  obtain ⟨a0, a1⟩ := ha
  obtain ⟨b0, b1⟩ := hb
  obtain ⟨z0, z1⟩ := hz
  have hab : 0 ≤ a * b := by positivity
  have hab1 : a * b ≤ 1 := by nlinarith
  have hA : |a * (a - 1)| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hB : |b * (b - 1)| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hC : |2 * a * b - a - b| ≤ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have h11 : |ksNh11 a| ≤ 32 := by
    rw [ksNh11, mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    linarith
  have h00 : |ksNh00 b| ≤ 32 := by
    rw [ksNh00, mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    linarith
  have h01 : |ksNh01 a b| ≤ 32 := by
    rw [ksNh01, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith
  refine ⟨?_, h11, ?_⟩
  · have h : |a ^ 2 + 4 * a * b - 3 * a + b ^ 2 - 3 * b + 1| ≤ 8 :=
      abs_le.2 ⟨by nlinarith, by nlinarith⟩
    rw [ksNeB, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 16 * M ^ 2)]
    nlinarith [sq_nonneg M]
  · have hz2 : z ^ 2 ≤ 1 := pow_le_one₀ z0 z1
    have t1 : |2 * z * ksNh01 a b| ≤ 64 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc 2 * z * |ksNh01 a b| ≤ 2 * 1 * 32 := by gcongr
        _ = 64 := by norm_num
    have t2 : |z ^ 2 * ksNh11 a| ≤ 32 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc z ^ 2 * |ksNh11 a| ≤ 1 * 32 := by gcongr
        _ = 32 := by norm_num
    calc _ ≤ |ksNh00 b| + |2 * z * ksNh01 a b| + |z ^ 2 * ksNh11 a| := abs_add_three _ _ _
      _ ≤ 128 := by linarith

theorem bound_B (hM : 0 < M) (hu : 0 < u) (hs : 0 ≤ s) {q y : Fin 3 → ℝ}
    (q0 : 0 < q 0) (q1 : 0 < q 1) (q2 : 0 < q 2) (q3 : q 0 + q 1 + q 2 = 1)
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : y 0 + y 1 + y 2 = 1) :
    |(1 - q 2)⁻¹ * ksDGB M u q s y| ≤
      ((min (M ^ 2) u)⁻¹ * (128 + 64) + (M ^ 2)⁻¹ * 16) * ((√(q 0))⁻¹ * (√(q 1))⁻¹) := by
  have hM2 : 0 < M ^ 2 := by positivity
  have hq : 0 < 1 - q 2 := by linarith
  have hτ : 0 < q 2 * (1 - q 2) := by positivity
  set m := min (M ^ 2) u with hm
  have hm0 : 0 < m := lt_min hM2 hu
  obtain ⟨hs0, hs1⟩ := sigma_mem q0 q1 q2 q3 h0 h1 h2 h3
  obtain ⟨ne, n11, nh⟩ := moment_bounds hs0 hs1 (z := q 2) ⟨q2.le, by linarith⟩ M
  have hD := denom_ge (M := M) (u := u) hs q0 q1 q2 q3 h0 h1 h2 h3
  simp only [ksDGB, h3, one_pow, inv_one, one_mul, mul_one]
  set D := ksDDB M u q s y
  set e := ksNeB M (ksNSigB0 q y) (ksNSigB1 q y)
  set h := ksNh00 (ksNSigB1 q y) + 2 * q 2 * ksNh01 (ksNSigB0 q y) (ksNSigB1 q y) +
    q 2 ^ 2 * ksNh11 (ksNSigB0 q y)
  set g := ksNh11 (ksNSigB0 q y)
  have hD1 : M ^ 2 ≤ D := by
    refine le_trans ?_ hD
    have : M ^ 2 ≤ ((1 - q 2) * M ^ 2 + q 2 * u) / (q 2 * (1 - q 2)) := by
      rw [le_div_iff₀ hτ]
      have : 0 ≤ (1 - q 2) * M ^ 2 * (1 - q 2) := by positivity
      nlinarith [mul_pos q2 hu]
    calc M ^ 2 = (y 0 + y 1) * M ^ 2 + y 2 * M ^ 2 := by rw [← add_mul, h3, one_mul]
      _ ≤ _ := by gcongr
  have hD2 : y 2 * (q 2 * (1 - q 2))⁻¹ * m ≤ D := by
    refine le_trans ?_ hD
    have : m ≤ (1 - q 2) * M ^ 2 + q 2 * u := by
      calc m = (1 - q 2) * m + q 2 * m := by ring
        _ ≤ _ := by
          gcongr
          · exact min_le_left _ _
          · exact min_le_right _ _
    have h4 : 0 ≤ (y 0 + y 1) * M ^ 2 := by positivity
    calc y 2 * (q 2 * (1 - q 2))⁻¹ * m ≤ y 2 * (q 2 * (1 - q 2))⁻¹ *
          ((1 - q 2) * M ^ 2 + q 2 * u) := by gcongr
      _ = y 2 * (((1 - q 2) * M ^ 2 + q 2 * u) / (q 2 * (1 - q 2))) := by ring
      _ ≤ _ := by linarith
  have hDp : 0 < D := hM2.trans_le hD1
  set r := y 2 * (q 2 * (1 - q 2))⁻¹ with hr
  have hr0 : 0 ≤ r := by positivity
  have hrD : r / D ≤ m⁻¹ := by
    rw [div_le_iff₀ hDp, ← div_eq_inv_mul, le_div_iff₀ hm0]
    exact hD2
  have he : |e / D| ≤ 128 := by
    rw [abs_div, abs_of_pos hDp, div_le_iff₀ hDp]
    nlinarith
  have t1 : |r * (e / D ^ 2 + h / (2 * D))| ≤ m⁻¹ * (128 + 64) := by
    have : r * (e / D ^ 2 + h / (2 * D)) = r / D * (e / D + h / 2) := by
      field_simp
    rw [this, abs_mul, abs_of_nonneg (by positivity)]
    have : |e / D + h / 2| ≤ 128 + 64 := by
      refine (abs_add_le _ _).trans (add_le_add he ?_)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    gcongr
  have t2 : |g / (2 * D)| ≤ (M ^ 2)⁻¹ * 16 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * D), div_le_iff₀ (by positivity)]
    calc |g| ≤ (M ^ 2)⁻¹ * 16 * (2 * M ^ 2) := by field_simp; linarith
      _ ≤ _ := by gcongr
  have hw : (1 - q 2)⁻¹ ≤ (√(q 0))⁻¹ * (√(q 1))⁻¹ := by
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [sq_nonneg (√(q 0) - √(q 1)), Real.sq_sqrt q0.le, Real.sq_sqrt q1.le,
      Real.sqrt_nonneg (q 0), Real.sqrt_nonneg (q 1)]
  rw [abs_mul, abs_of_pos (inv_pos.2 hq), mul_comm (_ + _)]
  exact mul_le_mul hw ((abs_add_le _ _).trans (add_le_add t1 t2)) (abs_nonneg _) (by positivity)

/-- **The integrand of the vertex class of one flavour is integrable.** -/
theorem integrable_B (hM : 0 < M) (hu : 0 < u) (hs : 0 ≤ s) :
    Integrable (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      (1 - simplexPoint p.1 2)⁻¹ * ksDGB M u (simplexPoint p.1) s (simplexPoint p.2))
      (tri.prod tri) := by
  have : IsFiniteMeasure tri :=
    ⟨by simpa using (QED.Integration.Feynman.isCompact_simplexSet 2).measure_lt_top⟩
  have h := (Integrable.mul_prod (μ := tri) (ν := tri) edge_int
    (integrable_const (1 : ℝ))).const_mul
    ((min (M ^ 2) u)⁻¹ * (128 + 64) + (M ^ 2)⁻¹ * 16)
  refine h.mono' (measurable_B M u s).aestronglyMeasurable ?_
  rw [tri_eq, Measure.prod_restrict, ae_restrict_iff' (measurable_open.prod measurable_open)]
  refine Filter.Eventually.of_forall fun p hp => ?_
  obtain ⟨q0, q1, q2, q3⟩ := point_pos hp.1
  obtain ⟨h0, h1, h2, h3⟩ := point_pos hp.2
  rw [Real.norm_eq_abs, mul_one]
  exact bound_B hM hu hs q0 q1 q2 q3 h0 h1 h2 h3

/-! ### The nested integrals of one flavour -/

/-- The nested integral of the self-energy class for one mass. -/
def nestA (M u s : ℝ) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, x⁻¹ * ∫ y in simplexSet 2, ksDGA M u x s (simplexPoint y)

/-- The nested integral of the vertex class for one mass. -/
def nestB (M u s : ℝ) : ℝ :=
  ∫ q in simplexSet 2, (1 - simplexPoint q 2)⁻¹ * ∫ y in simplexSet 2,
    ksDGB M u (simplexPoint q) s (simplexPoint y)

theorem ksDNestA_eq_sum {F : Type} [Fintype F] (Φ : Lepton.Flavors F) (hM : ∀ f, 0 < Φ.mass f)
    (hu : 0 < u) (hs : 0 ≤ s) :
    ksDNestA Φ u s = ∑ f, Φ.coeff f * nestA (Φ.mass f) u s :=
  nested_sum (μ := seg) (ν := tri) (fun x => x⁻¹) Φ.coeff
    (fun f x y => ksDGA (Φ.mass f) u x s (simplexPoint y)) fun f => integrable_A (hM f) hu hs

theorem ksDNestB_eq_sum {F : Type} [Fintype F] (Φ : Lepton.Flavors F) (hM : ∀ f, 0 < Φ.mass f)
    (hu : 0 < u) (hs : 0 ≤ s) :
    ksDNestB Φ u s = ∑ f, Φ.coeff f * nestB (Φ.mass f) u s :=
  nested_sum (μ := tri) (ν := tri) (fun q => (1 - simplexPoint q 2)⁻¹) Φ.coeff
    (fun f q y => ksDGB (Φ.mass f) u (simplexPoint q) s (simplexPoint y))
    fun f => integrable_B (hM f) hu hs

/-- `unitClasses` in terms of the nested integrals at mass `1`. -/
theorem unitClasses_eq (hs : 0 ≤ s) (hu : 0 < u) :
    unitClasses s u =
      (2 * (nestA 1 u s - nestA 1 u 0) + (nestB 1 u s - nestB 1 u 0)) / 16 := by
  have hA : unitNestA s u = nestA 1 u s - nestA 1 u 0 :=
    nested_sub (μ := seg) (ν := tri) (fun x => x⁻¹)
      (fun x y => ksDGA 1 u x s (simplexPoint y)) (fun x y => ksDGA 1 u x 0 (simplexPoint y))
      (integrable_A one_pos hu hs) (integrable_A one_pos hu le_rfl)
  have hB : unitNestB s u = nestB 1 u s - nestB 1 u 0 :=
    nested_sub (μ := tri) (ν := tri) (fun q => (1 - simplexPoint q 2)⁻¹)
      (fun q y => ksDGB 1 u (simplexPoint q) s (simplexPoint y))
      (fun q y => ksDGB 1 u (simplexPoint q) 0 (simplexPoint y))
      (integrable_B one_pos hu hs) (integrable_B one_pos hu le_rfl)
  rw [unitClasses, hA, hB]

/-! ### Scaling -/

theorem scale_num {M D₁ D : ℝ} (hM : M ≠ 0) (hD : D = M ^ 2 * D₁)
    (i N₁ N₂ : ℝ) :
    i * (M ^ 2 * N₁) / D ^ 2 + N₂ / D = (i * N₁ / D₁ ^ 2 + N₂ / D₁) / M ^ 2 := by
  rcases eq_or_ne D₁ 0 with h | h
  · simp [hD, h]
  · rw [hD]
    field_simp

theorem ksDGA_scale (hM : M ≠ 0) (u x s : ℝ) (y : Fin 3 → ℝ) :
    ksDGA M u x s y = ksDGA 1 (u / M ^ 2) x (s / M ^ 2) y / M ^ 2 := by
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  have hu : u = M ^ 2 * (u / M ^ 2) := by field_simp
  have hs : s = M ^ 2 * (s / M ^ 2) := by field_simp
  generalize u / M ^ 2 = u' at hu
  generalize s / M ^ 2 = s' at hs
  subst hu hs
  have h := scale_num (M := M) hM (D₁ := y 1 * (y 0 + y 2) * s' / (y 0 + y 1 + y 2) +
      (y 0 + y 1) * 1 ^ 2 + y 2 * (1 ^ 2 / (1 - x) + u' / x))
    (D := y 1 * (y 0 + y 2) * (M ^ 2 * s') / (y 0 + y 1 + y 2) + (y 0 + y 1) * M ^ 2 +
        y 2 * (M ^ 2 / (1 - x) + M ^ 2 * u' / x)) (by ring)
    ((y 0 + y 1 + y 2) ^ 2)⁻¹ (16 * (y 1 / (y 0 + y 1 + y 2)) * (1 - y 1 / (y 0 + y 1 + y 2)) *
        (4 * 1 ^ 2 - (1 - x) * 1 ^ 2 + (1 - x) * (y 1 / (y 0 + y 1 + y 2)) ^ 2 * s'))
    (2 * ((y 0 + y 1 + y 2) ^ 3)⁻¹ *
        (-8 * (1 - x) * (y 1 / (y 0 + y 1 + y 2)) * (4 * (y 1 / (y 0 + y 1 + y 2)) - 3)))
  simp only [ksDGA]
  refine (congrArg (y 0 * ·) (Eq.trans ?_ h)).trans (mul_div_assoc _ _ _).symm
  congr 3
  ring

theorem ksDDB_scale (hM : M ≠ 0) (u : ℝ) (q : Fin 3 → ℝ) (s : ℝ) (y : Fin 3 → ℝ) :
    ksDDB M u q s y = M ^ 2 * ksDDB 1 (u / M ^ 2) q (s / M ^ 2) y := by
  have hu : u = M ^ 2 * (u / M ^ 2) := by field_simp
  have hs : s = M ^ 2 * (s / M ^ 2) := by field_simp
  generalize u / M ^ 2 = u' at hu
  generalize s / M ^ 2 = s' at hs
  subst hu hs
  simp only [ksDDB, ksNEB]
  ring

theorem ksDGB_scale (hM : M ≠ 0) (u : ℝ) (q : Fin 3 → ℝ) (s : ℝ) (y : Fin 3 → ℝ) :
    ksDGB M u q s y = ksDGB 1 (u / M ^ 2) q (s / M ^ 2) y / M ^ 2 := by
  simp only [ksDGB, ksDDB_scale hM u q s y, ksNeB]
  set D := ksDDB 1 (u / M ^ 2) q (s / M ^ 2) y
  rcases eq_or_ne D 0 with h | h
  · simp [h]
  · generalize ksNh00 (ksNSigB1 q y) + 2 * q 2 * ksNh01 (ksNSigB0 q y) (ksNSigB1 q y) +
      q 2 ^ 2 * ksNh11 (ksNSigB0 q y) = a
    generalize ksNh11 (ksNSigB0 q y) = b
    generalize (q 2 * (1 - q 2))⁻¹ = c
    rcases eq_or_ne (y 0 + y 1 + y 2) 0 with h' | h'
    · simp [h']
    · field_simp

theorem nestA_scale (hM : M ≠ 0) (u s : ℝ) :
    nestA M u s = nestA 1 (u / M ^ 2) (s / M ^ 2) / M ^ 2 := by
  simp only [nestA, ksDGA_scale hM u _ s, integral_div, ← mul_div_assoc]

theorem nestB_scale (hM : M ≠ 0) (u s : ℝ) :
    nestB M u s = nestB 1 (u / M ^ 2) (s / M ^ 2) / M ^ 2 := by
  simp only [nestB, ksDGB_scale hM u _ s, integral_div, ← mul_div_assoc]

end

end QED.FourLoop.DressedLoop.Flavour

end
