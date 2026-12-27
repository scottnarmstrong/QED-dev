/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemDom
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The basic majorants with a slowly growing weight

The basic majorants of the light-by-light integrand stay integrable after multiplication by
`grow δ Q₁ Q₂ = (1 + Q₁² + Q₂²)^δ` with `0 ≤ δ ≤ 1/8`. At a point `(x, y)` of the triangle the
weight costs a factor `(x y (1 - x - y))^(-2δ)`, which the integral over the triangle tolerates.

* `integrableOn_coreGrow`: the integrable majorant;
* `HasCore.exists_grow`: a function with two basic majorants (`HasCore`) has an integrable majorant
  also with the weight.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace QED.TotalProof.Lbl

/-- The weight `(1 + Q₁² + Q₂²)^δ`. -/
noncomputable def grow (δ Q₁ Q₂ : ℝ) : ℝ := (1 + Q₁ ^ 2 + Q₂ ^ 2) ^ δ

/-- The product `x y (1 - x - y)`. -/
def cube (p : ℝ × ℝ) : ℝ := p.1 * p.2 * (1 - p.1 - p.2)

theorem cube_pos {p : ℝ × ℝ} (hp : p ∈ feynTri) : 0 < cube p := by
  obtain ⟨h1, h2, h3⟩ := hp
  have : 0 < 1 - p.1 - p.2 := by linarith
  unfold cube
  positivity

theorem cube_le_one {p : ℝ × ℝ} (hp : p ∈ feynTri) : cube p ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := hp
  exact floor_one p.1 p.2 h1 h2 (by linarith)

theorem one_le_grow {δ : ℝ} (hδ : 0 ≤ δ) (Q₁ Q₂ : ℝ) : 1 ≤ grow δ Q₁ Q₂ :=
  Real.one_le_rpow (by nlinarith [sq_nonneg Q₁, sq_nonneg Q₂]) hδ

/-! ### One-dimensional integrals -/

/-- The integral of `(1 + x²)^(δ - 1)`. -/
noncomputable def growInt (δ : ℝ) : ℝ := ∫ x : ℝ, (1 + x ^ 2) ^ (δ - 1)

theorem integrable_damp {δ : ℝ} (hδ : δ ≤ 1 / 8) :
    Integrable fun x : ℝ => (1 + x ^ 2) ^ (δ - 1) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2 * (1 - δ))
    (by simp; linarith)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, sq_abs]
  congr 1
  ring

theorem lintegral_damp {δ : ℝ} (hδ : δ ≤ 1 / 8) {a : ℝ} (ha : 0 < a) :
    ∫⁻ x : ℝ, ENNReal.ofReal ((1 + a * x ^ 2) ^ (δ - 1)) = ENNReal.ofReal (growInt δ / √a) := by
  have hs : 0 < √a := Real.sqrt_pos.2 ha
  have e : ∀ x : ℝ, (1 + a * x ^ 2) ^ (δ - 1) = (1 + (√a * x) ^ 2) ^ (δ - 1) := fun x => by
    rw [mul_pow, Real.sq_sqrt ha.le]
  have hi : Integrable fun x : ℝ => (1 + (√a * x) ^ 2) ^ (δ - 1) :=
    (integrable_damp hδ).comp_mul_left' hs.ne'
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => by positivity),
    Measure.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2) ^ (δ - 1)),
    abs_of_pos (inv_pos.2 hs), smul_eq_mul, growInt]
  congr 1
  ring

theorem growInt_nonneg (δ : ℝ) : 0 ≤ growInt δ := integral_nonneg fun x => by positivity

theorem IsForm.lintegral_damp_le {V : ℝ → ℝ → ℝ} (hV : IsForm V) {δ : ℝ} (hδ : δ ≤ 1 / 8) {b : ℝ}
    (hb : 0 < b) (Q₁ : ℝ) :
    ∫⁻ Q₂ in Ioi (0 : ℝ), ENNReal.ofReal ((1 + b * V Q₁ Q₂ ^ 2) ^ (δ - 1)) ≤
      ENNReal.ofReal (growInt δ / √b) := by
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rcases hV with rfl | rfl
  · exact (lintegral_damp hδ hb).le
  · rw [← lintegral_damp hδ hb]
    exact (lintegral_sub_left_eq_self
      (fun x => ENNReal.ofReal ((1 + b * x ^ 2) ^ (δ - 1))) Q₁).le

/-! ### The weight on the triangle -/

/-- The integral over the triangle of the products of two values of one function. -/
theorem lintegral_pairs_le {F : ℝ → ℝ≥0∞} (hFm : Measurable F) :
    ∫⁻ p : ℝ × ℝ, (F p.1 * F p.2 + F p.1 * F (1 - p.1 - p.2) + F p.2 * F (1 - p.1 - p.2)) =
      (∫⁻ x, F x) * (∫⁻ x, F x) + (∫⁻ x, F x) * (∫⁻ x, F x) + (∫⁻ x, F x) * (∫⁻ x, F x) := by
  have hsub : ∀ d c : ℝ, ∫⁻ y, F d * F (c - y) = F d * ∫⁻ x, F x := fun d c => by
    rw [lintegral_const_mul _ (by fun_prop), lintegral_sub_left_eq_self F c]
  rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop)]
  congr 1
  · congr 1
    · rw [Measure.volume_eq_prod, lintegral_prod_mul hFm.aemeasurable hFm.aemeasurable]
    · rw [Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
      simp only [hsub]
      rw [lintegral_mul_const _ hFm]
  · rw [Measure.volume_eq_prod, lintegral_prod_symm _ (by fun_prop)]
    have : ∀ y x : ℝ, F y * F (1 - x - y) = F y * F (1 - y - x) := fun y x => by
      congr 2; ring
    simp only [this, hsub]
    rw [lintegral_mul_const _ hFm]

/-- On the triangle the largest of `x`, `y`, `1 - x - y` is at least `1/3`. -/
private theorem triple_le {f : ℝ → ℝ} (hf0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ f x)
    (hf : ∀ x ∈ Ioo (0 : ℝ) 1, 1 / 3 ≤ x → f x ≤ 3) {x y z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1) (h : x + y + z = 1) :
    f x * f y * f z ≤ 3 * (f x * f y + f x * f z + f y * f z) := by
  have x0 := hf0 x hx
  have y0 := hf0 y hy
  have z0 := hf0 z hz
  have p1 := mul_nonneg x0 y0
  have p2 := mul_nonneg x0 z0
  have p3 := mul_nonneg y0 z0
  by_cases h1 : 1 / 3 ≤ x
  · have := mul_le_mul_of_nonneg_right (hf x hx h1) p3
    linarith
  by_cases h2 : 1 / 3 ≤ y
  · have := mul_le_mul_of_nonneg_right (hf y hy h2) p2
    linarith
  have := mul_le_mul_of_nonneg_right (hf z hz (by linarith)) p1
  linarith

/-- The weight of the triangle, multiplied by `cube^(-2δ)`. -/
noncomputable def growTri (δ : ℝ) (p : ℝ × ℝ) : ℝ := cube p ^ (-(2 * δ)) * triWeight p

theorem lintegral_growTri_lt_top {δ : ℝ} (h0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) :
    ∫⁻ p in feynTri, ENNReal.ofReal (growTri δ p) < ⊤ := by
  let r : ℝ := -(1 / 2 + 2 * δ)
  let f : ℝ → ℝ := fun x => x ^ r
  have hr1 : -1 < r := by simp only [r]; linarith
  have hr0 : r ≤ 0 := by simp only [r]; linarith
  have hi : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (f x) < ⊤ := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := r) hr1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
    exact (h.mono_set Ioo_subset_Ioc_self).lintegral_lt_top
  let F : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) 1).indicator fun x => ENNReal.ofReal (f x)
  have hFm : Measurable F := by
    refine Measurable.indicator ?_ measurableSet_Ioo
    fun_prop
  have hFi : ∫⁻ x, F x = ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (f x) :=
    lintegral_indicator measurableSet_Ioo _
  have f0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ f x := fun x hx => Real.rpow_nonneg hx.1.le _
  have f3 : ∀ x ∈ Ioo (0 : ℝ) 1, 1 / 3 ≤ x → f x ≤ 3 := fun x hx h => by
    have h1 : f x ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hr1.le
    rw [Real.rpow_neg_one] at h1
    have h2 : x⁻¹ ≤ 3 := by
      rw [inv_le_comm₀ hx.1 (by norm_num)]
      linarith
    exact h1.trans h2
  -- one product of three powers, for each of the three terms of the weight
  have key : ∀ x y z : ℝ, x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1 → z ∈ Ioo (0 : ℝ) 1 →
      (x * y * z) ^ (-(2 * δ)) * ((√x)⁻¹ * (√y)⁻¹) ≤ f x * f y * f z := by
    intro x y z hx hy hz
    have e : ∀ u ∈ Ioo (0 : ℝ) 1, u ^ (-(2 * δ)) * (√u)⁻¹ = f u := fun u hu => by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hu.1.le, ← Real.rpow_add hu.1]
      simp only [f, r]
      congr 1
      ring
    have e3 : z ^ (-(2 * δ)) ≤ f z :=
      Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2.le (by simp only [r]; linarith)
    rw [Real.mul_rpow (mul_pos hx.1 hy.1).le hz.1.le, Real.mul_rpow hx.1.le hy.1.le]
    calc _ = x ^ (-(2 * δ)) * (√x)⁻¹ * (y ^ (-(2 * δ)) * (√y)⁻¹) * z ^ (-(2 * δ)) := by ring
      _ = f x * f y * z ^ (-(2 * δ)) := by rw [e x hx, e y hy]
      _ ≤ _ := mul_le_mul_of_nonneg_left e3 (mul_nonneg (f0 x hx) (f0 y hy))
  have hb : ∀ p : ℝ × ℝ, feynTri.indicator (fun p => ENNReal.ofReal (growTri δ p)) p ≤
      ENNReal.ofReal 9 *
        (F p.1 * F p.2 + F p.1 * F (1 - p.1 - p.2) + F p.2 * F (1 - p.1 - p.2)) := by
    intro p
    by_cases hp : p ∈ feynTri
    · rw [indicator_of_mem hp]
      obtain ⟨h1, h2, h3⟩ := hp
      have m1 : p.1 ∈ Ioo (0 : ℝ) 1 := ⟨h1, by linarith⟩
      have m2 : p.2 ∈ Ioo (0 : ℝ) 1 := ⟨h2, by linarith⟩
      have m3 : 1 - p.1 - p.2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have n1 := f0 _ m1
      have n2 := f0 _ m2
      have n3 := f0 _ m3
      simp only [F, indicator_of_mem m1, indicator_of_mem m2, indicator_of_mem m3]
      rw [← ENNReal.ofReal_mul n1, ← ENNReal.ofReal_mul n1, ← ENNReal.ofReal_mul n2,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have k1 := key _ _ _ m1 m2 m3
      have k2 := key _ _ _ m1 m3 m2
      have k3 := key _ _ _ m2 m3 m1
      have t := triple_le f0 f3 m1 m2 m3 (by ring)
      have c2 : p.1 * (1 - p.1 - p.2) * p.2 = cube p := by unfold cube; ring
      have c3 : p.2 * (1 - p.1 - p.2) * p.1 = cube p := by unfold cube; ring
      rw [c2] at k2
      rw [c3] at k3
      change cube p ^ (-(2 * δ)) * _ ≤ _ at k1
      unfold growTri triWeight
      rw [mul_add, mul_add]
      nlinarith
    · rw [indicator_of_notMem hp]
      exact zero_le
  calc ∫⁻ p in feynTri, ENNReal.ofReal (growTri δ p)
      = ∫⁻ p, feynTri.indicator (fun p => ENNReal.ofReal (growTri δ p)) p :=
        (lintegral_indicator measurableSet_feynTri _).symm
    _ ≤ _ := lintegral_mono hb
    _ < ⊤ := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_pairs_le hFm, hFi]
        have := ENNReal.mul_lt_top hi hi
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨this, this⟩, this⟩)

/-! ### The basic majorant with the weight -/

/-- The majorant of a basic majorant times the weight. -/
noncomputable def coreGrow (δ : ℝ) (V : ℝ → ℝ → ℝ) (n a b : ℝ × ℝ → ℝ)
    (q : (ℝ × ℝ × ℝ) × ℝ × ℝ) : ℝ :=
  (√(1 - q.1.2.2 ^ 2))⁻¹ * (cube q.2 ^ (-(2 * δ)) * n q.2 *
    ((1 + a q.2 * q.1.1 ^ 2) ^ (δ - 1) * (1 + b q.2 * V q.1.1 q.1.2.1 ^ 2) ^ (δ - 1)))

/-- The integral over the momenta at a fixed point of the triangle. -/
private theorem coreGrow_inner {δ : ℝ} (hδ : δ ≤ 1 / 8) {V : ℝ → ℝ → ℝ} (hV : IsForm V)
    {n a b : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ feynTri) (n0 : 0 ≤ n p) (a0 : 0 < a p) (b0 : 0 < b p)
    {C : ℝ} (hC : n p ≤ C * (√(a p) * √(b p) * triWeight p)) :
    ∫⁻ q in domain, ENNReal.ofReal (coreGrow δ V n a b (q, p)) ≤
      ENNReal.ofReal (C * growInt δ ^ 2) * ENNReal.ofReal (growTri δ p) * angleInt := by
  have hc0 := cube_pos hp
  have hmV : Measurable fun q : ℝ × ℝ =>
      ENNReal.ofReal ((1 + b p * V q.1 q.2 ^ 2) ^ (δ - 1)) := by
    have := hV.measurable
    fun_prop
  have m0 : 0 ≤ cube p ^ (-(2 * δ)) * n p := by positivity
  have e : ∀ q : ℝ × ℝ × ℝ, ENNReal.ofReal (coreGrow δ V n a b (q, p)) =
      (ENNReal.ofReal (cube p ^ (-(2 * δ)) * n p) *
          ENNReal.ofReal ((1 + a p * q.1 ^ 2) ^ (δ - 1))) *
        (ENNReal.ofReal ((1 + b p * V q.1 q.2.1 ^ 2) ^ (δ - 1)) *
          ENNReal.ofReal (√(1 - q.2.2 ^ 2))⁻¹) := by
    intro q
    rw [← ENNReal.ofReal_mul m0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold coreGrow
    ring
  simp only [e]
  refine (lintegral_domain_mul (f := fun x => ENNReal.ofReal (cube p ^ (-(2 * δ)) * n p) *
      ENNReal.ofReal ((1 + a p * x ^ 2) ^ (δ - 1)))
    (g := fun q => ENNReal.ofReal ((1 + b p * V q.1 q.2 ^ 2) ^ (δ - 1)))
    (h := fun t => ENNReal.ofReal (√(1 - t ^ 2))⁻¹)
    (by fun_prop) hmV (by fun_prop) (hV.lintegral_damp_le hδ b0)).trans ?_
  rw [lintegral_const_mul _ (by fun_prop)]
  have h3 : ∫⁻ Q₁ in Ioi (0 : ℝ), ENNReal.ofReal ((1 + a p * Q₁ ^ 2) ^ (δ - 1)) ≤
      ENNReal.ofReal (growInt δ / √(a p)) :=
    (setLIntegral_le_lintegral _ _).trans (lintegral_damp hδ a0).le
  have sa := Real.sqrt_pos.2 a0
  have sb := Real.sqrt_pos.2 b0
  have w0 : 0 ≤ triWeight p := by unfold triWeight; positivity
  have g0 : 0 ≤ growTri δ p := by unfold growTri; positivity
  have i0 := growInt_nonneg δ
  calc _ ≤ ENNReal.ofReal (cube p ^ (-(2 * δ)) * n p) * ENNReal.ofReal (growInt δ / √(a p)) *
        (ENNReal.ofReal (growInt δ / √(b p)) * angleInt) := by gcongr; exact le_rfl
    _ = ENNReal.ofReal (cube p ^ (-(2 * δ)) * n p * (growInt δ / √(a p)) *
          (growInt δ / √(b p))) * angleInt := by
        rw [ENNReal.ofReal_mul (mul_nonneg m0 (by positivity)),
          ENNReal.ofReal_mul (q := growInt δ / √(a p)) m0]
        ring
    _ ≤ ENNReal.ofReal (C * growInt δ ^ 2 * growTri δ p) * angleInt := by
        gcongr ENNReal.ofReal ?_ * _
        calc _ = cube p ^ (-(2 * δ)) * (n p * (growInt δ ^ 2 / (√(a p) * √(b p)))) := by field_simp
          _ ≤ cube p ^ (-(2 * δ)) * (C * (√(a p) * √(b p) * triWeight p) *
              (growInt δ ^ 2 / (√(a p) * √(b p)))) := by gcongr
          _ = _ := by unfold growTri; field_simp
    _ = _ := by rw [ENNReal.ofReal_mul' g0]

theorem measurable_cube : Measurable cube := by unfold cube; fun_prop

theorem integrableOn_coreGrow {δ : ℝ} (h0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) {V : ℝ → ℝ → ℝ}
    (hV : IsForm V) {n a b : ℝ × ℝ → ℝ} {C : ℝ} (h : Admissible n a b C) :
    IntegrableOn (coreGrow δ V n a b) (domain ×ˢ feynTri) := by
  obtain ⟨⟨hn, ha, hb⟩, hC, h⟩ := h
  have h' := fun p (hp : p ∈ feynTri) =>
    h p.1 p.2 hp.1 hp.2.1 (by have := hp.2.2; linarith)
  have hmc := measurable_cube
  have hm : Measurable (coreGrow δ V n a b) := by
    have h1 : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => V q.1.1 q.1.2.1 :=
      hV.measurable.comp
        (by fun_prop : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => (q.1.1, q.1.2.1))
    have h2 : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => cube q.2 := hmc.comp measurable_snd
    have h3 : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => n q.2 := hn.comp measurable_snd
    have h4 : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => a q.2 := ha.comp measurable_snd
    have h5 : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => b q.2 := hb.comp measurable_snd
    unfold coreGrow
    exact (by fun_prop : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => (√(1 - q.1.2.2 ^ 2))⁻¹).mul
      (((h2.pow_const _).mul h3).mul
        (((measurable_const.add (h4.mul (by fun_prop))).pow_const _).mul
        ((measurable_const.add (h5.mul (h1.pow_const 2))).pow_const _)))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hnn : ∀ᵐ q ∂(volume.restrict (domain ×ˢ feynTri)), 0 ≤ coreGrow δ V n a b q := by
    refine ae_restrict_of_forall_mem
      (measurableSet_domain.prod measurableSet_feynTri) fun q hq => ?_
    have hc := cube_pos hq.2
    obtain ⟨n0, a0, b0, -⟩ := h' q.2 hq.2
    unfold coreGrow
    positivity
  rw [hasFiniteIntegral_iff_ofReal hnn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable]
  refine (setLIntegral_mono' measurableSet_feynTri fun p hp =>
    coreGrow_inner hδ hV hp (h' p hp).1 (h' p hp).2.1 (h' p hp).2.2.1 (C := C)
      (le_triWeight hp hC (h' p hp).2.1.le (h' p hp).2.2.1.le (h' p hp).2.2.2)).trans_lt ?_
  have hwm : Measurable fun p => ENNReal.ofReal (growTri δ p) := by
    unfold growTri triWeight; fun_prop
  rw [lintegral_mul_const _ (hwm.const_mul _), lintegral_const_mul _ hwm]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lintegral_growTri_lt_top h0 hδ)) lintegral_inv_sqrt_one_sub_sq_lt_top

/-- The weight is absorbed by the two factors of a basic majorant. -/
theorem grow_mul_core_le {δ : ℝ} (h0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) {V : ℝ → ℝ → ℝ} (hV : IsForm V)
    {e a b Q₁ Q₂ : ℝ} (he : 0 < e) (he1 : e ≤ 1) (ha : e ≤ a) (hb : e ≤ b) :
    grow δ Q₁ Q₂ * ((1 + a * Q₁ ^ 2)⁻¹ * (1 + b * V Q₁ Q₂ ^ 2)⁻¹) ≤
      3 * (e ^ (-(2 * δ)) * ((1 + a * Q₁ ^ 2) ^ (δ - 1) * (1 + b * V Q₁ Q₂ ^ 2) ^ (δ - 1))) := by
  have a0 := he.trans_le ha
  have b0 := he.trans_le hb
  have hS : 1 + Q₁ ^ 2 + Q₂ ^ 2 ≤ 3 * ((1 + Q₁ ^ 2) * (1 + V Q₁ Q₂ ^ 2)) := by
    rcases hV with rfl | rfl
    · nlinarith [mul_nonneg (sq_nonneg Q₁) (sq_nonneg Q₂)]
    · have := sum_sq_le_third Q₁ Q₂
      nlinarith [mul_nonneg (sq_nonneg Q₁) (sq_nonneg (Q₁ - Q₂))]
  generalize V Q₁ Q₂ = v at *
  have k : ∀ c u : ℝ, e ≤ c → 1 + u ^ 2 ≤ e⁻¹ * (1 + c * u ^ 2) := fun c u hc => by
    rw [inv_mul_eq_div, le_div_iff₀ he]
    nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg u)]
  have A0 : 0 < 1 + a * Q₁ ^ 2 := by positivity
  have B0 : 0 < 1 + b * v ^ 2 := by positivity
  have k1 := k a Q₁ ha
  have k2 := k b v hb
  have hM : 1 + Q₁ ^ 2 + Q₂ ^ 2 ≤ 3 * (e ^ (-2 : ℝ) * ((1 + a * Q₁ ^ 2) * (1 + b * v ^ 2))) := by
    refine hS.trans ?_
    have e2 : e ^ (-2 : ℝ) = e⁻¹ * e⁻¹ := by
      rw [Real.rpow_neg he.le, ← mul_inv, ← sq]
      norm_num
    rw [e2]
    calc _ ≤ 3 * (e⁻¹ * (1 + a * Q₁ ^ 2) * (e⁻¹ * (1 + b * v ^ 2))) := by gcongr
      _ = _ := by ring
  have hG : grow δ Q₁ Q₂ ≤
      3 * (e ^ (-(2 * δ)) * ((1 + a * Q₁ ^ 2) ^ δ * (1 + b * v ^ 2) ^ δ)) := by
    refine (Real.rpow_le_rpow (by positivity) hM h0).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow A0.le B0.le, ← Real.rpow_mul he.le, show (-2 : ℝ) * δ = -(2 * δ) by ring]
    gcongr
    calc (3 : ℝ) ^ δ ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 3 := Real.rpow_one 3
  rw [Real.rpow_sub_one A0.ne', Real.rpow_sub_one B0.ne']
  calc _ ≤ 3 * (e ^ (-(2 * δ)) * ((1 + a * Q₁ ^ 2) ^ δ * (1 + b * v ^ 2) ^ δ)) *
        ((1 + a * Q₁ ^ 2)⁻¹ * (1 + b * v ^ 2)⁻¹) := by gcongr
    _ = _ := by ring

/-- A function with two basic majorants has an integrable majorant also with the weight. -/
theorem HasCore.exists_grow {F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (h : HasCore F) {δ : ℝ} (h0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 8) :
    ∃ G : (ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ, IntegrableOn G (domain ×ˢ feynTri) ∧
      ∀ q ∈ domain ×ˢ feynTri, (√(1 - q.1.2.2 ^ 2))⁻¹ *
        (grow δ q.1.1 q.1.2.1 * F q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2) ≤ G q := by
  obtain ⟨V, V', n, a, b, n', a', b', C, C', ⟨hV, hV'⟩, ⟨h1, h2⟩, ⟨⟨f1, f2⟩, f3, f4⟩, h⟩ := h
  refine ⟨fun q => 3 * (coreGrow δ V n a b q + coreGrow δ V' n' a' b' q),
    ((integrableOn_coreGrow h0 hδ hV h1).add (integrableOn_coreGrow h0 hδ hV' h2)).const_mul 3, ?_⟩
  rintro ⟨⟨Q₁, Q₂, t⟩, x, y⟩ ⟨⟨q1, q2, q3⟩, hp⟩
  have p1 : 0 < x := hp.1
  have p2 : 0 < y := hp.2.1
  have p3 : 0 < 1 - x - y := by have := hp.2.2; simp only at this; linarith
  have hF := h Q₁ Q₂ t x y q1 q2 q3.1 q3.2 p1 p2 p3
  have c0 : 0 < cube (x, y) := cube_pos hp
  have c1 : cube (x, y) ≤ 1 := cube_le_one hp
  have n0 := (h1.2.2 x y p1 p2 p3).1
  have n0' := (h2.2.2 x y p1 p2 p3).1
  have g0 : 0 ≤ grow δ Q₁ Q₂ := zero_le_one.trans (one_le_grow h0 _ _)
  have k1 := grow_mul_core_le (Q₁ := Q₁) (Q₂ := Q₂) h0 hδ hV c0 c1 (f1 x y p1 p2 p3)
    (f2 x y p1 p2 p3)
  have k2 := grow_mul_core_le (Q₁ := Q₁) (Q₂ := Q₂) h0 hδ hV' c0 c1 (f3 x y p1 p2 p3)
    (f4 x y p1 p2 p3)
  simp only [coreGrow]
  calc _ ≤ (√(1 - t ^ 2))⁻¹ * (n (x, y) * (grow δ Q₁ Q₂ *
          ((1 + a (x, y) * Q₁ ^ 2)⁻¹ * (1 + b (x, y) * V Q₁ Q₂ ^ 2)⁻¹)) +
        n' (x, y) * (grow δ Q₁ Q₂ *
          ((1 + a' (x, y) * Q₁ ^ 2)⁻¹ * (1 + b' (x, y) * V' Q₁ Q₂ ^ 2)⁻¹))) := by
        gcongr
        refine (mul_le_mul_of_nonneg_left hF g0).trans_eq ?_
        ring
    _ ≤ (√(1 - t ^ 2))⁻¹ * (n (x, y) * (3 * (cube (x, y) ^ (-(2 * δ)) *
          ((1 + a (x, y) * Q₁ ^ 2) ^ (δ - 1) * (1 + b (x, y) * V Q₁ Q₂ ^ 2) ^ (δ - 1)))) +
        n' (x, y) * (3 * (cube (x, y) ^ (-(2 * δ)) *
          ((1 + a' (x, y) * Q₁ ^ 2) ^ (δ - 1) * (1 + b' (x, y) * V' Q₁ Q₂ ^ 2) ^ (δ - 1))))) := by
        gcongr
    _ = _ := by ring

end QED.TotalProof.Lbl

end
