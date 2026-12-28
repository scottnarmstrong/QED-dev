/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblGrow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Numbers for the majorants of the light-by-light integrand

The majorants `growMaj (1/8) i` of the twelve terms of the light-by-light integrand are integrable.
Here their integrals get explicit bounds.

* `CoreLe K F`: `F` is bounded by two basic majorants whose constants have the sum at most `K`;
* `coreConst i` and `coreLe_loopBound`: the number `K` for the `i`-th term;
* `integral_growMaj_le`: the integral of `growMaj (1/8) i` is at most `28224 π coreConst i`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace QED.TotalProof.Lbl

/-! ### One-dimensional integrals -/

/-- The integral of `(1 + x²)^(-7/8)` is at most `14/3`. -/
theorem growInt_eighth_le : growInt (1 / 8) ≤ 14 / 3 := by
  have hi := integrable_damp (δ := 1 / 8) le_rfl
  have hs : growInt (1 / 8) = 2 * ∫ x in Ioi (0 : ℝ), (1 + x ^ 2) ^ ((1 : ℝ) / 8 - 1) := by
    have h := integral_comp_abs (f := fun x : ℝ => (1 + x ^ 2) ^ ((1 : ℝ) / 8 - 1))
    rw [growInt]
    simpa only [sq_abs] using h
  have hp : IntegrableOn (fun x : ℝ => x ^ (-(7 / 4) : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  have h1 : ∫ x in Ioc (0 : ℝ) 1, (1 + x ^ 2) ^ ((1 : ℝ) / 8 - 1) ≤ 1 := by
    have h := setIntegral_mono_on (g := fun _ : ℝ => (1 : ℝ)) (hi.integrableOn (s := Ioc 0 1))
      (integrableOn_const (by simp)) measurableSet_Ioc fun x _ =>
        Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg x]) (by norm_num)
    simpa using h
  have h2 : ∫ x in Ioi (1 : ℝ), (1 + x ^ 2) ^ ((1 : ℝ) / 8 - 1) ≤ 4 / 3 := by
    have h := setIntegral_mono_on (g := fun x : ℝ => x ^ (-(7 / 4) : ℝ))
      (hi.integrableOn (s := Ioi 1)) hp measurableSet_Ioi fun x hx => by
        have hx0 : (0 : ℝ) < x := one_pos.trans hx
        calc (1 + x ^ 2) ^ ((1 : ℝ) / 8 - 1) ≤ (x ^ 2) ^ ((1 : ℝ) / 8 - 1) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
          _ = x ^ (-(7 / 4) : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
              norm_num
    rw [integral_Ioi_rpow_of_lt (by norm_num) one_pos] at h
    refine h.trans_eq ?_
    rw [Real.one_rpow]
    norm_num
  rw [hs, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn hi.integrableOn]
  linarith

/-- The factor of the angle is `π`. -/
theorem angleInt_eq : angleInt = ENNReal.ofReal Real.pi := by
  have h := Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv
  simp only [Real.sqrt_inv] at h
  have hv : ∫ t in (-1 : ℝ)..1, (√(1 - t ^ 2))⁻¹ = Real.pi := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      Real.continuous_arcsin.continuousOn (fun t ht => by
        simpa only [one_div] using Real.hasDerivAt_arcsin ht.1.ne' ht.2.ne) h,
      Real.arcsin_one, Real.arcsin_neg_one]
    ring
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at h
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo] at hv
  rw [← hv, ofReal_integral_eq_lintegral_ofReal (h.mono_set Ioo_subset_Ioc_self)
    (ae_of_all _ fun t => by positivity)]
  rfl

/-! ### The weight on the triangle -/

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

/-- The integral of the weight of the triangle is at most `9 * 3 * 4 ^ 2`. -/
theorem lintegral_growTri_le :
    ∫⁻ p in feynTri, ENNReal.ofReal (growTri (1 / 8) p) ≤ ENNReal.ofReal 432 := by
  let δ : ℝ := 1 / 8
  have h0 : 0 ≤ δ := by norm_num [δ]
  have hδ : δ ≤ 1 / 8 := le_rfl
  change ∫⁻ p in feynTri, ENNReal.ofReal (growTri δ p) ≤ _
  let r : ℝ := -(1 / 2 + 2 * δ)
  let f : ℝ → ℝ := fun x => x ^ r
  have hr1 : -1 < r := by simp only [r]; linarith
  have hr0 : r ≤ 0 := by simp only [r]; linarith
  have hi : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (f x) = ENNReal.ofReal 4 := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := r) hr1
    have hv : ∫ x in (0 : ℝ)..1, x ^ r = 4 := by
      rw [integral_rpow (Or.inl hr1), show r + 1 = 1 / 4 by norm_num [r, δ], Real.one_rpow,
        Real.zero_rpow (by norm_num)]
      norm_num
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hv
    rw [← hv, ofReal_integral_eq_lintegral_ofReal (h.mono_set Ioo_subset_Ioc_self)]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => Real.rpow_nonneg hx.1.le _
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
    _ = _ := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_pairs_le hFm, hFi, hi,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
        norm_num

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

/-- The integral of a basic majorant with the weight. -/
theorem lintegral_coreGrow_le {V : ℝ → ℝ → ℝ} (hV : IsForm V) {n a b : ℝ × ℝ → ℝ} {C : ℝ}
    (h : Admissible n a b C) :
    ∫⁻ q in domain ×ˢ feynTri, ENNReal.ofReal (coreGrow (1 / 8) V n a b q) ≤
      ENNReal.ofReal (9408 * Real.pi * C) := by
  have hm := (integrableOn_coreGrow (δ := 1 / 8) (by norm_num) le_rfl hV h).aestronglyMeasurable
  obtain ⟨⟨hn, ha, hb⟩, hC, h⟩ := h
  have h' := fun p (hp : p ∈ feynTri) =>
    h p.1 p.2 hp.1 hp.2.1 (by have := hp.2.2; linarith)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hm ⊢
  rw [lintegral_prod_symm _ hm.aemeasurable.ennreal_ofReal]
  refine (setLIntegral_mono' measurableSet_feynTri fun p hp =>
    coreGrow_inner le_rfl hV hp (h' p hp).1 (h' p hp).2.1 (h' p hp).2.2.1 (C := C)
      (le_triWeight hp hC (h' p hp).2.1.le (h' p hp).2.2.1.le (h' p hp).2.2.2)).trans ?_
  have hwm : Measurable fun p => ENNReal.ofReal (growTri (1 / 8) p) := by
    have hmc := measurable_cube
    unfold growTri triWeight; fun_prop
  have i0 := growInt_nonneg (1 / 8)
  have i1 : growInt (1 / 8) ^ 2 ≤ (14 / 3) ^ 2 := by gcongr; exact growInt_eighth_le
  rw [lintegral_mul_const _ (hwm.const_mul _), lintegral_const_mul _ hwm, angleInt_eq]
  calc _ ≤ ENNReal.ofReal (C * (14 / 3) ^ 2) * ENNReal.ofReal 432 * ENNReal.ofReal Real.pi := by
        gcongr
        exact lintegral_growTri_le
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-! ### Two basic majorants with a number -/

/-- `F` is bounded by two basic majorants whose coefficients are not too small and whose constants
have the sum at most `K`. -/
def CoreLe (K : ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (V V' : ℝ → ℝ → ℝ) (n a b n' a' b' : ℝ × ℝ → ℝ) (C C' : ℝ),
    (IsForm V ∧ IsForm V') ∧ (Admissible n a b C ∧ Admissible n' a' b' C') ∧ C + C' ≤ K ∧
    ((Floor a ∧ Floor b) ∧ Floor a' ∧ Floor b') ∧
    ∀ Q₁ Q₂ t x y : ℝ, 0 < Q₁ → 0 < Q₂ → -1 < t → t < 1 → 0 < x → 0 < y → 0 < 1 - x - y →
      F Q₁ Q₂ t x y ≤
        n (x, y) * ((1 + a (x, y) * Q₁ ^ 2)⁻¹ * (1 + b (x, y) * V Q₁ Q₂ ^ 2)⁻¹) +
        n' (x, y) * ((1 + a' (x, y) * Q₁ ^ 2)⁻¹ * (1 + b' (x, y) * V' Q₁ Q₂ ^ 2)⁻¹)

theorem coreLe_of_le {V V' : ℝ → ℝ → ℝ} (hV : IsForm V) (hV' : IsForm V')
    {n a b n' a' b' : ℝ × ℝ → ℝ} {C C' K : ℝ} (h : Admissible n a b C)
    (h' : Admissible n' a' b' C') (hK : C + C' ≤ K)
    {F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (hf : (Floor a ∧ Floor b) ∧ Floor a' ∧ Floor b')
    (hF : ∀ Q₁ Q₂ t x y : ℝ, 0 < Q₁ → 0 < Q₂ → -1 < t → t < 1 → 0 < x → 0 < y → 0 < 1 - x - y →
      F Q₁ Q₂ t x y ≤
        n (x, y) * ((1 + a (x, y) * Q₁ ^ 2)⁻¹ * (1 + b (x, y) * V Q₁ Q₂ ^ 2)⁻¹) +
        n' (x, y) * ((1 + a' (x, y) * Q₁ ^ 2)⁻¹ * (1 + b' (x, y) * V' Q₁ Q₂ ^ 2)⁻¹)) :
    CoreLe K F :=
  ⟨V, V', n, a, b, n', a', b', C, C', ⟨hV, hV'⟩, ⟨h, h'⟩, hK, hf, hF⟩

/-- A function with two basic majorants has, with the weight, a majorant `G` whose integral is at
most `28224 π K`. -/
theorem CoreLe.exists_grow {K : ℝ} {F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (h : CoreLe K F) :
    ∃ G : (ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ,
      ∫⁻ q in domain ×ˢ feynTri, ENNReal.ofReal (G q) ≤ ENNReal.ofReal (28224 * Real.pi * K) ∧
      ∀ q ∈ domain ×ˢ feynTri, (√(1 - q.1.2.2 ^ 2))⁻¹ *
        (grow (1 / 8) q.1.1 q.1.2.1 * F q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2) ≤ G q := by
  obtain ⟨V, V', n, a, b, n', a', b', C, C', ⟨hV, hV'⟩, ⟨h1, h2⟩, hK, ⟨⟨f1, f2⟩, f3, f4⟩, h⟩ := h
  have m1 := (integrableOn_coreGrow (δ := 1 / 8) (by norm_num) le_rfl hV h1).aestronglyMeasurable
  refine ⟨fun q => 3 * (coreGrow (1 / 8) V n a b q + coreGrow (1 / 8) V' n' a' b' q), ?_, ?_⟩
  · have c1 := h1.2.1
    have c2 := h2.2.1
    calc ∫⁻ q in domain ×ˢ feynTri, ENNReal.ofReal
          (3 * (coreGrow (1 / 8) V n a b q + coreGrow (1 / 8) V' n' a' b' q))
        ≤ ∫⁻ q in domain ×ˢ feynTri, ENNReal.ofReal 3 *
            (ENNReal.ofReal (coreGrow (1 / 8) V n a b q) +
              ENNReal.ofReal (coreGrow (1 / 8) V' n' a' b' q)) := by
          refine lintegral_mono fun q => ?_
          rw [ENNReal.ofReal_mul (by norm_num)]
          gcongr
          exact ENNReal.ofReal_add_le
      _ = ENNReal.ofReal 3 *
            ((∫⁻ q in domain ×ˢ feynTri, ENNReal.ofReal (coreGrow (1 / 8) V n a b q)) +
              ∫⁻ q in domain ×ˢ feynTri, ENNReal.ofReal (coreGrow (1 / 8) V' n' a' b' q)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left' m1.aemeasurable.ennreal_ofReal]
      _ ≤ ENNReal.ofReal 3 *
            (ENNReal.ofReal (9408 * Real.pi * C) + ENNReal.ofReal (9408 * Real.pi * C')) := by
          gcongr
          · exact lintegral_coreGrow_le hV h1
          · exact lintegral_coreGrow_le hV' h2
      _ = ENNReal.ofReal (28224 * Real.pi * (C + C')) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
      _ ≤ _ := by gcongr
  · have h0 : (0 : ℝ) ≤ 1 / 8 := by norm_num
    have hδ : (1 : ℝ) / 8 ≤ 1 / 8 := le_rfl
    rintro ⟨⟨Q₁, Q₂, t⟩, x, y⟩ ⟨⟨q1, q2, q3⟩, hp⟩
    have p1 : 0 < x := hp.1
    have p2 : 0 < y := hp.2.1
    have p3 : 0 < 1 - x - y := by have := hp.2.2; simp only at this; linarith
    have hF := h Q₁ Q₂ t x y q1 q2 q3.1 q3.2 p1 p2 p3
    have c0 : 0 < cube (x, y) := cube_pos hp
    have c1 : cube (x, y) ≤ 1 := cube_le_one hp
    have n0 := (h1.2.2 x y p1 p2 p3).1
    have n0' := (h2.2.2 x y p1 p2 p3).1
    have g0 : 0 ≤ grow (1 / 8 : ℝ) Q₁ Q₂ := zero_le_one.trans (one_le_grow h0 _ _)
    have k1 := grow_mul_core_le (Q₁ := Q₁) (Q₂ := Q₂) h0 hδ hV c0 c1 (f1 x y p1 p2 p3)
      (f2 x y p1 p2 p3)
    have k2 := grow_mul_core_le (Q₁ := Q₁) (Q₂ := Q₂) h0 hδ hV' c0 c1 (f3 x y p1 p2 p3)
      (f4 x y p1 p2 p3)
    simp only [coreGrow]
    calc _ ≤ (√(1 - t ^ 2))⁻¹ * (n (x, y) * (grow (1 / 8 : ℝ) Q₁ Q₂ *
            ((1 + a (x, y) * Q₁ ^ 2)⁻¹ * (1 + b (x, y) * V Q₁ Q₂ ^ 2)⁻¹)) +
          n' (x, y) * (grow (1 / 8 : ℝ) Q₁ Q₂ *
            ((1 + a' (x, y) * Q₁ ^ 2)⁻¹ * (1 + b' (x, y) * V' Q₁ Q₂ ^ 2)⁻¹))) := by
          gcongr
          refine (mul_le_mul_of_nonneg_left hF g0).trans_eq ?_
          ring
      _ ≤ (√(1 - t ^ 2))⁻¹ * (n (x, y) * (3 * (cube (x, y) ^ (-(2 * (1 / 8 : ℝ))) *
            ((1 + a (x, y) * Q₁ ^ 2) ^ ((1 / 8 : ℝ) - 1) *
              (1 + b (x, y) * V Q₁ Q₂ ^ 2) ^ ((1 / 8 : ℝ) - 1)))) +
          n' (x, y) * (3 * (cube (x, y) ^ (-(2 * (1 / 8 : ℝ))) *
            ((1 + a' (x, y) * Q₁ ^ 2) ^ ((1 / 8 : ℝ) - 1) *
              (1 + b' (x, y) * V' Q₁ Q₂ ^ 2) ^ ((1 / 8 : ℝ) - 1))))) := by
          gcongr
      _ = _ := by ring

/-! ### The twelve terms -/

theorem coreLe_loop0 : CoreLe 32 fun Q₁ Q₂ t x y =>
    boundP (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y := by
  refine coreLe_of_le isForm_sub isForm_snd (admissible_P1 (K := 16) (by norm_num))
    (admissible_P2 (K := 16) (by norm_num))
    (by norm_num)
    ⟨⟨floor_xy, floor_xz⟩, floor_xy, floor_yy⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have hv := sq_sub_le_thirdSq h1 h2 ht
  have h3 := (sq_nonneg _).trans hv
  refine boundP_le_of_le hx hy hz
    (inv_sq_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_)
    (inv_mul_le_product (by positivity) (mul_nonneg hy.le (by linarith)) (sq_nonneg _)
      (sq_nonneg _) ?_ ?_)
  · have a1 := mul_le_mul_of_nonneg_left hv (mul_pos hx hz).le
    have a2 : 0 ≤ Q₂ ^ 2 * (y * (1 - x - y)) := by positivity
    unfold denA
    linarith
  · have a1 : 0 ≤ thirdSq Q₁ Q₂ t * (x * (1 - x - y)) := by positivity
    have a2 : 0 ≤ Q₂ ^ 2 * (y * (1 - x - y)) := by positivity
    unfold denA
    linarith
  · have a1 : 0 ≤ thirdSq Q₁ Q₂ t * (x * (1 - x)) :=
      mul_nonneg h3 (mul_nonneg hx.le (by linarith))
    unfold denB
    linarith

theorem coreLe_loop1 : CoreLe 32 fun Q₁ Q₂ t x y =>
    boundP (Q₁ ^ 2) (thirdSq Q₁ Q₂ t) (Q₂ ^ 2) x y := by
  refine coreLe_of_le isForm_snd isForm_snd (admissible_P1 (K := 16) (by norm_num))
    (admissible_P3 (K := 16) (by norm_num))
    (by norm_num)
    ⟨⟨floor_xy, floor_xz⟩, floor_xy, floor_xx⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have h3 := (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)
  refine boundP_le_of_le hx hy hz
    (inv_sq_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_)
    (inv_mul_le_product (by positivity) (mul_nonneg hx.le (by linarith)) (sq_nonneg _)
      (sq_nonneg _) ?_ ?_)
  · have a2 : 0 ≤ thirdSq Q₁ Q₂ t * (y * (1 - x - y)) := by positivity
    unfold denA
    linarith
  · have a1 : 0 ≤ Q₂ ^ 2 * (x * (1 - x - y)) := by positivity
    have a2 : 0 ≤ thirdSq Q₁ Q₂ t * (y * (1 - x - y)) := by positivity
    unfold denA
    linarith
  · have a1 : 0 ≤ thirdSq Q₁ Q₂ t * (y * (1 - y)) :=
      mul_nonneg h3 (mul_nonneg hy.le (by linarith))
    unfold denB
    linarith

theorem coreLe_loop2 : CoreLe 96 fun Q₁ Q₂ t x y =>
    boundQ (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y := by
  refine coreLe_of_le isForm_snd isForm_snd (admissible_Q1 (K := 64) (by norm_num))
    (admissible_Q2 (K := 32) (by norm_num))
    (by norm_num)
    ⟨⟨floor_xz, floor_yz⟩, floor_xz, floor_yy⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have h3 := (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)
  have a2 : 0 ≤ thirdSq Q₁ Q₂ t * (x * y) := by positivity
  refine boundQ_le_of_le hx hy hz
    (inv_sq_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_)
    (inv_mul_le_product (by positivity) (mul_nonneg hy.le (by linarith)) (sq_nonneg _)
      (sq_nonneg _) ?_ ?_)
  · unfold denA
    linarith
  · have a1 : 0 ≤ Q₂ ^ 2 * (y * (1 - x - y)) := by positivity
    unfold denA
    linarith
  · have a1 : 0 ≤ Q₁ ^ 2 * (x * (1 - x)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg hx.le (by linarith))
    unfold denB
    linarith

theorem coreLe_loop3 : CoreLe 96 fun Q₁ Q₂ t x y =>
    boundQ (Q₁ ^ 2) (thirdSq Q₁ Q₂ t) (Q₂ ^ 2) x y := by
  refine coreLe_of_le isForm_sub isForm_sub (admissible_Q1 (K := 64) (by norm_num))
    (admissible_Q2 (K := 32) (by norm_num))
    (by norm_num)
    ⟨⟨floor_xz, floor_yz⟩, floor_xz, floor_yy⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have hv := sq_sub_le_thirdSq h1 h2 ht
  have h3 := (sq_nonneg _).trans hv
  have a2 : 0 ≤ Q₂ ^ 2 * (x * y) := by positivity
  refine boundQ_le_of_le hx hy hz
    (inv_sq_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_)
    (inv_mul_le_product (by positivity) (mul_nonneg hy.le (by linarith)) (sq_nonneg _)
      (sq_nonneg _) ?_ ?_)
  · have a1 := mul_le_mul_of_nonneg_left hv (mul_pos hy hz).le
    unfold denA
    linarith
  · have a1 : 0 ≤ thirdSq Q₁ Q₂ t * (y * (1 - x - y)) := by positivity
    unfold denA
    linarith
  · have a0 := mul_le_mul_of_nonneg_left hv (mul_pos hy (by linarith : 0 < 1 - y)).le
    have a1 : 0 ≤ Q₁ ^ 2 * (x * (1 - x)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg hx.le (by linarith))
    unfold denB
    linarith

theorem coreLe_loop4 : CoreLe 192 fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * boundR (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y := by
  refine coreLe_of_le isForm_snd isForm_snd (admissible_R1 (K := 192) (by norm_num))
    admissible_zero
    (by norm_num)
    ⟨⟨floor_xy, floor_yz⟩, floor_one, floor_one⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have h3 := (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)
  rw [zero_mul, add_zero]
  refine boundR_le_of_le (sq_nonneg _) (sq_nonneg _) h3 hx hy hz
    (sum_sq_le_snd Q₁ Q₂) (inv_cube_le_product (by positivity) (by positivity) (sq_nonneg _)
      (sq_nonneg _) ?_)
  have a2 : 0 ≤ thirdSq Q₁ Q₂ t * (x * (1 - x - y)) := by positivity
  unfold denA
  linarith

theorem coreLe_loop5 : CoreLe 192 fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * boundR (thirdSq Q₁ Q₂ t) (Q₁ ^ 2) (Q₂ ^ 2) x y := by
  refine coreLe_of_le isForm_sub isForm_snd (admissible_R2 (K := 192) (by norm_num))
    admissible_zero
    (by norm_num)
    ⟨⟨floor_yz, floor_xy⟩, floor_one, floor_one⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have hv := sq_sub_le_thirdSq h1 h2 ht
  have h3 := (sq_nonneg _).trans hv
  rw [zero_mul, add_zero]
  refine boundR_le_of_le h3 (sq_nonneg _) (sq_nonneg _) hx hy hz
    (sum_sq_le_third Q₁ Q₂) ?_
  rw [add_comm (x * y)⁻¹]
  refine inv_cube_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_
  have a1 := mul_le_mul_of_nonneg_left hv (mul_pos hx hy).le
  have a2 : 0 ≤ Q₂ ^ 2 * (x * (1 - x - y)) := by positivity
  unfold denA
  linarith

theorem coreLe_loop6 : CoreLe 192 fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * boundR (Q₁ ^ 2) (thirdSq Q₁ Q₂ t) (Q₂ ^ 2) x y := by
  refine coreLe_of_le isForm_sub isForm_snd (admissible_R1 (K := 192) (by norm_num))
    admissible_zero
    (by norm_num)
    ⟨⟨floor_xy, floor_yz⟩, floor_one, floor_one⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have hv := sq_sub_le_thirdSq h1 h2 ht
  have h3 := (sq_nonneg _).trans hv
  rw [zero_mul, add_zero]
  refine boundR_le_of_le (sq_nonneg _) h3 (sq_nonneg _) hx hy hz
    (sum_sq_le_third Q₁ Q₂) (inv_cube_le_product (by positivity) (by positivity) (sq_nonneg _)
      (sq_nonneg _) ?_)
  have a1 := mul_le_mul_of_nonneg_left hv (mul_pos hy hz).le
  have a2 : 0 ≤ Q₂ ^ 2 * (x * (1 - x - y)) := by positivity
  unfold denA
  linarith

theorem coreLe_loop7 : CoreLe 192 fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * boundS (thirdSq Q₁ Q₂ t) (Q₂ ^ 2) (Q₁ ^ 2) x y := by
  refine coreLe_of_le isForm_snd isForm_snd (admissible_S1 (K := 96) (by norm_num))
    (admissible_P2 (K := 96) (by norm_num))
    (by norm_num)
    ⟨⟨floor_xy, floor_yz⟩, floor_xy, floor_yy⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have h3 := (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  have a1 : 0 ≤ thirdSq Q₁ Q₂ t * (x * (1 - x - y)) := by positivity
  have a2 : 0 ≤ Q₂ ^ 2 * (y * (1 - x - y)) := by positivity
  have a3 : 0 ≤ thirdSq Q₁ Q₂ t * (x * (1 - x)) := by positivity
  refine boundS_le_of_le (u := Q₁ ^ 2) (v := Q₂ ^ 2) (b := y * (1 - y)) h3 (sq_nonneg _)
    (sq_nonneg _) hx hy hz (by nlinarith)
    (sum_sq_le_snd Q₁ Q₂) ?_ ?_
    (inv_sq_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_)
    (inv_mul_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_ ?_)
  · unfold denA; linarith
  · unfold denB; linarith
  · unfold denA; linarith
  · unfold denA; linarith
  · unfold denB; linarith

theorem coreLe_loop8 : CoreLe 192 fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * boundS (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y := by
  refine coreLe_of_le isForm_sub isForm_sub (admissible_S3 (K := 96) (by norm_num))
    (admissible_S2 (K := 96) (by norm_num))
    (by norm_num)
    ⟨⟨floor_xz, floor_xy⟩, floor_xx, floor_xy⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have hv := sq_sub_le_thirdSq h1 h2 ht
  have h3 := (sq_nonneg _).trans hv
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  have a0 := mul_le_mul_of_nonneg_left hv (mul_pos hx hy).le
  have a1 : 0 ≤ Q₁ ^ 2 * (x * (1 - x - y)) := by positivity
  have a2 : 0 ≤ Q₂ ^ 2 * (y * (1 - x - y)) := by positivity
  have a3 : 0 ≤ Q₂ ^ 2 * (y * (1 - y)) := by positivity
  refine boundS_le_of_le (u := (Q₁ - Q₂) ^ 2) (v := Q₁ ^ 2) (b := x * (1 - x)) (sq_nonneg _)
    (sq_nonneg _) h3 hx hy hz (by nlinarith)
    (by linarith [sum_sq_le_third Q₁ Q₂]) ?_ ?_
    (inv_sq_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_) ?_
  · unfold denA; linarith
  · unfold denB; linarith
  · unfold denA; linarith
  · rw [mul_comm (denA _ _ _ _ _)]
    refine inv_mul_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_ ?_
    · unfold denB; linarith
    · unfold denA; linarith

theorem coreLe_loop9 : CoreLe 384 fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * boundT (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y := by
  refine coreLe_of_le isForm_snd isForm_sub (admissible_T1 (K := 192) (by norm_num))
    (admissible_T2 (K := 192) (by norm_num))
    (by norm_num)
    ⟨⟨floor_xy, floor_yz⟩, floor_xy, floor_xz⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have hv := sq_sub_le_thirdSq h1 h2 ht
  have h3 := (sq_nonneg _).trans hv
  have a1 := mul_le_mul_of_nonneg_left hv (mul_pos hx hz).le
  have a2 : 0 ≤ thirdSq Q₁ Q₂ t * (x * (1 - x - y)) := by positivity
  have a3 : 0 ≤ Q₂ ^ 2 * (y * (1 - x - y)) := by positivity
  refine boundT_le_of_le (u := Q₁ ^ 2) (v := Q₂ ^ 2) (b := (Q₁ - Q₂) ^ 2) (sq_nonneg _)
    (sq_nonneg _) h3 hx hy hz (sum_sq_le_snd Q₁ Q₂) (sum_sq_le_third Q₁ Q₂)
    (inv_cube_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_)
    (inv_cube_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_)
  · unfold denA; linarith
  · unfold denA; linarith

theorem coreLe_loop10 : CoreLe 192 fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * boundU (Q₁ ^ 2) (thirdSq Q₁ Q₂ t) (Q₂ ^ 2) x y := by
  refine coreLe_of_le isForm_sub isForm_sub (admissible_U1 (K := 96) (by norm_num))
    (admissible_U2 (K := 96) (by norm_num))
    (by norm_num)
    ⟨⟨floor_xz, floor_yz⟩, floor_xz, floor_yy⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have hv := sq_sub_le_thirdSq h1 h2 ht
  have h3 := (sq_nonneg _).trans hv
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  have a1 := mul_le_mul_of_nonneg_left hv (mul_pos hy hz).le
  have a2 := mul_le_mul_of_nonneg_left hv (mul_pos hy hy1).le
  have a3 : 0 ≤ Q₂ ^ 2 * (x * y) := by positivity
  have a4 : 0 ≤ thirdSq Q₁ Q₂ t * (y * (1 - x - y)) := by positivity
  have a5 : 0 ≤ Q₁ ^ 2 * (x * (1 - x)) := by positivity
  refine boundU_le_of_le (u := Q₁ ^ 2) (v := (Q₁ - Q₂) ^ 2) (sq_nonneg _) h3 (sq_nonneg _) hx hy hz
    (sq_nonneg _) (sq_nonneg _) (sum_sq_le_third Q₁ Q₂) ?_
    (inv_sq_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_)
    (inv_mul_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_ ?_)
  · unfold denB; linarith
  · unfold denA; linarith
  · unfold denA; linarith
  · unfold denB; linarith

theorem coreLe_loop11 : CoreLe 192 fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * boundU (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y := by
  refine coreLe_of_le isForm_snd isForm_snd (admissible_U1 (K := 96) (by norm_num))
    (admissible_U2 (K := 96) (by norm_num))
    (by norm_num)
    ⟨⟨floor_xz, floor_yz⟩, floor_xz, floor_yy⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have h3 := (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  have a3 : 0 ≤ thirdSq Q₁ Q₂ t * (x * y) := by positivity
  have a4 : 0 ≤ Q₂ ^ 2 * (y * (1 - x - y)) := by positivity
  have a5 : 0 ≤ Q₁ ^ 2 * (x * (1 - x)) := by positivity
  refine boundU_le_of_le (u := Q₁ ^ 2) (v := Q₂ ^ 2) (sq_nonneg _) (sq_nonneg _) h3 hx hy hz
    (sq_nonneg _) (sq_nonneg _) (sum_sq_le_snd Q₁ Q₂) ?_
    (inv_sq_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_)
    (inv_mul_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_ ?_)
  · unfold denB; linarith
  · unfold denA; linarith
  · unfold denA; linarith
  · unfold denB; linarith

/-- The sum of the constants of the two basic majorants of the `i`-th term. -/
def coreConst : Fin 12 → ℝ := ![32, 32, 96, 96, 192, 192, 192, 192, 192, 384, 192, 192]

theorem coreLe_loopBound (i : Fin 12) : CoreLe (coreConst i) fun Q₁ Q₂ t x y =>
    momentumWeight Q₁ Q₂ i * loopBound (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y i := by
  fin_cases i
  · simpa [momentumWeight, loopBound, coreConst] using coreLe_loop0
  · simpa [momentumWeight, loopBound, coreConst] using coreLe_loop1
  · simpa [momentumWeight, loopBound, coreConst] using coreLe_loop2
  · simpa [momentumWeight, loopBound, coreConst] using coreLe_loop3
  · simpa [momentumWeight, loopBound, coreConst] using coreLe_loop4
  · simpa [momentumWeight, loopBound, coreConst] using coreLe_loop5
  · simpa [momentumWeight, loopBound, coreConst] using coreLe_loop6
  · simpa [momentumWeight, loopBound, coreConst] using coreLe_loop7
  · simpa [momentumWeight, loopBound, coreConst] using coreLe_loop8
  · simpa [momentumWeight, loopBound, coreConst] using coreLe_loop9
  · simpa [momentumWeight, loopBound, coreConst] using coreLe_loop10
  · simpa [momentumWeight, loopBound, coreConst] using coreLe_loop11

/-- **The integral of the `i`-th majorant with the weight `(1 + Q₁² + Q₂²)^(1/8)`.** -/
theorem integral_growMaj_le (i : Fin 12) :
    ∫ q in domain, growMaj (1 / 8) i q ≤ 28224 * Real.pi * coreConst i := by
  obtain ⟨G, hG, hGb⟩ := (coreLe_loopBound i).exists_grow
  have hK : 0 ≤ coreConst i := by fin_cases i <;> norm_num [coreConst]
  let F : (ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ := fun q => (√(1 - q.1.2.2 ^ 2))⁻¹ *
    (grow (1 / 8) q.1.1 q.1.2.1 * (momentumWeight q.1.1 q.1.2.1 i *
      loopBound (q.1.1 ^ 2) (q.1.2.1 ^ 2) (thirdSq q.1.1 q.1.2.1 q.1.2.2) q.2.1 q.2.2 i))
  have m3 : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => thirdSq q.1.1 q.1.2.1 q.1.2.2 := by
    unfold thirdSq; fun_prop
  have hFm : Measurable F := by
    have k1 := (measurable_grow (1 / 8)).comp
      (by fun_prop : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => q.1)
    have k2 := (measurable_momentumWeight i).comp
      (by fun_prop : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => q.1)
    have k3 := measurable_loopBound (α := (ℝ × ℝ × ℝ) × ℝ × ℝ) (f := fun q => q.1.1 ^ 2)
      (g := fun q => q.1.2.1 ^ 2) (by fun_prop) (by fun_prop) m3
      (x := fun q => q.2.1) (y := fun q => q.2.2) (by fun_prop) (by fun_prop) i
    exact (by fun_prop : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ =>
      (√(1 - q.1.2.2 ^ 2))⁻¹).mul (k1.mul (k2.mul k3))
  have e : ∀ q ∈ domain, ENNReal.ofReal (growMaj (1 / 8) i q) =
      ∫⁻ p in feynTri, ENNReal.ofReal (F (q, p)) := by
    intro q hq
    have h1 := (thirdSq_pos hq.1 hq.2.1 hq.2.2.1).le
    have h2 := momentumWeight_nonneg q.1 q.2.1 i
    have h3 : 0 ≤ grow (1 / 8) q.1 q.2.1 := zero_le_one.trans (one_le_grow (by norm_num) _ _)
    have hi := integrableOn_loopBound (sq_nonneg q.1) (sq_nonneg q.2.1) h1 i
    rw [← ofReal_integral_eq_lintegral_ofReal
      (((hi.const_mul (momentumWeight q.1 q.2.1 i)).const_mul (grow (1 / 8) q.1 q.2.1)).const_mul
        (√(1 - q.2.2 ^ 2))⁻¹)]
    · simp only [integral_const_mul]
      rfl
    · refine ae_restrict_of_forall_mem measurableSet_feynTri fun p hp => ?_
      have h4 := loopBound_nonneg (sq_nonneg q.1) (sq_nonneg q.2.1) h1 hp.1.le hp.2.1.le
        (by linarith [hp.2.2]) i
      simp only [Pi.zero_apply]
      positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal
    (integrableOn_growMaj (by norm_num) le_rfl i)
    (ae_restrict_of_forall_mem measurableSet_domain fun q hq => growMaj_nonneg (by norm_num) i hq),
    setLIntegral_congr_fun measurableSet_domain e]
  refine le_trans ?_ hG
  rw [← lintegral_prod (μ := volume.restrict domain) (ν := volume.restrict feynTri)
    (fun q => ENNReal.ofReal (F q)) hFm.ennreal_ofReal.aemeasurable, Measure.prod_restrict,
    ← Measure.volume_eq_prod]
  exact setLIntegral_mono' (measurableSet_domain.prod measurableSet_feynTri) fun q hq =>
    ENNReal.ofReal_le_ofReal (hGb q hq)

end QED.TotalProof.Lbl

end
