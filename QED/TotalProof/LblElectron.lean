/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblGrow
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The light-by-light integrand in units of the electron mass

`integrand y` is written in units of the mass of the loop, with electron mass `y`. The substitution
`Q → y Q` gives the integrand `elKernel y` in units of the electron mass: the electron kernels are
those of mass `1` and the mass of the loop is `1/y`, so that only the loop functions depend on `y`.

* `setIntegral_integrand_eq`: the substitution;
* `exists_elKernel_bound`: with a constant `C`, for `0 < y ≤ 1` the integrand times
  `(1 + Q₁² + Q₂²)^(1/8)` is bounded by `C elMaj y`, and for `0 < a ≤ b ≤ 1` its difference between
  `a` and `b`, times the same weight, by `C log (b/a) (elMaj a + elMaj b)`;
* `integral_elMaj`: the integral of `elMaj y` is a constant times `y`.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.TotalProof.Lbl

/-! ### The dilation of the momenta -/

/-- The point with both momenta multiplied by `r`. -/
def dil (r : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (r * q.1, r * q.2.1, q.2.2)

theorem dil_mem {r : ℝ} (hr : 0 < r) {q : ℝ × ℝ × ℝ} : dil r q ∈ domain ↔ q ∈ domain := by
  unfold dil domain
  simp only [mem_prod, mem_Ioi, mul_pos_iff_of_pos_left hr]

theorem measurable_dil (r : ℝ) : Measurable (dil r) := by unfold dil; fun_prop

private theorem map_dil {r : ℝ} (hr : 0 < r) :
    Measure.map (dil r) volume = ENNReal.ofReal (r ^ 2)⁻¹ • (volume : Measure (ℝ × ℝ × ℝ)) := by
  have h1 : Measure.map (fun x : ℝ => r * x) volume = ENNReal.ofReal r⁻¹ • volume := by
    rw [Real.map_volume_mul_left hr.ne', abs_of_pos (inv_pos.2 hr)]
  have hm : Measurable fun x : ℝ => r * x := measurable_const_mul r
  have h2 : Measure.map (Prod.map (fun x : ℝ => r * x) (id : ℝ → ℝ)) (volume.prod volume) =
      ENNReal.ofReal r⁻¹ • ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.map_prod_map _ _ hm measurable_id, h1, Measure.map_id, Measure.prod_smul_left]
  have h3 : Measure.map (Prod.map (fun x : ℝ => r * x)
      (Prod.map (fun x : ℝ => r * x) (id : ℝ → ℝ))) (volume.prod (volume.prod volume)) =
      ENNReal.ofReal (r ^ 2)⁻¹ •
        ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
    rw [← Measure.map_prod_map _ _ hm (hm.prodMap measurable_id), h1, h2, Measure.prod_smul_left,
      Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (inv_pos.2 hr).le, ← mul_inv, sq]
  exact h3

private theorem dil_dil_inv {r : ℝ} (hr : 0 < r) (q : ℝ × ℝ × ℝ) : dil r (dil r⁻¹ q) = q := by
  unfold dil
  simp [mul_inv_cancel_left₀ hr.ne']

private theorem measurableEmbedding_dil {r : ℝ} (hr : 0 < r) : MeasurableEmbedding (dil r) := by
  let e : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) :=
    { toFun := dil r
      invFun := dil r⁻¹
      left_inv := fun q => by
        have := dil_dil_inv (inv_pos.2 hr) q
        rwa [inv_inv] at this
      right_inv := dil_dil_inv hr
      measurable_toFun := measurable_dil r
      measurable_invFun := measurable_dil r⁻¹ }
  exact e.measurableEmbedding

theorem integrableOn_dil {r : ℝ} (hr : 0 < r) {f : ℝ × ℝ × ℝ → ℝ} :
    IntegrableOn (fun q => f (dil r q)) domain ↔ IntegrableOn f domain := by
  have h0 : dil r ⁻¹' domain = domain := by ext q; exact dil_mem hr
  have h := (measurableEmbedding_dil hr).integrableOn_map_iff (f := f) (μ := volume) (s := domain)
  rw [h0, map_dil hr] at h
  refine h.symm.trans ⟨fun h' => ?_, fun h' => ?_⟩
  · have := h'.smul_measure (c := ENNReal.ofReal (r ^ 2)) ENNReal.ofReal_ne_top
    rwa [Measure.restrict_smul, smul_smul, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_smul] at this
  · rw [IntegrableOn, Measure.restrict_smul]
    exact h'.smul_measure ENNReal.ofReal_ne_top

theorem setIntegral_dil {r : ℝ} (hr : 0 < r) (f : ℝ × ℝ × ℝ → ℝ) :
    ∫ q in domain, f q = r ^ 2 * ∫ q in domain, f (dil r q) := by
  have h0 : dil r ⁻¹' domain = domain := by ext q; exact dil_mem hr
  have h := (measurableEmbedding_dil hr).setIntegral_map (μ := volume) f domain
  rw [h0, map_dil hr, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h
  rw [← h, mul_inv_cancel_left₀ (by positivity)]

/-! ### The integrand in units of the electron mass -/

/-- The power of `y` which the `i`-th term acquires: `4` for the first four, `6` for the others. -/
def electronPow : Fin 12 → ℕ := ![4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6]

/-- The light-by-light integrand in units of the electron mass, for a loop of mass `1/y`. -/
noncomputable def elKernel (y : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  weight q.1 q.2.1 q.2.2 * ∑ i, kernel q.1 q.2.1 q.2.2 1 i *
    (y ^ electronPow i * loopFun (y * q.1) (y * q.2.1) q.2.2 i)

theorem elKernel_one (q : ℝ × ℝ × ℝ) : elKernel 1 q = integrand 1 q := by
  simp [elKernel, integrand]

private theorem shrink_scale {r : ℝ} (hr : 0 < r) (Q m : ℝ) :
    shrink (r * Q) (r * m) = shrink Q m := by
  unfold shrink root
  rw [show 4 * (r * m) ^ 2 / (r * Q) ^ 2 = 4 * m ^ 2 / Q ^ 2 by
    rw [mul_pow, mul_pow, mul_left_comm, mul_div_mul_left _ _ (by positivity : r ^ 2 ≠ 0)]]

private theorem root_scale {r : ℝ} (hr : 0 < r) (Q m : ℝ) :
    root (r * Q) (r * m) = root Q m := by
  unfold root
  rw [show 4 * (r * m) ^ 2 / (r * Q) ^ 2 = 4 * m ^ 2 / Q ^ 2 by
    rw [mul_pow, mul_pow, mul_left_comm, mul_div_mul_left _ _ (by positivity : r ^ 2 ≠ 0)]]

private theorem angleZ_scale {r : ℝ} (hr : 0 < r) (Q₁ Q₂ m : ℝ) :
    angleZ (r * Q₁) (r * Q₂) (r * m) = angleZ Q₁ Q₂ m := by
  unfold angleZ
  rw [root_scale hr, root_scale hr]
  field_simp

private theorem angleRem_scale {r : ℝ} (hr : 0 < r) (Q₁ Q₂ t m : ℝ) :
    angleRem (r * Q₁) (r * Q₂) t (r * m) = angleRem Q₁ Q₂ t m := by
  have h : r * Q₁ * (r * Q₂) * angleTerm (r * Q₁) (r * Q₂) t (r * m) =
      Q₁ * Q₂ * angleTerm Q₁ Q₂ t m := by
    unfold angleTerm
    rw [angleZ_scale hr]
    field_simp
  unfold angleRem
  rw [h, angleZ_scale hr, shrink_scale hr, shrink_scale hr]

private theorem denom_scale {r : ℝ} (hr : 0 < r) (Q₁ Q₂ t N : ℝ) (i : Fin 12) :
    r ^ 4 * ((r ^ 2) ^ halfDeg i * N / denom (r * Q₁) (r * Q₂) t i) =
      r ^ electronPow i * (N / denom Q₁ Q₂ t i) := by
  have h : (r * Q₁) ^ 2 + 2 * (r * Q₁) * (r * Q₂) * t + (r * Q₂) ^ 2 =
      r ^ 2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2) := by ring
  have h2 : r ^ 2 ≠ 0 := by positivity
  have k1 : r ^ 4 * ((r ^ 2) ^ 1 * N / ((r * Q₁) ^ 2 + 2 * (r * Q₁) * (r * Q₂) * t +
      (r * Q₂) ^ 2)) = r ^ 4 * (N / (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) := by
    rw [h, pow_one, mul_div_mul_left _ _ h2]
  have k2 : r ^ 4 * ((r ^ 2) ^ 2 * N / ((r * Q₁) ^ 2 + 2 * (r * Q₁) * (r * Q₂) * t +
      (r * Q₂) ^ 2)) = r ^ 6 * (N / (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) := by
    rw [h, sq (r ^ 2), mul_assoc (r ^ 2), mul_div_mul_left _ _ h2]
    ring
  have k3 : r ^ 4 * ((r ^ 2) ^ 1 * N / 1) = r ^ 6 * (N / 1) := by ring
  fin_cases i
  · exact k1
  · exact k1
  · exact k1
  · exact k1
  · exact k2
  · exact k2
  · exact k2
  · exact k2
  · exact k3
  · exact k2
  · exact k2
  · exact k2

theorem kernel_scale {y : ℝ} (hy : 0 < y) {q : ℝ × ℝ × ℝ} (hq : q ∈ domain) (i : Fin 12) :
    y ^ 2 * (weight (y * q.1) (y * q.2.1) q.2.2 * kernel (y * q.1) (y * q.2.1) q.2.2 y i) =
      y ^ electronPow i * (weight q.1 q.2.1 q.2.2 * kernel q.1 q.2.1 q.2.2 1 i) := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have ht := sq_lt_one_of_mem h3 h4
  have e1 := kernel_eq_numer h1 h2 one_pos ht i
  have e2 := kernel_eq_numer (mul_pos hy h1) (mul_pos hy h2) (mul_pos hy one_pos) ht i
  rw [shrink_scale hy, shrink_scale hy, angleZ_scale hy, angleRem_scale hy, numer_smul] at e2
  rw [mul_one] at e2
  have w : ∀ Q₁ Q₂ k : ℝ, weight Q₁ Q₂ q.2.2 * k = √(1 - q.2.2 ^ 2) * (Q₁ ^ 3 * Q₂ ^ 3 * k) :=
    fun Q₁ Q₂ k => by unfold weight; ring
  rw [w, w, e1, e2]
  have d := denom_scale hy q.1 q.2.1 q.2.2 (numer (shrink q.1 1) (shrink q.2.1 1)
    (angleZ q.1 q.2.1 1) (angleRem q.1 q.2.1 q.2.2 1) q.2.2 q.1 q.2.1 i) i
  linear_combination √(1 - q.2.2 ^ 2) * d

theorem integrand_dil {y : ℝ} (hy : 0 < y) {q : ℝ × ℝ × ℝ} (hq : q ∈ domain) :
    y ^ 2 * integrand y (dil y q) = elKernel y q := by
  unfold integrand elKernel dil
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination loopFun (y * q.1) (y * q.2.1) q.2.2 i * kernel_scale hy hq i

/-- **The substitution** `Q → y Q` from units of the loop mass to units of the electron mass. -/
theorem setIntegral_integrand_eq {y : ℝ} (hy : 0 < y) (ρ : ℝ × ℝ × ℝ → ℝ) :
    ∫ q in domain, integrand y q * ρ q = ∫ q in domain, elKernel y q * ρ (dil y q) := by
  rw [setIntegral_dil hy, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_domain fun q hq => ?_
  rw [← integrand_dil hy hq]
  ring

theorem measurable_elKernel (y : ℝ) (hy : 0 < y) :
    AEStronglyMeasurable (elKernel y) (volume.restrict domain) := by
  have h := ((integrableOn_dil hy).2 (integrableOn_lblMaster hy)).const_mul (y ^ 2)
  exact (h.congr (ae_restrict_of_forall_mem measurableSet_domain fun q hq =>
    integrand_dil hy hq)).aestronglyMeasurable

/-! ### Two values of a function whose logarithm varies slowly -/

/-- Two nonnegative numbers whose quotient lies between `R^(-k)` and `R^k`. -/
def Near (R : ℝ) (k : ℕ) (a b : ℝ) : Prop := 0 ≤ a ∧ 0 ≤ b ∧ a ≤ R ^ k * b ∧ b ≤ R ^ k * a

theorem Near.mul {R a b c d : ℝ} {k l : ℕ} (hR : 0 ≤ R) (h : Near R k a b) (h' : Near R l c d) :
    Near R (k + l) (a * c) (b * d) := by
  obtain ⟨a0, b0, h1, h2⟩ := h
  obtain ⟨c0, d0, h3, h4⟩ := h'
  refine ⟨mul_nonneg a0 c0, mul_nonneg b0 d0, ?_, ?_⟩
  · calc a * c ≤ R ^ k * b * (R ^ l * d) := by gcongr
      _ = _ := by ring
  · calc b * d ≤ R ^ k * a * (R ^ l * c) := by gcongr
      _ = _ := by ring

theorem Near.inv {R a b : ℝ} {k : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Near R k a b) :
    Near R k a⁻¹ b⁻¹ := by
  obtain ⟨-, -, h1, h2⟩ := h
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · rw [inv_eq_one_div, div_le_iff₀ ha, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hb]
    linarith
  · rw [inv_eq_one_div, div_le_iff₀ hb, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ ha]
    linarith

theorem Near.mono {R a b : ℝ} {k l : ℕ} (hR : 1 ≤ R) (h : Near R k a b) (hkl : k ≤ l) :
    Near R l a b := by
  obtain ⟨a0, b0, h1, h2⟩ := h
  have := pow_le_pow_right₀ hR hkl
  exact ⟨a0, b0, h1.trans (by gcongr), h2.trans (by gcongr)⟩

private theorem sub_le_of_le_pow {R a b : ℝ} {k : ℕ} (hR : 1 ≤ R) (b0 : 0 ≤ b)
    (h : b ≤ R ^ k * a) : b - a ≤ k * Real.log R * b := by
  have hR0 : 0 < R := by linarith
  have e : R ^ k = Real.exp (k * Real.log R) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hR0, Real.rpow_natCast]
  have h1 : Real.exp (-(k * Real.log R)) * b ≤ a := by
    rw [Real.exp_neg, ← e, inv_mul_eq_div, div_le_iff₀ (by positivity), mul_comm a]
    exact h
  have h2 := Real.add_one_le_exp (-(k * Real.log R))
  nlinarith [mul_le_mul_of_nonneg_right h2 b0]

theorem Near.abs_sub_le {R a b : ℝ} {k : ℕ} (hR : 1 ≤ R) (h : Near R k a b) :
    |b - a| ≤ k * Real.log R * (a + b) := by
  obtain ⟨a0, b0, h1, h2⟩ := h
  have hl : 0 ≤ k * Real.log R := mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg hR)
  have k1 := sub_le_of_le_pow hR b0 h2
  have k2 := sub_le_of_le_pow hR a0 h1
  have p1 := mul_nonneg hl a0
  have p2 := mul_nonneg hl b0
  rw [abs_le]
  constructor <;> linarith

/-! ### Logarithmic differences of the loop integrands -/

section kinds

variable {s₁ s₂ s₃ x y a b : ℝ}

private theorem near_affine {X : ℝ} (hX : 0 ≤ X) (ha : 0 < a) (hab : a ≤ b) :
    Near (b / a) 2 (1 + a ^ 2 * X) (1 + b ^ 2 * X) := by
  have hb : 0 < b := ha.trans_le hab
  have h1 : 1 ≤ b / a := (one_le_div ha).2 hab
  have h2 : 1 ≤ (b / a) ^ 2 := one_le_pow₀ h1
  have h3 : a ^ 2 ≤ b ^ 2 := by gcongr
  have h4 : (b / a) ^ 2 * a ^ 2 = b ^ 2 := by field_simp
  have p1 : 0 ≤ a ^ 2 * X := by positivity
  have p2 : 0 ≤ b ^ 2 * X := by positivity
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right h3 hX
    nlinarith
  · rw [mul_add, ← mul_assoc, h4]
    linarith

private theorem near_denA (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ 1 - x - y) (ha : 0 < a) (hab : a ≤ b) :
    Near (b / a) 2 (denA (a ^ 2 * s₁) (a ^ 2 * s₂) (a ^ 2 * s₃) x y)
      (denA (b ^ 2 * s₁) (b ^ 2 * s₂) (b ^ 2 * s₃) x y) := by
  have e : ∀ c : ℝ, denA (c ^ 2 * s₁) (c ^ 2 * s₂) (c ^ 2 * s₃) x y =
      1 + c ^ 2 * (s₁ * (x * y) + s₂ * (x * (1 - x - y)) + s₃ * (y * (1 - x - y))) := fun c => by
    unfold denA; ring
  rw [e, e]
  exact near_affine (by positivity) ha hab

private theorem near_denB (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ 1 - x - y) (ha : 0 < a) (hab : a ≤ b) :
    Near (b / a) 2 (denB (a ^ 2 * s₁) (a ^ 2 * s₂) x y)
      (denB (b ^ 2 * s₁) (b ^ 2 * s₂) x y) := by
  have e : ∀ c : ℝ, denB (c ^ 2 * s₁) (c ^ 2 * s₂) x y =
      1 + c ^ 2 * (s₁ * (x * (1 - x)) + s₂ * (y * (1 - y))) := fun c => by
    unfold denB; ring
  have hx1 : 0 ≤ 1 - x := by linarith
  have hy1 : 0 ≤ 1 - y := by linarith
  rw [e, e]
  exact near_affine (by positivity) ha hab

private theorem near_pow (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    Near (b / a) n (a ^ n) (b ^ n) := by
  have hb : 0 < b := ha.trans_le hab
  have h1 : 1 ≤ b / a := (one_le_div ha).2 hab
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · calc a ^ n ≤ b ^ n := by gcongr
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)
  · rw [div_pow, div_mul_cancel₀ _ (by positivity)]

/-- A power of the scale divided by a product of up to three denominators. -/
private theorem piece {A₁ A₂ B₁ B₂ C₁ C₂ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hA : Near (b / a) 2 A₁ A₂)
    (hB : Near (b / a) 2 B₁ B₂) (hC : Near (b / a) 2 C₁ C₂) (a1 : 1 ≤ A₁) (a2 : 1 ≤ A₂)
    (b1 : 1 ≤ B₁) (b2 : 1 ≤ B₂) (c1 : 1 ≤ C₁) (c2 : 1 ≤ C₂) :
    |b ^ 6 * (A₂ * B₂ * C₂)⁻¹ - a ^ 6 * (A₁ * B₁ * C₁)⁻¹| ≤ 12 * Real.log (b / a) *
      (a ^ 6 * (A₁ * B₁ * C₁)⁻¹ + b ^ 6 * (A₂ * B₂ * C₂)⁻¹) := by
  have h1 : 1 ≤ b / a := (one_le_div ha).2 hab
  have h0 := zero_le_one.trans h1
  have h := ((near_pow ha hab 6).mul h0 (((hA.mul h0 hB).mul h0 hC).inv (by positivity)
    (by positivity))).abs_sub_le h1
  rwa [show ((6 + (2 + 2 + 2) : ℕ) : ℝ) = 12 by norm_num] at h

private theorem piece₂ {A₁ A₂ B₁ B₂ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hA : Near (b / a) 2 A₁ A₂)
    (hB : Near (b / a) 2 B₁ B₂) (a1 : 1 ≤ A₁) (a2 : 1 ≤ A₂) (b1 : 1 ≤ B₁) (b2 : 1 ≤ B₂) :
    |b ^ 4 * (A₂ * B₂)⁻¹ - a ^ 4 * (A₁ * B₁)⁻¹| ≤ 12 * Real.log (b / a) *
      (a ^ 4 * (A₁ * B₁)⁻¹ + b ^ 4 * (A₂ * B₂)⁻¹) := by
  have h1 : 1 ≤ b / a := (one_le_div ha).2 hab
  have h0 := zero_le_one.trans h1
  have h := (((near_pow ha hab 4).mul h0 ((hA.mul h0 hB).inv (by positivity)
    (by positivity))).mono h1 (by norm_num : 4 + (2 + 2) ≤ 12)).abs_sub_le h1
  rwa [Nat.cast_ofNat] at h

private theorem one_piece {c C g h N : ℝ} (hc : |c| ≤ C) (hgh : |h - g| ≤ N * (g + h)) :
    |c * h - c * g| ≤ N * (C * g + C * h) := by
  rw [← mul_sub, abs_mul]
  calc _ ≤ C * (N * (g + h)) := mul_le_mul hc hgh (abs_nonneg _) ((abs_nonneg _).trans hc)
    _ = _ := by ring

variable (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 ≤ x) (hy : 0 ≤ y)
  (hz : 0 ≤ 1 - x - y) (ha : 0 < a) (hab : a ≤ b)

include h1 h2 h3 hx hy hz ha hab

private theorem abs_loopP_sub_le :
    |b ^ 4 * loopP (b ^ 2 * s₁) (b ^ 2 * s₂) (b ^ 2 * s₃) x y -
        a ^ 4 * loopP (a ^ 2 * s₁) (a ^ 2 * s₂) (a ^ 2 * s₃) x y| ≤ 12 * Real.log (b / a) *
      (a ^ 4 * boundP (a ^ 2 * s₁) (a ^ 2 * s₂) (a ^ 2 * s₃) x y +
        b ^ 4 * boundP (b ^ 2 * s₁) (b ^ 2 * s₂) (b ^ 2 * s₃) x y) := by
  have nA := near_denA h1 h3 h2 hx hy hz ha hab
  have nB := near_denB h3 h2 hx hy hz ha hab
  have oA : ∀ c : ℝ, 1 ≤ denA (c ^ 2 * s₁) (c ^ 2 * s₃) (c ^ 2 * s₂) x y := fun c =>
    one_le_denA (by positivity) (by positivity) (by positivity) hx hy hz
  have oB : ∀ c : ℝ, 1 ≤ denB (c ^ 2 * s₃) (c ^ 2 * s₂) x y := fun c =>
    one_le_denB (by positivity) (by positivity) hx hy hz
  have p1 := one_piece (c := -16 * x * (1 - x - y)) (C := 16 * (x * (1 - x - y)))
    (by rw [show -16 * x * (1 - x - y) = -(16 * (x * (1 - x - y))) by ring, abs_neg,
      abs_of_nonneg (by positivity)]) (piece₂ ha hab nA nA (oA a) (oA b) (oA a) (oA b))
  have p2 := one_piece (c := -(16 * (x * y) * ((1 - 2 * x) * (1 - 2 * y)))) (C := 16 * (x * y))
    (by
      rw [abs_neg]
      exact abs_mul_le_of_abs_le_one (by positivity) (abs_node_le hx hy hz))
    (piece₂ ha hab nA nB (oA a) (oA b) (oB a) (oB b))
  refine (le_of_eq ?_).trans (((abs_add_le _ _).trans (add_le_add p1 p2)).trans_eq ?_)
  · congr 1
    unfold loopP
    ring
  · unfold boundP
    ring

private theorem abs_loopQ_sub_le :
    |b ^ 4 * loopQ (b ^ 2 * s₁) (b ^ 2 * s₂) (b ^ 2 * s₃) x y -
        a ^ 4 * loopQ (a ^ 2 * s₁) (a ^ 2 * s₂) (a ^ 2 * s₃) x y| ≤ 12 * Real.log (b / a) *
      (a ^ 4 * boundQ (a ^ 2 * s₁) (a ^ 2 * s₂) (a ^ 2 * s₃) x y +
        b ^ 4 * boundQ (b ^ 2 * s₁) (b ^ 2 * s₂) (b ^ 2 * s₃) x y) := by
  have nA := near_denA h3 h1 h2 hx hy hz ha hab
  have nB := near_denB h1 h2 hx hy hz ha hab
  have oA : ∀ c : ℝ, 1 ≤ denA (c ^ 2 * s₃) (c ^ 2 * s₁) (c ^ 2 * s₂) x y := fun c =>
    one_le_denA (by positivity) (by positivity) (by positivity) hx hy hz
  have oB : ∀ c : ℝ, 1 ≤ denB (c ^ 2 * s₁) (c ^ 2 * s₂) x y := fun c =>
    one_le_denB (by positivity) (by positivity) hx hy hz
  have hl : 0 ≤ 12 * Real.log (b / a) :=
    mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div ha).2 hab))
  -- the part with a momentum in the numerator
  have hq : ∀ c : ℝ, 0 ≤ c → |x * y * (1 - x - y) * (s₁ - s₂ + s₃)| * (c ^ 6 *
      (denA (c ^ 2 * s₃) (c ^ 2 * s₁) (c ^ 2 * s₂) x y *
        denA (c ^ 2 * s₃) (c ^ 2 * s₁) (c ^ 2 * s₂) x y *
        denA (c ^ 2 * s₃) (c ^ 2 * s₁) (c ^ 2 * s₂) x y)⁻¹) ≤
      c ^ 4 * (denA (c ^ 2 * s₃) (c ^ 2 * s₁) (c ^ 2 * s₂) x y ^ 2)⁻¹ := by
    intro c hc
    have hS : |x * y * (1 - x - y) * (s₁ - s₂ + s₃)| * c ^ 2 ≤
        denA (c ^ 2 * s₃) (c ^ 2 * s₁) (c ^ 2 * s₂) x y := by
      have a1 := mul_nonneg (mul_nonneg (sq_nonneg c) h1) (mul_nonneg hx hz)
      have a2 := mul_nonneg (mul_nonneg (sq_nonneg c) h2) (mul_nonneg hy hz)
      have a3 := mul_nonneg (mul_nonneg (sq_nonneg c) h3) (mul_nonneg hx hy)
      have b1 := mul_le_of_le_one_right a1 (by linarith : y ≤ 1)
      have b2 := mul_le_of_le_one_right a2 (by linarith : x ≤ 1)
      have b3 := mul_le_of_le_one_right a3 (by linarith : 1 - x - y ≤ 1)
      have c1 := mul_nonneg a1 hy
      have c2 := mul_nonneg a2 hx
      have c3 := mul_nonneg a3 hz
      rw [← abs_of_nonneg (sq_nonneg c), ← abs_mul, abs_of_nonneg (sq_nonneg c)]
      unfold denA
      rw [abs_le]
      constructor <;> linarith
    have hA := oA c
    generalize denA (c ^ 2 * s₃) (c ^ 2 * s₁) (c ^ 2 * s₂) x y = A at *
    have hA0 : 0 < A := by linarith
    calc _ = (|x * y * (1 - x - y) * (s₁ - s₂ + s₃)| * c ^ 2) * (c ^ 4 * (A * A * A)⁻¹) := by ring
      _ ≤ A * (c ^ 4 * (A * A * A)⁻¹) := by gcongr
      _ = _ := by field_simp
  have p1 := one_piece (c := -(32 * ((x + y) * (1 - x - y))) * (1 - 2 * x) *
      (x * y * (1 - x - y) * (s₁ - s₂ + s₃)))
    (C := 32 * ((x + y) * (1 - x - y)) * |x * y * (1 - x - y) * (s₁ - s₂ + s₃)|)
    (by
      rw [abs_mul]
      gcongr
      rw [neg_mul, abs_neg]
      exact abs_mul_le_of_abs_le_one (by positivity) (abs_one_sub_two_mul_le hx (by linarith)))
    (piece ha hab nA nA nA (oA a) (oA b) (oA a) (oA b) (oA a) (oA b))
  have p1' : 12 * Real.log (b / a) *
      (32 * ((x + y) * (1 - x - y)) * |x * y * (1 - x - y) * (s₁ - s₂ + s₃)| * (a ^ 6 *
        (denA (a ^ 2 * s₃) (a ^ 2 * s₁) (a ^ 2 * s₂) x y *
          denA (a ^ 2 * s₃) (a ^ 2 * s₁) (a ^ 2 * s₂) x y *
          denA (a ^ 2 * s₃) (a ^ 2 * s₁) (a ^ 2 * s₂) x y)⁻¹) +
        32 * ((x + y) * (1 - x - y)) * |x * y * (1 - x - y) * (s₁ - s₂ + s₃)| * (b ^ 6 *
        (denA (b ^ 2 * s₃) (b ^ 2 * s₁) (b ^ 2 * s₂) x y *
          denA (b ^ 2 * s₃) (b ^ 2 * s₁) (b ^ 2 * s₂) x y *
          denA (b ^ 2 * s₃) (b ^ 2 * s₁) (b ^ 2 * s₂) x y)⁻¹)) ≤
      12 * Real.log (b / a) * (32 * ((x + y) * (1 - x - y)) *
          (a ^ 4 * (denA (a ^ 2 * s₃) (a ^ 2 * s₁) (a ^ 2 * s₂) x y ^ 2)⁻¹) +
        32 * ((x + y) * (1 - x - y)) *
          (b ^ 4 * (denA (b ^ 2 * s₃) (b ^ 2 * s₁) (b ^ 2 * s₂) x y ^ 2)⁻¹)) := by
    refine mul_le_mul_of_nonneg_left ?_ hl
    rw [mul_assoc _ |_|, mul_assoc _ |_|]
    have k0 : 0 ≤ 32 * ((x + y) * (1 - x - y)) := by positivity
    exact add_le_add (mul_le_mul_of_nonneg_left (hq a ha.le) k0)
      (mul_le_mul_of_nonneg_left (hq b (ha.trans_le hab).le) k0)
  have p2 := one_piece (c := -(32 * ((x + y) * (1 - x - y)) * ((1 - x) * x)))
    (C := 32 * ((x + y) * (1 - x - y)))
    (by
      rw [abs_neg]
      refine abs_mul_le_of_abs_le_one (by positivity) ?_
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith) (piece₂ ha hab nA nA (oA a) (oA b) (oA a) (oA b))
  have p3 := one_piece (c := -(32 * (x * y) * ((1 - 2 * x) * (1 - 2 * y)))) (C := 32 * (x * y))
    (by
      rw [abs_neg]
      exact abs_mul_le_of_abs_le_one (by positivity) (abs_node_le hx hy hz))
    (piece₂ ha hab nA nB (oA a) (oA b) (oB a) (oB b))
  refine (le_of_eq ?_).trans (((abs_add_three _ _ _).trans
    (add_le_add (add_le_add (p1.trans p1') p2) p3)).trans_eq ?_)
  · congr 1
    unfold loopQ
    ring
  · unfold boundQ
    ring

private theorem abs_loopR_sub_le :
    |b ^ 6 * loopR (b ^ 2 * s₁) (b ^ 2 * s₂) (b ^ 2 * s₃) x y -
        a ^ 6 * loopR (a ^ 2 * s₁) (a ^ 2 * s₂) (a ^ 2 * s₃) x y| ≤ 12 * Real.log (b / a) *
      (a ^ 6 * boundR (a ^ 2 * s₁) (a ^ 2 * s₂) (a ^ 2 * s₃) x y +
        b ^ 6 * boundR (b ^ 2 * s₁) (b ^ 2 * s₂) (b ^ 2 * s₃) x y) := by
  have nA := near_denA h1 h3 h2 hx hy hz ha hab
  have oA : ∀ c : ℝ, 1 ≤ denA (c ^ 2 * s₁) (c ^ 2 * s₃) (c ^ 2 * s₂) x y := fun c =>
    one_le_denA (by positivity) (by positivity) (by positivity) hx hy hz
  have p := one_piece (c := 64 * (x * y ^ 2 * (1 - x - y)) * ((1 - 2 * x) * -(1 - y)))
    (C := 64 * (x * y ^ 2 * (1 - x - y)))
    (abs_mul_le_of_abs_le_one (by positivity) (abs_mul_le_one
      (abs_one_sub_two_mul_le hx (by linarith)) (abs_le.2 ⟨by linarith, by linarith⟩)))
    (piece ha hab nA nA nA (oA a) (oA b) (oA a) (oA b) (oA a) (oA b))
  refine (le_of_eq ?_).trans (p.trans_eq ?_)
  · congr 1
    unfold loopR
    ring
  · unfold boundR
    ring

private theorem abs_loopS_sub_le :
    |b ^ 6 * loopS (b ^ 2 * s₁) (b ^ 2 * s₂) (b ^ 2 * s₃) x y -
        a ^ 6 * loopS (a ^ 2 * s₁) (a ^ 2 * s₂) (a ^ 2 * s₃) x y| ≤ 12 * Real.log (b / a) *
      (a ^ 6 * boundS (a ^ 2 * s₁) (a ^ 2 * s₂) (a ^ 2 * s₃) x y +
        b ^ 6 * boundS (b ^ 2 * s₁) (b ^ 2 * s₂) (b ^ 2 * s₃) x y) := by
  have nA := near_denA h3 h1 h2 hx hy hz ha hab
  have nB := near_denB h1 h2 hx hy hz ha hab
  have oA : ∀ c : ℝ, 1 ≤ denA (c ^ 2 * s₃) (c ^ 2 * s₁) (c ^ 2 * s₂) x y := fun c =>
    one_le_denA (by positivity) (by positivity) (by positivity) hx hy hz
  have oB : ∀ c : ℝ, 1 ≤ denB (c ^ 2 * s₁) (c ^ 2 * s₂) x y := fun c =>
    one_le_denB (by positivity) (by positivity) hx hy hz
  have p := one_piece (c := 32 * (x ^ 2 * y ^ 2) * -((1 - 2 * x) * (1 - 2 * y)))
    (C := 32 * (x ^ 2 * y ^ 2))
    (abs_mul_le_of_abs_le_one (by positivity) (by rw [abs_neg]; exact abs_node_le hx hy hz))
    (piece ha hab nA nA nB (oA a) (oA b) (oA a) (oA b) (oB a) (oB b))
  refine (le_of_eq ?_).trans (p.trans_eq ?_)
  · congr 1
    unfold loopS
    ring
  · unfold boundS
    ring

private theorem abs_loopT_sub_le :
    |b ^ 6 * loopT (b ^ 2 * s₁) (b ^ 2 * s₂) (b ^ 2 * s₃) x y -
        a ^ 6 * loopT (a ^ 2 * s₁) (a ^ 2 * s₂) (a ^ 2 * s₃) x y| ≤ 12 * Real.log (b / a) *
      (a ^ 6 * boundT (a ^ 2 * s₁) (a ^ 2 * s₂) (a ^ 2 * s₃) x y +
        b ^ 6 * boundT (b ^ 2 * s₁) (b ^ 2 * s₂) (b ^ 2 * s₃) x y) := by
  have nA := near_denA h1 h3 h2 hx hy hz ha hab
  have oA : ∀ c : ℝ, 1 ≤ denA (c ^ 2 * s₁) (c ^ 2 * s₃) (c ^ 2 * s₂) x y := fun c =>
    one_le_denA (by positivity) (by positivity) (by positivity) hx hy hz
  have hc : |64 * (x * y * (1 - x - y)) *
      ((2 * x - 1) * y ^ 2 + x * y * (2 * x - 3) + x * (1 - x) + y)| ≤
      64 * (x * y * (1 - x - y) * (y * (x + (1 - x - y)) + x * (1 - x - y))) := by
    have p0 : 0 ≤ x * y * (1 - x - y) := by positivity
    have hP0 : 0 ≤ (2 * x - 1) * y ^ 2 + x * y * (2 * x - 3) + x * (1 - x) + y := by
      have e : (2 * x - 1) * y ^ 2 + x * y * (2 * x - 3) + x * (1 - x) + y =
          x * y * (x + y) + y * (1 - x - y) + x * (1 - x - y) * (1 - y) := by ring
      rw [e]
      have : 0 ≤ 1 - y := by linarith
      positivity
    have hP1 : (2 * x - 1) * y ^ 2 + x * y * (2 * x - 3) + x * (1 - x) + y ≤
        y * (x + (1 - x - y)) + x * (1 - x - y) := by nlinarith
    rw [abs_of_nonneg (by positivity), mul_assoc]
    gcongr
  have p := one_piece hc (piece ha hab nA nA nA (oA a) (oA b) (oA a) (oA b) (oA a) (oA b))
  refine (le_of_eq ?_).trans (p.trans_eq ?_)
  · congr 1
    unfold loopT
    ring
  · unfold boundT
    ring

private theorem abs_loopU_sub_le :
    |b ^ 6 * loopU (b ^ 2 * s₁) (b ^ 2 * s₂) (b ^ 2 * s₃) x y -
        a ^ 6 * loopU (a ^ 2 * s₁) (a ^ 2 * s₂) (a ^ 2 * s₃) x y| ≤ 12 * Real.log (b / a) *
      (a ^ 6 * boundU (a ^ 2 * s₁) (a ^ 2 * s₂) (a ^ 2 * s₃) x y +
        b ^ 6 * boundU (b ^ 2 * s₁) (b ^ 2 * s₂) (b ^ 2 * s₃) x y) := by
  have nA := near_denA h3 h1 h2 hx hy hz ha hab
  have nB := near_denB h1 h2 hx hy hz ha hab
  have oA : ∀ c : ℝ, 1 ≤ denA (c ^ 2 * s₃) (c ^ 2 * s₁) (c ^ 2 * s₂) x y := fun c =>
    one_le_denA (by positivity) (by positivity) (by positivity) hx hy hz
  have oB : ∀ c : ℝ, 1 ≤ denB (c ^ 2 * s₁) (c ^ 2 * s₂) x y := fun c =>
    one_le_denB (by positivity) (by positivity) hx hy hz
  have hc : |16 * (x * y * (1 - x - y)) * ((1 - 2 * x) * (1 - 2 * y) * -(x - y))| ≤
      16 * (x * y * (1 - x - y)) :=
    abs_mul_le_of_abs_le_one (by positivity)
      (abs_mul_le_one (abs_node_le hx hy hz) (abs_le.2 ⟨by linarith, by linarith⟩))
  have p1 := one_piece hc (piece ha hab nA nA nB (oA a) (oA b) (oA a) (oA b) (oB a) (oB b))
  have p2 := one_piece hc (piece ha hab nA nB nB (oA a) (oA b) (oB a) (oB b) (oB a) (oB b))
  refine (le_of_eq ?_).trans (((abs_add_le _ _).trans (add_le_add p1 p2)).trans_eq ?_)
  · congr 1
    unfold loopU
    ring
  · unfold boundU
    ring

/-- The logarithmic differences in the scale of the loop integrands are bounded by the same bounds
as the loop integrands. -/
theorem abs_loopInt_sub_le (i : Fin 12) :
    |b ^ electronPow i * loopInt (b ^ 2 * s₁) (b ^ 2 * s₂) (b ^ 2 * s₃) x y i -
        a ^ electronPow i * loopInt (a ^ 2 * s₁) (a ^ 2 * s₂) (a ^ 2 * s₃) x y i| ≤
      12 * Real.log (b / a) *
        (a ^ electronPow i * loopBound (a ^ 2 * s₁) (a ^ 2 * s₂) (a ^ 2 * s₃) x y i +
          b ^ electronPow i * loopBound (b ^ 2 * s₁) (b ^ 2 * s₂) (b ^ 2 * s₃) x y i) := by
  fin_cases i
  · exact abs_loopP_sub_le h1 h2 h3 hx hy hz ha hab
  · exact abs_loopP_sub_le h1 h3 h2 hx hy hz ha hab
  · exact abs_loopQ_sub_le h1 h2 h3 hx hy hz ha hab
  · exact abs_loopQ_sub_le h1 h3 h2 hx hy hz ha hab
  · exact abs_loopR_sub_le h1 h2 h3 hx hy hz ha hab
  · exact abs_loopR_sub_le h3 h1 h2 hx hy hz ha hab
  · exact abs_loopR_sub_le h1 h3 h2 hx hy hz ha hab
  · exact abs_loopS_sub_le h3 h2 h1 hx hy hz ha hab
  · exact abs_loopS_sub_le h1 h2 h3 hx hy hz ha hab
  · exact abs_loopT_sub_le h1 h2 h3 hx hy hz ha hab
  · refine le_trans (le_of_eq ?_) (abs_loopU_sub_le h1 h3 h2 hx hy hz ha hab)
    change |b ^ 6 * -loopU _ _ _ x y - a ^ 6 * -loopU _ _ _ x y| = _
    rw [mul_neg, mul_neg, ← neg_sub', abs_neg]
  · exact abs_loopU_sub_le h1 h2 h3 hx hy hz ha hab

end kinds

/-! ### The loop functions -/

private theorem thirdSq_dil (y Q₁ Q₂ t : ℝ) :
    thirdSq (y * Q₁) (y * Q₂) t = y ^ 2 * thirdSq Q₁ Q₂ t := by unfold thirdSq; ring

/-- The logarithmic differences in the scale of the loop functions. -/
theorem abs_loopFun_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {q : ℝ × ℝ × ℝ} (hq : q ∈ domain)
    (i : Fin 12) :
    |b ^ electronPow i * loopFun (b * q.1) (b * q.2.1) q.2.2 i -
        a ^ electronPow i * loopFun (a * q.1) (a * q.2.1) q.2.2 i| ≤ 12 * Real.log (b / a) *
      (a ^ electronPow i * boundFun (a * q.1) (a * q.2.1) q.2.2 i +
        b ^ electronPow i * boundFun (b * q.1) (b * q.2.1) q.2.2 i) := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨h1, h2, h3, -⟩ := hq
  have t0 := (thirdSq_pos h1 h2 h3).le
  have iI : ∀ c : ℝ, IntegrableOn (fun p : ℝ × ℝ => loopInt (c ^ 2 * q.1 ^ 2) (c ^ 2 * q.2.1 ^ 2)
      (c ^ 2 * thirdSq q.1 q.2.1 q.2.2) p.1 p.2 i) feynTri := fun c =>
    integrableOn_loopInt_of_nonneg (by positivity) (by positivity) (by positivity) i
  have iB : ∀ c : ℝ, IntegrableOn (fun p : ℝ × ℝ => loopBound (c ^ 2 * q.1 ^ 2)
      (c ^ 2 * q.2.1 ^ 2) (c ^ 2 * thirdSq q.1 q.2.1 q.2.2) p.1 p.2 i) feynTri := fun c =>
    integrableOn_loopBound (by positivity) (by positivity) (by positivity) i
  rw [loopFun_eq (mul_pos hb h1) (mul_pos hb h2) h3, loopFun_eq (mul_pos ha h1) (mul_pos ha h2) h3]
  unfold boundFun
  simp only [thirdSq_dil, mul_pow]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((iI b).const_mul _) ((iI a).const_mul _),
    ← integral_add ((iB a).const_mul _) ((iB b).const_mul _), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (G := ℝ)
    ((((iB a).const_mul _).add ((iB b).const_mul _)).const_mul _) ?_
  exact ae_restrict_of_forall_mem measurableSet_feynTri fun p hp =>
    abs_loopInt_sub_le (sq_nonneg _) (sq_nonneg _) t0 hp.1.le hp.2.1.le (by linarith [hp.2.2])
      ha hab i

/-! ### The majorants in units of the electron mass -/

/-- The majorant of `elKernel y`. -/
noncomputable def elMaj (y : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  y ^ 3 * ∑ i, growMaj (1 / 8) i (dil y q)

/-- The integral of the majorants at `y = 1`. -/
noncomputable def majTotal : ℝ := ∫ q in domain, ∑ i, growMaj (1 / 8) i q

private theorem integrableOn_sum_growMaj :
    IntegrableOn (fun q => ∑ i, growMaj (1 / 8) i q) domain :=
  integrable_finsetSum Finset.univ fun i _ => integrableOn_growMaj (by norm_num) le_rfl i

theorem integrableOn_elMaj {y : ℝ} (hy : 0 < y) : IntegrableOn (elMaj y) domain :=
  ((integrableOn_dil hy).2 integrableOn_sum_growMaj).const_mul _

/-- The integral of the majorant decreases linearly. -/
theorem integral_elMaj {y : ℝ} (hy : 0 < y) : ∫ q in domain, elMaj y q = y * majTotal := by
  unfold elMaj majTotal
  rw [integral_const_mul, setIntegral_dil hy (fun q => ∑ i, growMaj (1 / 8) i q)]
  ring

theorem majTotal_nonneg : 0 ≤ majTotal :=
  setIntegral_nonneg measurableSet_domain fun _ hq =>
    Finset.sum_nonneg fun i _ => growMaj_nonneg (by norm_num) i hq

theorem elMaj_nonneg {y : ℝ} (hy : 0 < y) {q : ℝ × ℝ × ℝ} (hq : q ∈ domain) : 0 ≤ elMaj y q :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
    growMaj_nonneg (by norm_num) i ((dil_mem hy).2 hq))

private theorem pow_mul_momentumWeight (y Q₁ Q₂ : ℝ) (i : Fin 12) :
    y ^ electronPow i * momentumWeight Q₁ Q₂ i =
      y ^ 4 * momentumWeight (y * Q₁) (y * Q₂) i := by
  have h : y ^ 6 * (Q₁ ^ 2 + Q₂ ^ 2) = y ^ 4 * ((y * Q₁) ^ 2 + (y * Q₂) ^ 2) := by ring
  have h' : y ^ 4 * (1 : ℝ) = y ^ 4 * 1 := rfl
  fin_cases i
  · exact h'
  · exact h'
  · exact h'
  · exact h'
  all_goals exact h

private theorem grow_le {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (Q₁ Q₂ : ℝ) :
    grow (1 / 8) Q₁ Q₂ ≤ y⁻¹ * grow (1 / 8) (y * Q₁) (y * Q₂) := by
  have h2 : y ^ 2 ≤ 1 := pow_le_one₀ hy.le hy1
  have h : 1 + Q₁ ^ 2 + Q₂ ^ 2 ≤ (y ^ 2)⁻¹ * (1 + (y * Q₁) ^ 2 + (y * Q₂) ^ 2) := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith
  have h1 : 1 ≤ (y ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 h2
  unfold grow
  calc _ ≤ ((y ^ 2)⁻¹ * (1 + (y * Q₁) ^ 2 + (y * Q₂) ^ 2)) ^ (1 / 8 : ℝ) := by gcongr
    _ = ((y ^ 2)⁻¹) ^ (1 / 8 : ℝ) * (1 + (y * Q₁) ^ 2 + (y * Q₂) ^ 2) ^ (1 / 8 : ℝ) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ ≤ ((y ^ 2)⁻¹) ^ (1 / 2 : ℝ) * (1 + (y * Q₁) ^ 2 + (y * Q₂) ^ 2) ^ (1 / 8 : ℝ) := by
        gcongr ?_ * _
        exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    _ = _ := by rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, Real.sqrt_sq hy.le]

/-- One term of the majorant. -/
private theorem term_le {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) {q : ℝ × ℝ × ℝ} (hq : q ∈ domain)
    (i : Fin 12) :
    (√(1 - q.2.2 ^ 2))⁻¹ * momentumWeight q.1 q.2.1 i *
        (y ^ electronPow i * boundFun (y * q.1) (y * q.2.1) q.2.2 i) * grow (1 / 8) q.1 q.2.1 ≤
      y ^ 3 * growMaj (1 / 8) i (dil y q) := by
  have b0 := boundFun_nonneg (mul_pos hy hq.1) (mul_pos hy hq.2.1) hq.2.2.1 i
  have w0 := momentumWeight_nonneg (y * q.1) (y * q.2.1) i
  calc _ = (√(1 - q.2.2 ^ 2))⁻¹ * (y ^ electronPow i * momentumWeight q.1 q.2.1 i) *
        boundFun (y * q.1) (y * q.2.1) q.2.2 i * grow (1 / 8) q.1 q.2.1 := by ring
    _ ≤ (√(1 - q.2.2 ^ 2))⁻¹ * (y ^ 4 * momentumWeight (y * q.1) (y * q.2.1) i) *
        boundFun (y * q.1) (y * q.2.1) q.2.2 i *
          (y⁻¹ * grow (1 / 8) (y * q.1) (y * q.2.1)) := by
        rw [pow_mul_momentumWeight]
        gcongr
        exact grow_le hy hy1 _ _
    _ = _ := by
        unfold growMaj dil
        field_simp

/-- **The bounds in units of the electron mass**: of the integrand, and of its differences as a
function of the logarithm of `y`. -/
theorem exists_elKernel_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ domain,
    (∀ y : ℝ, 0 < y → y ≤ 1 → |elKernel y q| * grow (1 / 8) q.1 q.2.1 ≤ C * elMaj y q) ∧
    ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 1 → |elKernel b q - elKernel a q| * grow (1 / 8) q.1 q.2.1 ≤
      C * Real.log (b / a) * (elMaj a q + elMaj b q) := by
  choose C hC h using fun i => exists_kernel_bound one_pos i
  have S0 : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC i
  refine ⟨12 * ∑ i, C i, by positivity, fun q hq => ?_⟩
  have g0 : 0 ≤ grow (1 / 8) q.1 q.2.1 := zero_le_one.trans (one_le_grow (by norm_num) _ _)
  -- a sum over the twelve terms with coefficients bounded by the bounds of the loop functions
  have key : ∀ (f F : Fin 12 → ℝ), (∀ i, |f i| ≤ F i) →
      |weight q.1 q.2.1 q.2.2 * ∑ i, kernel q.1 q.2.1 q.2.2 1 i * f i| * grow (1 / 8) q.1 q.2.1 ≤
      (∑ i, C i) * ∑ i, (√(1 - q.2.2 ^ 2))⁻¹ * momentumWeight q.1 q.2.1 i * F i *
        grow (1 / 8) q.1 q.2.1 := by
    intro f F hf
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) g0).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have w0 := momentumWeight_nonneg q.1 q.2.1 i
    have F0 : 0 ≤ F i := (abs_nonneg _).trans (hf i)
    have c1 : C i ≤ ∑ j, C j := Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
    have k := h i _ _ _ hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
    rw [← mul_assoc, abs_mul]
    calc _ ≤ C i * ((√(1 - q.2.2 ^ 2))⁻¹ * momentumWeight q.1 q.2.1 i) * F i *
          grow (1 / 8) q.1 q.2.1 := by
          gcongr
          · have := hC i
            positivity
          · exact hf i
      _ ≤ (∑ j, C j) * ((√(1 - q.2.2 ^ 2))⁻¹ * momentumWeight q.1 q.2.1 i) * F i *
          grow (1 / 8) q.1 q.2.1 := by gcongr
      _ = _ := by ring
  have hterm : ∀ y : ℝ, 0 < y → y ≤ 1 → ∑ i, (√(1 - q.2.2 ^ 2))⁻¹ * momentumWeight q.1 q.2.1 i *
      (y ^ electronPow i * boundFun (y * q.1) (y * q.2.1) q.2.2 i) * grow (1 / 8) q.1 q.2.1 ≤
      elMaj y q := fun y hy hy1 => by
    rw [elMaj, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => term_le hy hy1 hq i
  constructor
  · intro y hy hy1
    have M0 := elMaj_nonneg hy hq
    refine (key _ (fun i => y ^ electronPow i * boundFun (y * q.1) (y * q.2.1) q.2.2 i)
      fun i => ?_).trans ?_
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      gcongr
      exact abs_loopFun_le (mul_pos hy hq.1) (mul_pos hy hq.2.1) hq.2.2.1 i
    · have := mul_le_mul_of_nonneg_left (hterm y hy hy1) S0
      have := mul_nonneg S0 M0
      linarith
  · intro a b ha hab hb1
    have hb := ha.trans_le hab
    have L0 : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).2 hab)
    have e : elKernel b q - elKernel a q = weight q.1 q.2.1 q.2.2 *
        ∑ i, kernel q.1 q.2.1 q.2.2 1 i *
          (b ^ electronPow i * loopFun (b * q.1) (b * q.2.1) q.2.2 i -
            a ^ electronPow i * loopFun (a * q.1) (a * q.2.1) q.2.2 i) := by
      unfold elKernel
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      simp only [mul_sub]
    rw [e]
    refine (key _ _ fun i => abs_loopFun_sub_le ha hab hq i).trans ?_
    have t := mul_le_mul_of_nonneg_left (add_le_add (hterm a ha (hab.trans hb1)) (hterm b hb hb1))
      (mul_nonneg (mul_nonneg S0 (by norm_num : (0 : ℝ) ≤ 12)) L0)
    refine (le_of_eq ?_).trans (t.trans_eq (by ring))
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

end QED.TotalProof.Lbl

end
