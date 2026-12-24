/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H2Terms
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Tactic.FieldSimp

/-!
# Three special pieces of group zero

* `h2_N_u`: the quotient `u / (u - b) * N`, whose removable singularity `b` moves with `t`;
* `h2_flat_kerL`: the product `t / (t + τ) * u / (u + a) * L`, which does not decay for `t → ∞`;
* `h2_flat_pole`: the difference quotient of `L` on the pole line `u = a`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology QED.Polylog
open QED.ThreeLoopE.I1UData (D h2_D_lip h2_D_continuous)

namespace QED.ThreeLoopE

variable {p q : ℝ}

/-- The product of two square roots of weights, from the square. -/
theorem h2_le_of_sq {w K x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hK : 0 ≤ K)
    (h : w ^ 2 ≤ K * (h2W x)⁻¹ * (h2W y)⁻¹) :
    |w| ≤ √K * h2W x ^ (-(1 / 2) : ℝ) * h2W y ^ (-(1 / 2) : ℝ) := by
  have hx' := h2W_pos hx
  have hy' := h2W_pos hy
  have e (z : ℝ) (hz : 0 < z) : (z ^ (-(1 / 2) : ℝ)) ^ 2 = z⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hz.le, ← rpow_neg_one]; norm_num
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt hK, e _ hx', e _ hy']
  exact h

theorem h2_log_sq {z : ℝ} (hz : 0 < z) : log z ^ 2 ≤ (z - 1) ^ 2 / z := by
  have h := h2_abs_log_le hz
  have h1 : (z ^ (-(1 / 2) : ℝ)) ^ 2 = z⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hz.le, ← rpow_neg_one]; norm_num
  calc log z ^ 2 = |log z| ^ 2 := (sq_abs _).symm
    _ ≤ (|z - 1| * z ^ (-(1 / 2) : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, h1, sq_abs, div_eq_mul_inv]

/-! ### The moving removable singularity -/

/-- `(u + c₃) t`. -/
def h2C (p t u : ℝ) : ℝ := u * t + p * t + p + 1

/-- The constant `k`. -/
noncomputable def h2K (p q t : ℝ) : ℝ :=
  (p * q * t + p * q + p * t + p + q) / ((p * t + p + 1) * (1 + q))

/-- The zero `b` of `N`. -/
noncomputable def h2B (p q t : ℝ) : ℝ := q * (p * t + p + 1) / t

/-- `(u + c₂) / (k (u + c₃))`. -/
noncomputable def h2Q (p q t u : ℝ) : ℝ := h2V p t u / (h2K p q t * h2C p t u)

/-- `k (u + c₃) / (u + c₄)`. -/
noncomputable def h2R' (p q t u : ℝ) : ℝ :=
  h2K p q t * ((1 + t) * (1 + q) * h2C p t u) / h2S p q t u

theorem h2C_pos (hp : 0 < p) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) : 0 < h2C p t u := by
  unfold h2C; positivity

theorem h2K_bds (hp : 0 < p) (hq : 0 < q) {t : ℝ} (ht : 0 < t) :
    (p * q + p + q) / ((p + 1) * (q + 1)) ≤ h2K p q t ∧ h2K p q t < 1 := by
  unfold h2K
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ p * t * (1 + q) := by positivity
    nlinarith
  · rw [div_lt_one (by positivity)]; nlinarith

theorem h2_Q_sub (hp : 0 < p) (hq : 0 < q) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    h2Q p q t u - 1 = (1 - h2K p q t) * (t * (u - h2B p q t)) / (h2K p q t * h2C p t u) := by
  have h1 := h2C_pos hp ht hu
  have h2 : 0 < h2K p q t := by unfold h2K; positivity
  have e : h2V p t u - h2K p q t * h2C p t u = (1 - h2K p q t) * (t * (u - h2B p q t)) := by
    unfold h2V h2C h2K h2B; field_simp; ring
  rw [← e, h2Q]
  field_simp

theorem h2_R_sub (hp : 0 < p) (hq : 0 < q) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    h2R' p q t u - h2R p q t u =
      -((1 - h2K p q t) * ((1 + t) * (1 + q) * (t * (u - h2B p q t))) / h2S p q t u) := by
  have e : h2V p t u - h2K p q t * h2C p t u = (1 - h2K p q t) * (t * (u - h2B p q t)) := by
    unfold h2V h2C h2K h2B; field_simp; ring
  have h1 := (h2S_pos hp hq ht hu).ne'
  rw [h2R, h2R', show (1 - h2K p q t) * ((1 + t) * (1 + q) * (t * (u - h2B p q t))) =
    (1 + t) * (1 + q) * ((1 - h2K p q t) * (t * (u - h2B p q t))) by ring, ← e]
  field_simp
  ring

theorem h2K_measurable : Measurable (h2K p q) := by unfold h2K; fun_prop

theorem h2B_measurable : Measurable (h2B p q) := by unfold h2B; fun_prop

theorem h2S_measurable : Measurable (Function.uncurry (h2S p q)) := by
  unfold h2S h2H Function.uncurry; fun_prop

/-- A bound for the constants. -/
theorem h2_E_pol (a b : ℝ) : H2Pol fun t => a + b * t⁻¹ :=
  (H2Pol.const a).add ((H2Pol.const b).mul .inv)

theorem h2B_eq {t : ℝ} (ht : 0 < t) : h2B p q t = q * p + q * (p + 1) * t⁻¹ := by
  unfold h2B; field_simp; ring

/-- The logarithmic part of `N / (u - b)`. -/
theorem h2_N1_u (hp : 0 < p) (hq : 0 < q) :
    H2Exp fun t u => u / (u - h2B p q t) * log (h2Q p q t u) := by
  set k₀ := (p * q + p + q) / ((p + 1) * (q + 1)) with hk₀
  have k0 : 0 < k₀ := by positivity
  have c0 : 0 < p / (p + 1) := by positivity
  have c1 : p / (p + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hk1 : k₀ < 1 := by rw [hk₀, div_lt_one (by positivity)]; nlinarith
  have hl0 : 0 < -log k₀ := neg_pos.2 (log_neg k0 hk1)
  have hK0 : 0 < (p / (p + 1))⁻¹ * k₀⁻¹ := by positivity
  have hm : Measurable (Function.uncurry fun t u => u / (u - h2B p q t) * log (h2Q p q t u)) := by
    unfold h2B h2Q h2V h2C h2K Function.uncurry; fun_prop
  refine h2_removable (Δ₁ := fun t => -log (h2K p q t)) (c := p)
    (K := (p / (p + 1))⁻¹ * k₀⁻¹ + -log k₀)
    (E := fun t => q * p + (q * (p + 1) + 1) * t⁻¹) hp hm
    (measurable_log.comp h2K_measurable).neg (h2_E_pol _ _) (fun t ht u hu => ?_)
    (fun t ht u hu => ?_) (fun t ht => ?_) fun t ht => ?_
  · obtain ⟨k1, k2⟩ := h2K_bds hp hq ht
    have k3 := k0.trans_le k1
    have h1 := h2C_pos hp ht hu
    have h2 := h2V_pos hp ht hu
    have h3 : p / (p + 1) ≤ h2Q p q t u := by
      rw [h2Q, div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : p * h2C p t u ≤ h2V p t u * (p + 1) := by
        unfold h2C h2V; nlinarith [mul_pos hu ht, mul_pos hp ht]
      have h5 : 0 < h2V p t u * (p + 1) := by positivity
      calc p * (h2K p q t * h2C p t u) = h2K p q t * (p * h2C p t u) := by ring
        _ ≤ 1 * (h2V p t u * (p + 1)) := by gcongr
        _ = _ := one_mul _
    have h4 := h2_log_lip c0 h3 c1
    rw [log_one, sub_zero] at h4
    have h5 : |h2Q p q t u - 1| ≤ k₀⁻¹ * |u - h2B p q t| / (u + p) := by
      rw [h2_Q_sub hp hq ht hu, abs_div, abs_mul, abs_mul, abs_of_pos ht,
        abs_of_pos (show 0 < 1 - h2K p q t by linarith),
        abs_of_pos (show 0 < h2K p q t * h2C p t u by positivity)]
      have h6 : t * (u + p) ≤ h2C p t u := by unfold h2C; linarith
      calc _ ≤ 1 * (t * |u - h2B p q t|) / (k₀ * (t * (u + p))) := by
            gcongr
            linarith
        _ = _ := by field_simp
    refine h4.trans ((mul_le_mul_of_nonneg_left h5 (by positivity)).trans ?_)
    rw [mul_div_assoc, mul_div_assoc, ← mul_assoc]
    gcongr
    linarith
  · obtain ⟨k1, k2⟩ := h2K_bds hp hq ht
    have k3 := k0.trans_le k1
    have h1 := h2C_pos hp ht hu
    have h2 := h2V_pos hp ht hu
    have e : log (h2Q p q t u) - -log (h2K p q t) = -log (h2C p t u / h2V p t u) := by
      rw [h2Q, log_div h2.ne' (by positivity), log_mul k3.ne' h1.ne', log_div h1.ne' h2.ne']
      ring
    have h3 : h2C p t u = h2V p t u + 1 := by unfold h2C h2V; ring
    have h4 : 1 ≤ h2C p t u / h2V p t u := by rw [one_le_div h2]; linarith
    rw [e, abs_neg, abs_of_nonneg (log_nonneg h4)]
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    have h5 : h2C p t u / h2V p t u - 1 = 1 / h2V p t u := by rw [h3]; field_simp; ring
    have h6 : u * t ≤ h2V p t u := by
      have : 0 < p * (1 + t) := by positivity
      unfold h2V; linarith
    calc _ ≤ 1 / (u * t) := by rw [h5]; gcongr
      _ = t⁻¹ / u := by field_simp
      _ ≤ _ := by
        have h7 : 0 < q * p + q * (p + 1) * t⁻¹ := by positivity
        gcongr
        linarith
  · have h7 : 0 < q * p + q * (p + 1) * t⁻¹ := by positivity
    have h8 := inv_pos.2 ht
    rw [h2B_eq ht]
    constructor <;> linarith
  · obtain ⟨k1, k2⟩ := h2K_bds hp hq ht
    have h3 := log_le_log k0 k1
    have h4 := log_neg (k0.trans_le k1) k2
    rw [abs_neg, abs_of_neg h4]
    linarith

/-- The dilogarithmic part of `N / (u - b)`. -/
theorem h2_N2_u (hp : 0 < p) (hq : 0 < q) :
    H2Exp fun t u => u / (u - h2B p q t) * (D (h2R' p q t u) - D (h2R p q t u)) := by
  set k₀ := (p * q + p + q) / ((p + 1) * (q + 1)) with hk₀
  set h₀ := 2 * p * q + 2 * p + q + 1 with hh₀
  set e₀ := p * (1 + q) / h₀ with he₀
  have k0 : 0 < k₀ := by positivity
  have hk1 : k₀ < 1 := by rw [hk₀, div_lt_one (by positivity)]; nlinarith
  have hh : 0 < h₀ := by positivity
  have hph : p * (1 + q) ≤ h₀ := by rw [hh₀]; nlinarith [mul_pos hp hq]
  have e0 : 0 < e₀ := by positivity
  have he1 : e₀ ≤ 1 := by rw [he₀, div_le_one hh]; exact hph
  set c := k₀ * e₀ with hc
  have c0 : 0 < c := by positivity
  have cle : c ≤ e₀ := mul_le_of_le_one_left e0.le hk1.le
  have clk : c ≤ k₀ := mul_le_of_le_one_right k0.le he1
  set Λ := 2 * c ^ (-(1 / 2) : ℝ) with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hD := h2_D_continuous.measurable
  have hm : Measurable (Function.uncurry fun t u =>
      u / (u - h2B p q t) * (D (h2R' p q t u) - D (h2R p q t u))) := by
    have h1 : Measurable (Function.uncurry (h2R p q)) := by
      unfold h2R h2S h2H h2V Function.uncurry; fun_prop
    have h2 : Measurable (Function.uncurry (h2R' p q)) := by
      unfold h2R' h2S h2H h2C h2K Function.uncurry; fun_prop
    have h3 : Measurable (Function.uncurry fun t u => u / (u - h2B p q t)) := by
      unfold h2B Function.uncurry; fun_prop
    exact h3.mul ((hD.comp h2).sub (hD.comp h1))
  -- the ratios stay away from zero
  have low {t u : ℝ} (ht : 0 < t) (hu : 0 < u) : e₀ ≤ h2R p q t u ∧ c ≤ h2R' p q t u := by
    have h1 := h2S_pos hp hq ht hu
    have h2 := h2V_pos hp ht hu
    have h3 : e₀ ≤ h2R p q t u := by
      rw [he₀, h2R, div_le_div_iff₀ hh h1]
      have h4 : h2H p q t ≤ h₀ * (1 + t) ^ 2 := by
        rw [h2H, hh₀]
        have : 0 ≤ (2 * p * q + 2 * p + q + 1) * t := by positivity
        have : 0 ≤ (p * q + p + q + 1) * t ^ 2 := by positivity
        have : 0 ≤ p * q + p + 1 := by positivity
        nlinarith
      have h5 : 0 ≤ u * (t * (1 + t) * (1 + q)) := by positivity
      have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ p * (1 + q) by positivity)
      have h7 := mul_le_mul_of_nonneg_right hph h5
      unfold h2S h2V
      linarith
    refine ⟨h3, ?_⟩
    obtain ⟨k1, k2⟩ := h2K_bds hp hq ht
    have k3 := k0.trans_le k1
    have h4 : h2K p q t * h2R p q t u ≤ h2R' p q t u := by
      rw [h2R, h2R', ← mul_div_assoc]
      have : h2V p t u ≤ h2C p t u := by unfold h2V h2C; linarith
      gcongr
    refine le_trans ?_ h4
    exact mul_le_mul k1 h3 e0.le k3.le
  refine h2_removable (Δ₁ := fun t => D (h2K p q t) - D 1) (c := p) (K := Λ)
    (E := fun t => q * p + (q * (p + 1) + 2 * Λ) * t⁻¹) hp hm
    ((hD.comp h2K_measurable).sub_const _) (h2_E_pol _ _) (fun t ht u hu => ?_)
    (fun t ht u hu => ?_) (fun t ht => ?_) fun t ht => ?_
  · obtain ⟨k1, k2⟩ := h2K_bds hp hq ht
    have k3 := k0.trans_le k1
    obtain ⟨l1, l2⟩ := low ht hu
    refine (h2_D_lip c0 l2 (cle.trans l1)).trans ?_
    rw [mul_div_assoc, ← hΛ]
    refine mul_le_mul_of_nonneg_left ?_ hΛ0.le
    have h1 := h2S_pos hp hq ht hu
    rw [h2_R_sub hp hq ht hu, abs_neg, abs_div, abs_of_pos h1, abs_mul, abs_mul, abs_mul t,
      abs_of_pos ht, abs_of_pos (show 0 < 1 - h2K p q t by linarith),
      abs_of_pos (show 0 < (1 + t) * (1 + q) by positivity)]
    have h6 : (1 + t) * (1 + q) * (t * (u + p)) ≤ h2S p q t u := by
      unfold h2S h2H; nlinarith [mul_pos hp hq, mul_pos ht hq, mul_pos hp ht]
    calc _ ≤ 1 * ((1 + t) * (1 + q) * (t * |u - h2B p q t|)) /
          ((1 + t) * (1 + q) * (t * (u + p))) := by
          gcongr
          linarith
      _ = _ := by field_simp
  · obtain ⟨k1, k2⟩ := h2K_bds hp hq ht
    have k3 := k0.trans_le k1
    obtain ⟨l1, l2⟩ := low ht hu
    have h1 := h2S_pos hp hq ht hu
    have h2 := h2_D_lip c0 l2 (clk.trans k1)
    have h3 := h2_D_lip c0 (cle.trans l1) (cle.trans he1)
    have h4 : (1 + t) * (1 + q) * (u * t) ≤ h2S p q t u := by
      have := h2H_pos hp hq ht
      unfold h2S; linarith
    have h5 : 0 < (1 + t) * (1 + q) := by positivity
    have b1 : |h2R' p q t u - h2K p q t| ≤ t⁻¹ / u := by
      have e : h2R' p q t u - h2K p q t = h2K p q t / h2S p q t u := by
        rw [h2R', div_sub' h1.ne']
        congr 1
        unfold h2S h2H h2C; ring
      rw [e, abs_of_pos (by positivity)]
      calc _ ≤ 1 / (1 * (u * t)) := by
            gcongr
            refine le_trans ?_ h4
            gcongr
            nlinarith [mul_pos ht hq]
        _ = _ := by field_simp
    have b2 : |h2R p q t u - 1| ≤ t⁻¹ / u := by
      have e : h2R p q t u - 1 = -(((1 + q) * t + q) / h2S p q t u) := by
        rw [h2R, div_sub_one h1.ne', ← neg_div]
        congr 1
        unfold h2S h2H h2V; ring
      rw [e, abs_neg, abs_of_pos (by positivity)]
      calc _ ≤ ((1 + t) * (1 + q)) / ((1 + t) * (1 + q) * (u * t)) := by
            gcongr
            linarith
        _ = _ := by field_simp
    have h7 : 0 < q * p + q * (p + 1) * t⁻¹ := by positivity
    have h8 : |D (h2R' p q t u) - D (h2R p q t u) - (D (h2K p q t) - D 1)| ≤
        Λ * (t⁻¹ / u) + Λ * (t⁻¹ / u) := by
      rw [show D (h2R' p q t u) - D (h2R p q t u) - (D (h2K p q t) - D 1) =
        (D (h2R' p q t u) - D (h2K p q t)) - (D (h2R p q t u) - D 1) by ring]
      refine (abs_sub _ _).trans (add_le_add (h2.trans ?_) (h3.trans ?_)) <;> gcongr
    refine h8.trans ?_
    calc _ = 2 * Λ * t⁻¹ / u := by ring
      _ ≤ _ := by gcongr; linarith
  · have h7 : 0 < q * p + q * (p + 1) * t⁻¹ := by positivity
    have h8 : 0 < 2 * Λ * t⁻¹ := by positivity
    rw [h2B_eq ht]
    constructor <;> linarith
  · obtain ⟨k1, k2⟩ := h2K_bds hp hq ht
    refine (h2_D_lip c0 (clk.trans k1) (cle.trans he1)).trans (mul_le_of_le_one_right hΛ0.le ?_)
    rw [abs_le]
    constructor <;> linarith [k0.trans_le k1]

/-! ### Two products that are flat for special reasons -/

/-- `S = t (1 + t) (1 + q) (u + p) + h2T`. -/
def h2T (p q t : ℝ) : ℝ := (p + 1) * (1 + q) * t + (p * q + p + q)

theorem h2S_eq (t u : ℝ) : h2S p q t u = t * (1 + t) * (1 + q) * (u + p) + h2T p q t := by
  unfold h2S h2H h2T; ring

theorem h2T_bds (hp : 0 < p) (hq : 0 < q) {t : ℝ} (ht : 0 < t) :
    0 < h2T p q t ∧ h2T p q t ≤ t * (1 + t) * (1 + q) * ((p + 1) / t) := by
  constructor
  · unfold h2T; positivity
  · have : t * (1 + t) * (1 + q) * ((p + 1) / t) = (1 + t) * (1 + q) * (p + 1) := by field_simp
    rw [this, h2T]; nlinarith

private theorem half_int : Integrable (fun x => h2W x ^ (-(1 / 2) : ℝ)) dlogMeasure :=
  h2W_integrable (by norm_num)

theorem h2_flat_kerL (hp : 0 < p) (hq : 0 < q) {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) :
    WexpFlat fun u t => t / (t + τ) * (u / (u + a) * log (h2S p q t u)) := by
  set Z : ℝ → ℝ → ℝ := fun u t => h2S p q t u / (t * (1 + t) * (1 + q) * (u + p)) with hZ
  set K := (p + 1) * (1 + (a * a)⁻¹) * (1 + (τ * τ)⁻¹) with hK
  have hS := (h2S_measurable (p := p) (q := q)).comp measurable_swap
  have h1 := h2Flat_raw (w := fun u t => t / (t + τ) * (u / (u + a)) * log (Z u t))
    (φ := fun _ => 1)
    (w₀ := fun _ => 0) (w₁ := fun _ => 0) (G := fun u => √K * h2W u ^ (-(1 / 2) : ℝ))
    (η := 1 / 2) (by norm_num) ?_ (classE_const 1) (integrable_zero _ _ _) (integrable_zero _ _ _)
    (half_int.const_mul _) fun u hu t ht => ?_
  · have t1 := wexpFlat_tensor (h2_classE_ker ha) ((h2_classE_ker hτ).mul
      (((classE_log_pow 1).add (h2_classE_log one_pos)).add (classE_const (log (1 + q)))))
    have t2 := wexpFlat_tensor ((h2_classE_ker ha).mul (h2_classE_log hp)) (h2_classE_ker hτ)
    refine ((t1.add t2).add h1).congr fun u hu t ht => ?_
    have hs := h2S_pos hp hq ht hu
    simp only [hZ, pow_one]
    rw [log_div hs.ne' (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      add_comm t 1]
    ring
  · have h2 : Measurable (Function.uncurry Z) := by
      refine Measurable.div hS ?_
      fun_prop
    refine Measurable.mul ?_ (measurable_log.comp h2)
    fun_prop
  · rw [ite_self, sub_zero]
    refine h2_le_of_sq hu ht (by positivity) ?_
    obtain ⟨r0, r1⟩ := h2T_bds hp hq ht
    have hs : 0 < t * (1 + t) * (1 + q) * (u + p) := by positivity
    have z1 : Z u t = 1 + h2T p q t / (t * (1 + t) * (1 + q) * (u + p)) := by
      simp only [hZ]; rw [h2S_eq]; field_simp
    have z2 : h2T p q t / (t * (1 + t) * (1 + q) * (u + p)) ≤ (p + 1) / (t * (u + p)) := by
      calc _ ≤ t * (1 + t) * (1 + q) * ((p + 1) / t) / (t * (1 + t) * (1 + q) * (u + p)) := by
            gcongr
        _ = _ := by field_simp
    have z3 : 0 < h2T p q t / (t * (1 + t) * (1 + q) * (u + p)) := by positivity
    have z4 : log (Z u t) ^ 2 ≤ (p + 1) / (t * (u + p)) := by
      refine (h2_log_sq (by rw [z1]; positivity)).trans (le_trans ?_ z2)
      rw [z1, add_sub_cancel_left, div_le_iff₀ (by positivity)]
      nlinarith
    have k1 := h2_ker_le ha ha hu
    have k2 := h2_ker_le hτ hτ ht
    have w1 := inv_pos.2 (h2W_pos hu)
    have w2 := inv_pos.2 (h2W_pos ht)
    calc (t / (t + τ) * (u / (u + a)) * log (Z u t)) ^ 2 =
          (t / (t + τ) * (u / (u + a))) ^ 2 * log (Z u t) ^ 2 := mul_pow _ _ _
      _ ≤ (t / (t + τ) * (u / (u + a))) ^ 2 * ((p + 1) / (t * (u + p))) := by gcongr
      _ = (p + 1) * (u / ((u + a) * (u + a)) * (u / (u + p))) * (t / ((t + τ) * (t + τ))) := by
          field_simp
      _ ≤ (p + 1) * ((1 + (a * a)⁻¹) * (h2W u)⁻¹ * 1) * ((1 + (τ * τ)⁻¹) * (h2W t)⁻¹) := by
          gcongr
          rw [div_le_one (by positivity)]; linarith
      _ = _ := by rw [hK]; ring

theorem h2Kappa_sq {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    h2Kappa a u ^ 2 * (u - a) ^ 2 ≤ 4 * a ^ 2 * (u ^ 2 / (u + a) ^ 2) := by
  rcases eq_or_ne u a with h | h
  · rw [h, sub_self]; norm_num; positivity
  · have h1 : u - a ≠ 0 := sub_ne_zero.2 h
    refine le_of_eq ?_
    rw [h2Kappa]; field_simp; ring

theorem h2_pole_int (hp : 0 < p) {a : ℝ} (ha : 0 < a) :
    Integrable (fun u => h2Kappa a u * log ((u + p) / (a + p))) dlogMeasure := by
  have hκ : Measurable (h2Kappa a) := by unfold h2Kappa; fun_prop
  set A := 1 + (a * a)⁻¹ with hA
  have hA0 : 0 < A := by positivity
  refine (half_int.const_mul (√(2 * (4 * a ^ 2 * A / (a + p))) * h2W 1 ^ (-(1 / 2) : ℝ))).mono'
    (hκ.mul (measurable_log.comp (by fun_prop))).aestronglyMeasurable ?_
  filter_upwards [ae_dlog_pos] with u hu
  have hz : 0 < (u + p) / (a + p) := by positivity
  have h1 := h2_log_sq hz
  have h2 : ((u + p) / (a + p) - 1) ^ 2 / ((u + p) / (a + p)) =
      (u - a) ^ 2 / ((u + p) * (a + p)) := by field_simp; ring
  rw [h2] at h1
  refine (h2_le_of_sq (K := 2 * (4 * a ^ 2 * A / (a + p))) hu one_pos (by positivity) ?_).trans
    (le_of_eq (by ring))
  have h3 : (h2W 1)⁻¹ = 1 / 2 := by unfold h2W; norm_num
  rw [h3, mul_pow]
  calc _ ≤ h2Kappa a u ^ 2 * ((u - a) ^ 2 / ((u + p) * (a + p))) := by gcongr
    _ = h2Kappa a u ^ 2 * (u - a) ^ 2 / ((u + p) * (a + p)) := by ring
    _ ≤ 4 * a ^ 2 * (u ^ 2 / (u + a) ^ 2) / ((u + p) * (a + p)) := by
        exact div_le_div_of_nonneg_right (h2Kappa_sq ha hu) (by positivity)
    _ = 4 * a ^ 2 / (a + p) * (u / (u + a) ^ 2 * (u / (u + p))) := by field_simp
    _ ≤ 4 * a ^ 2 / (a + p) * (A * (h2W u)⁻¹ * 1) := by
        have := h2W_pos hu
        gcongr
        · rw [pow_two]; exact h2_ker_le ha ha hu
        · rw [div_le_one (by positivity)]; linarith
    _ = _ := by ring

theorem h2_pole_lt (hp : 0 < p) (hq : 0 < q) {a t u : ℝ} (ha : 0 < a) (ht : 0 < t) (hu : 0 < u)
    (ht1 : t < 1) : (h2Kappa a u * (log (h2S p q t u) - log (h2S p q t a))) ^ 2 ≤
      4 * a ^ 2 * (1 + (a * a)⁻¹) * (4 * (1 + q)) / (p * q + p + q) *
        (h2W u)⁻¹ * (h2W t)⁻¹ := by
  set A := 1 + (a * a)⁻¹ with hA
  have hA0 : 0 < A := by positivity
  set H₀ := p * q + p + q with hH₀
  have hH0 : 0 < H₀ := by positivity
  have sq_ker : u / (u + a) ^ 2 ≤ A * (h2W u)⁻¹ := by
    rw [pow_two]; exact h2_ker_le ha ha hu
  have s1 := h2S_pos hp hq ht hu
  have s2 := h2S_pos hp hq ht ha
  have w1 := h2W_pos hu
  have w2 := h2W_pos ht
  have hσ : 0 < t * (1 + t) * (1 + q) := by positivity
  rw [← log_div s1.ne' s2.ne', mul_pow]
  have h1 := h2_log_sq (div_pos s1 s2)
  have e : (h2S p q t u / h2S p q t a - 1) ^ 2 / (h2S p q t u / h2S p q t a) =
      (t * (1 + t) * (1 + q)) ^ 2 * (u - a) ^ 2 / (h2S p q t u * h2S p q t a) := by
    have : h2S p q t u - h2S p q t a = t * (1 + t) * (1 + q) * (u - a) := by unfold h2S; ring
    rw [← mul_pow, ← this]
    field_simp
  rw [e] at h1
  have b1 : t * (1 + t) * (1 + q) * u ≤ h2S p q t u := by
    have := h2H_pos hp hq ht
    unfold h2S; linarith
  have b2 : H₀ ≤ h2S p q t a := by
    have h3 : 0 < p * q * t ^ 2 + 2 * p * q * t + p * t ^ 2 + 2 * p * t + q * t + t := by
      positivity
    have h4 : 0 < a * (t * (1 + t) * (1 + q)) := by positivity
    unfold h2S h2H; linarith
  have b3 : t * (1 + t) * (1 + q) ≤ 4 * (1 + q) * (h2W t)⁻¹ := by
    have h3 := h2W_inv_lt ht ht1.le
    calc _ ≤ t * 2 * (1 + q) := by gcongr; linarith
      _ ≤ 2 * (h2W t)⁻¹ * 2 * (1 + q) := by gcongr
      _ = _ := by ring
  calc _ ≤ h2Kappa a u ^ 2 * ((t * (1 + t) * (1 + q)) ^ 2 * (u - a) ^ 2 /
        (t * (1 + t) * (1 + q) * u * H₀)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (sq_nonneg _)
        gcongr
    _ = h2Kappa a u ^ 2 * (u - a) ^ 2 * (t * (1 + t) * (1 + q) / (u * H₀)) := by field_simp
    _ ≤ 4 * a ^ 2 * (u ^ 2 / (u + a) ^ 2) * (t * (1 + t) * (1 + q) / (u * H₀)) := by
        exact mul_le_mul_of_nonneg_right (h2Kappa_sq ha hu) (by positivity)
    _ = 4 * a ^ 2 / H₀ * (u / (u + a) ^ 2) * (t * (1 + t) * (1 + q)) := by field_simp
    _ ≤ 4 * a ^ 2 / H₀ * (A * (h2W u)⁻¹) * (4 * (1 + q) * (h2W t)⁻¹) := by
        gcongr
    _ = _ := by ring

theorem h2_pole_ge (hp : 0 < p) (hq : 0 < q) {a t u : ℝ} (ha : 0 < a) (ht : 0 < t) (hu : 0 < u)
    (ht1 : 1 ≤ t) : (h2Kappa a u * (log (h2S p q t u) - log (h2S p q t a) -
      log ((u + p) / (a + p)))) ^ 2 ≤
        4 * a ^ 2 * (1 + (a * a)⁻¹) * ((p + 1) ^ 2 / ((a + p) ^ 2 * p)) * 2 *
          (h2W u)⁻¹ * (h2W t)⁻¹ := by
  set A := 1 + (a * a)⁻¹ with hA
  have hA0 : 0 < A := by positivity
  have sq_ker : u / (u + a) ^ 2 ≤ A * (h2W u)⁻¹ := by
    rw [pow_two]; exact h2_ker_le ha ha hu
  have s1 := h2S_pos hp hq ht hu
  have s2 := h2S_pos hp hq ht ha
  have w1 := h2W_pos hu
  have w2 := h2W_pos ht
  have hσ : 0 < t * (1 + t) * (1 + q) := by positivity
  set z := h2S p q t u * (a + p) / (h2S p q t a * (u + p)) with hz
  have z0 : 0 < z := by positivity
  have e1 : log (h2S p q t u) - log (h2S p q t a) - log ((u + p) / (a + p)) = log z := by
    rw [hz, log_div (x := h2S p q t u * (a + p)) (by positivity) (by positivity),
      log_mul s1.ne' (by positivity),
      log_mul s2.ne' (by positivity), log_div (by positivity) (by positivity)]
    ring
  have h1 := h2_log_sq z0
  have e : (z - 1) ^ 2 / z = h2T p q t ^ 2 * (u - a) ^ 2 /
      ((h2S p q t a * (u + p)) * (h2S p q t u * (a + p))) := by
    have : h2S p q t u * (a + p) - h2S p q t a * (u + p) = -(h2T p q t * (u - a)) := by
      rw [h2S_eq, h2S_eq]; ring
    rw [← mul_pow, ← neg_sq (h2T p q t * (u - a)), ← this, hz]
    field_simp
  rw [e] at h1
  obtain ⟨r0, r1⟩ := h2T_bds hp hq ht
  have l1 (v : ℝ) : t * (1 + t) * (1 + q) * (v + p) ≤ h2S p q t v := by
    rw [h2S_eq]; linarith
  have l2 := l1 u
  have l3 := l1 a
  rw [e1, mul_pow]
  have b3 : (t⁻¹) ^ 2 ≤ 2 * (h2W t)⁻¹ := by
    have h4 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
    have h5 := inv_pos.2 ht
    nlinarith [h2W_inv_gt ht ht1]
  calc _ ≤ h2Kappa a u ^ 2 * ((t * (1 + t) * (1 + q) * ((p + 1) / t)) ^ 2 * (u - a) ^ 2 /
        ((t * (1 + t) * (1 + q) * (a + p) * (u + p)) *
          (t * (1 + t) * (1 + q) * (u + p) * (a + p)))) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (sq_nonneg _)
        gcongr
    _ = h2Kappa a u ^ 2 * (u - a) ^ 2 *
        ((p + 1) ^ 2 / (a + p) ^ 2 * (1 / (u + p) ^ 2) * t⁻¹ ^ 2) := by field_simp
    _ ≤ 4 * a ^ 2 * (u ^ 2 / (u + a) ^ 2) *
        ((p + 1) ^ 2 / (a + p) ^ 2 * (1 / (u + p) ^ 2) * t⁻¹ ^ 2) := by
        exact mul_le_mul_of_nonneg_right (h2Kappa_sq ha hu) (by positivity)
    _ = 4 * a ^ 2 * ((p + 1) ^ 2 / (a + p) ^ 2) * (u / (u + a) ^ 2 * (u / (u + p) ^ 2)) *
        t⁻¹ ^ 2 := by field_simp
    _ ≤ 4 * a ^ 2 * ((p + 1) ^ 2 / (a + p) ^ 2) * (A * (h2W u)⁻¹ * p⁻¹) *
        (2 * (h2W t)⁻¹) := by
        gcongr
        rw [← one_div, div_le_div_iff₀ (by positivity) hp]; nlinarith [mul_pos hu hp]
    _ = _ := by field_simp

/-- The two bounds together, with an unspecified constant. -/
theorem h2_pole_bd (hp : 0 < p) (hq : 0 < q) {a : ℝ} (ha : 0 < a) : ∃ K : ℝ, ∀ u > 0, ∀ t > 0,
    |h2Kappa a u * (log (h2S p q t u) - log (h2S p q t a)) -
      if t < 1 then 0 else h2Kappa a u * log ((u + p) / (a + p))| ≤
        K * h2W u ^ (-(1 / 2) : ℝ) * h2W t ^ (-(1 / 2) : ℝ) := by
  have k1 : 0 ≤ 4 * a ^ 2 * (1 + (a * a)⁻¹) * (4 * (1 + q)) / (p * q + p + q) := by positivity
  have k2 : 0 ≤ 4 * a ^ 2 * (1 + (a * a)⁻¹) * ((p + 1) ^ 2 / ((a + p) ^ 2 * p)) * 2 := by
    positivity
  have h1 (u : ℝ) (hu : 0 < u) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :=
    h2_le_of_sq hu ht k1 (h2_pole_lt hp hq ha ht hu ht1)
  have h2 (u : ℝ) (hu : 0 < u) (t : ℝ) (ht : 0 < t) (ht1 : 1 ≤ t) :=
    h2_le_of_sq hu ht k2 (h2_pole_ge hp hq ha ht hu ht1)
  generalize √(4 * a ^ 2 * (1 + (a * a)⁻¹) * (4 * (1 + q)) / (p * q + p + q)) = K₁ at h1
  generalize √(4 * a ^ 2 * (1 + (a * a)⁻¹) * ((p + 1) ^ 2 / ((a + p) ^ 2 * p)) * 2) = K₂ at h2
  refine ⟨|K₁| + |K₂|, fun u hu t ht => ?_⟩
  have w1 := rpow_nonneg (h2W_pos hu).le (-(1 / 2) : ℝ)
  have w2 := rpow_nonneg (h2W_pos ht).le (-(1 / 2) : ℝ)
  have a1 := le_abs_self K₁
  have a2 := le_abs_self K₂
  have a3 := abs_nonneg K₁
  have a4 := abs_nonneg K₂
  split_ifs with ht1
  · rw [sub_zero]
    refine (h1 u hu t ht ht1).trans ?_
    gcongr
    linarith
  · rw [← mul_sub]
    refine (h2 u hu t ht (not_lt.1 ht1)).trans ?_
    gcongr
    linarith

theorem h2_flat_pole (hp : 0 < p) (hq : 0 < q) {a : ℝ} (ha : 0 < a) {φ : ℝ → ℝ} (hφ : ClassE φ) :
    WexpFlat fun u t =>
      φ t * (h2Kappa a u * (log (h2S p q t u) - log (h2S p q t a))) := by
  have hm : Measurable (Function.uncurry fun u t =>
      h2Kappa a u * (log (h2S p q t u) - log (h2S p q t a))) := by
    have hκ : Measurable (h2Kappa a) := by unfold h2Kappa; fun_prop
    have hS := (h2S_measurable (p := p) (q := q)).comp measurable_swap
    have hSa : Measurable fun t => h2S p q t a := by unfold h2S h2H; fun_prop
    exact (hκ.comp measurable_fst).mul
      ((measurable_log.comp hS).sub (measurable_log.comp (hSa.comp measurable_snd)))
  obtain ⟨K, hK⟩ := h2_pole_bd hp hq ha
  exact h2Flat_raw (w := fun u t => h2Kappa a u * (log (h2S p q t u) - log (h2S p q t a)))
    (w₀ := fun _ => 0) (w₁ := fun u => h2Kappa a u * log ((u + p) / (a + p)))
    (G := fun u => K * h2W u ^ (-(1 / 2) : ℝ)) (η := 1 / 2) (by norm_num) hm hφ
    (integrable_zero _ _ _) (h2_pole_int hp ha) (half_int.const_mul _) hK

end QED.ThreeLoopE
