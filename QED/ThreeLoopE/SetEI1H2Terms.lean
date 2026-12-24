/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H2Lim
public import QED.ThreeLoopE.SetEI1H2Swap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Tactic.FieldSimp

/-!
# The pieces of group zero in the fibre variables

For fixed `p, q > 0`, `a = p / q`, the logarithms and dilogarithms of `i1UDensity p q t u` are of
class `H2Exp` in `t` (suffix `_t`) and in `u` (suffix `_u`). The logarithm that vanishes on the
pole line enters only through the good function `h2Ell a u = log |(u - a) / (u + a)|`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology QED.Polylog
open QED.ThreeLoopE.I1UData (D h2Fun_D)

namespace QED.ThreeLoopE

/-! ### Functions of one variable -/

theorem h2_classE_log {c : ℝ} (hc : 0 < c) : ClassE fun x => log (x + c) := by
  refine ⟨(measurable_log.comp (by fun_prop)).aestronglyMeasurable, 1, one_pos, c⁻¹ + c,
    .C (log c), .X, fun x hx _ => ?_, fun x hx => ?_⟩
  · have h1 : 0 < (x + c) / c := by positivity
    rw [Polynomial.eval_C, rpow_one, ← log_div (by positivity) hc.ne', abs_of_nonneg
      (log_nonneg (by rw [one_le_div hc]; linarith))]
    refine (log_le_sub_one_of_pos h1).trans ?_
    have : (x + c) / c - 1 = c⁻¹ * x := by field_simp; ring
    rw [this, add_mul]
    linarith [mul_pos hc hx]
  · have hx0 : 0 < x := by linarith
    have h1 : 0 < (x + c) / x := by positivity
    rw [Polynomial.eval_X, rpow_neg_one, ← log_div (by positivity) hx0.ne', abs_of_nonneg
      (log_nonneg (by rw [one_le_div hx0]; linarith))]
    refine (log_le_sub_one_of_pos h1).trans ?_
    have : (x + c) / x - 1 = c * x⁻¹ := by field_simp; ring
    rw [this, add_mul]
    linarith [mul_pos (inv_pos.2 hc) (inv_pos.2 hx0)]

theorem h2_classE_inv {c : ℝ} (hc : 0 < c) : ClassE fun x => (x + c)⁻¹ := by
  refine ⟨(show Measurable fun x : ℝ => (x + c)⁻¹ by fun_prop).aestronglyMeasurable, 1, one_pos,
    c⁻¹ * c⁻¹ + 1, .C c⁻¹, 0, fun x hx _ => ?_, fun x hx => ?_⟩
  · have e : (x + c)⁻¹ - c⁻¹ = -(x * (c⁻¹ * (x + c)⁻¹)) := by field_simp; ring
    rw [Polynomial.eval_C, rpow_one, e, abs_neg, abs_of_pos (by positivity)]
    have : (x + c)⁻¹ ≤ c⁻¹ := inv_anti₀ hc (by linarith)
    calc x * (c⁻¹ * (x + c)⁻¹) ≤ x * (c⁻¹ * c⁻¹) := by gcongr
      _ ≤ _ := by linarith
  · have hx0 : 0 < x := by linarith
    rw [Polynomial.eval_zero, sub_zero, abs_of_pos (by positivity), rpow_neg_one]
    have h1 : (x + c)⁻¹ ≤ x⁻¹ := inv_anti₀ hx0 (by linarith)
    have : 0 ≤ c⁻¹ * c⁻¹ * x⁻¹ := by positivity
    linarith

theorem h2_classE_ker {c : ℝ} (hc : 0 < c) : ClassE fun x => x / (x + c) :=
  ((classE_const 1).sub ((h2_classE_inv hc).const_mul c)).congr fun x hx => by
    have : x + c ≠ 0 := by positivity
    field_simp; ring

theorem h2_ker_le {c d x : ℝ} (hc : 0 < c) (hd : 0 < d) (hx : 0 < x) :
    x / ((x + c) * (x + d)) ≤ (1 + (c * d)⁻¹) * (h2W x)⁻¹ := by
  have h1 := h2W_pos hx
  rw [← div_eq_mul_inv, le_div_iff₀ h1, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have e : x * h2W x = x ^ 2 + 1 := by unfold h2W; field_simp
  rw [e]
  have h2 : (c * d)⁻¹ * (c * d) = 1 := inv_mul_cancel₀ (by positivity)
  have h3 : 0 ≤ (c * d)⁻¹ * (x ^ 2 + (c + d) * x) := by positivity
  nlinarith [mul_pos hc hx, mul_pos hd hx, mul_pos hc hd]

theorem h2_good_ker {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    H2Good fun x => x / ((x + c) * (x + d)) := by
  refine .of_le (by fun_prop) (C := 1 + (c * d)⁻¹) one_pos fun x hx => ?_
  rw [abs_of_pos (by positivity), rpow_neg_one]
  exact h2_ker_le hc hd hx

/-- The logarithm that vanishes on the pole line. -/
noncomputable def h2Ell (a u : ℝ) : ℝ := log |u - a| - log (u + a)

theorem h2Ell_good {a : ℝ} (ha : 0 < a) : H2Good (h2Ell a) := by
  have hm : Measurable (h2Ell a) :=
    (measurable_log.comp (measurable_id.sub_const a).abs).sub (measurable_log.comp (by fun_prop))
  refine ⟨hm, 1 / 8, by norm_num, integrable_dlog_iff.2 ?_⟩
  -- a majorant in the variable `s - log a`
  set g : ℝ → ℝ := fun s => 2 * (|s| ^ (-(1 / 2) : ℝ) * exp (-(1 / 4 * |s|))) with hg
  have hgi : Integrable fun s => g s * exp (1 / 8 * |s|) := by
    have h1 : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2) : ℝ) * exp (-(1 / 8) * s)) (Ioi 0) := by
      have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 / 2)) (p := 1) (b := 1 / 8)
        (by norm_num) one_pos (by norm_num)
      simpa only [rpow_one] using this
    have h2 : Integrable fun s : ℝ => |s| ^ (-(1 / 2) : ℝ) * exp (-(1 / 8) * |s|) := by
      have h3 : IntegrableOn (fun s : ℝ => |s| ^ (-(1 / 2) : ℝ) * exp (-(1 / 8) * |s|)) (Ioi 0) :=
        h1.congr_fun (fun s hs => by simp only [abs_of_pos (mem_Ioi.1 hs)]) measurableSet_Ioi
      have h4 :
          IntegrableOn (fun s : ℝ => |s| ^ (-(1 / 2) : ℝ) * exp (-(1 / 8) * |s|)) (Iic 0) := by
        have h5 := h3.comp_neg
        simp only [abs_neg, neg_Ioi, neg_zero] at h5
        rw [integrableOn_Iic_iff_integrableOn_Iio]
        exact h5
      have h5 := h4.union h3
      rwa [Iic_union_Ioi, integrableOn_univ] at h5
    refine (h2.const_mul 2).congr (.of_forall fun s => ?_)
    simp only [hg]
    rw [mul_assoc, mul_assoc, ← exp_add]
    ring_nf
  have key (s : ℝ) (hs : s ≠ 0) : |h2Ell a (exp (s + log a))| ≤ g s := by
    have e : exp (s + log a) = a * exp s := by rw [exp_add, exp_log ha, mul_comm]
    have hs1 : exp s ≠ 1 := fun h => hs (exp_eq_one_iff s |>.1 h)
    have h1 : 0 < |exp s - 1| := abs_pos.2 (sub_ne_zero.2 hs1)
    have h2 := exp_pos s
    have h3 : h2Ell a (exp (s + log a)) = -log ((exp s + 1) / |exp s - 1|) := by
      rw [h2Ell, e, show a * exp s - a = a * (exp s - 1) by ring,
        show a * exp s + a = a * (exp s + 1) by ring, abs_mul, abs_of_pos ha,
        log_mul ha.ne' h1.ne', log_mul ha.ne' (by positivity), log_div (by positivity) h1.ne']
      ring
    have h4 : 1 ≤ (exp s + 1) / |exp s - 1| := by
      rw [one_le_div h1, abs_le]; constructor <;> linarith
    rw [h3, abs_neg, abs_of_nonneg (log_nonneg h4)]
    have h5 := h2_abs_log_le (zero_lt_one.trans_le h4)
    rw [abs_of_nonneg (log_nonneg h4), abs_of_nonneg (sub_nonneg.2 h4)] at h5
    refine h5.trans ?_
    -- `(z - 1) z ^ (-1/2)`, squared, is `4 min(1, e^{2s}) / |e^{2s} - 1|`
    refine abs_le_of_sq_le_sq' ?_ (by simp only [hg]; positivity) |>.2
    have hz : 0 < (exp s + 1) / |exp s - 1| := by positivity
    have p1 (z : ℝ) (hz : 0 < z) : (z ^ (-(1 / 2) : ℝ)) ^ 2 = z⁻¹ := by
      rw [← rpow_natCast, ← rpow_mul hz.le, ← rpow_neg_one]; norm_num
    have hs' : 0 < |s| := abs_pos.2 hs
    simp only [hg]
    rw [mul_pow, p1 _ hz, mul_pow, mul_pow, p1 _ hs', ← exp_nat_mul]
    -- reduce to `s > 0`
    have h6 : ((exp s + 1) / |exp s - 1| - 1) ^ 2 * ((exp s + 1) / |exp s - 1|)⁻¹ =
        4 * exp (-|s|) / (exp |s| - exp (-|s|)) := by
      rcases lt_or_gt_of_ne hs with h | h
      · have h7 : exp s < 1 := exp_lt_one_iff.2 h
        rw [abs_of_neg h, neg_neg, abs_of_neg (sub_neg.2 h7), exp_neg]
        have : 1 - exp s ≠ 0 := by linarith
        have : -(exp s - 1) ≠ 0 := by linarith
        have : 1 - exp s ^ 2 ≠ 0 := by nlinarith
        have : exp s - (exp s)⁻¹ ≠ 0 := by
          intro h8; field_simp at h8; nlinarith
        have h9 : (exp s)⁻¹ - exp s ≠ 0 := by
          intro h8; field_simp at h8; nlinarith
        have h10 : exp s + 1 ≠ 0 := by positivity
        field_simp
        ring
      · have h7 : 1 < exp s := one_lt_exp_iff.2 h
        rw [abs_of_pos h, abs_of_pos (sub_pos.2 h7), exp_neg]
        have : exp s - 1 ≠ 0 := by linarith
        have : exp s ^ 2 - 1 ≠ 0 := by nlinarith
        have h9 : exp s - (exp s)⁻¹ ≠ 0 := by
          intro h8; field_simp at h8; nlinarith
        have h10 : exp s + 1 ≠ 0 := by positivity
        field_simp
        ring
    rw [h6]
    have h7 : 2 * |s| ≤ exp |s| - exp (-|s|) := by
      have := self_le_sinh_iff.2 hs'.le
      rw [sinh_eq] at this; linarith
    have h8 : exp (-|s|) ≤ exp ((2 : ℕ) * -(1 / 4 * |s|)) := exp_le_exp.2 (by push_cast; linarith)
    calc 4 * exp (-|s|) / (exp |s| - exp (-|s|)) ≤ 4 * exp (-|s|) / (2 * |s|) := by gcongr
      _ = 2 * (|s|⁻¹ * exp (-|s|)) := by field_simp; ring
      _ ≤ 2 ^ 2 * (|s|⁻¹ * exp ((2 : ℕ) * -(1 / 4 * |s|))) := by gcongr; norm_num
  have h1 := (hgi.const_mul (2 * exp (|log a|))).comp_sub_right (log a)
  refine h1.mono' (((hm.abs.mul (h2W_measurable.pow_const _)).comp
    measurable_exp).aestronglyMeasurable) ?_
  filter_upwards [Measure.ae_ne volume (log a)] with s hs
  have h2 := key (s - log a) (sub_ne_zero.2 hs)
  rw [sub_add_cancel] at h2
  have h3 : h2W (exp s) ^ (1 / 8 : ℝ) ≤ 2 * exp |log a| * exp (1 / 8 * |s - log a|) := by
    calc h2W (exp s) ^ (1 / 8 : ℝ) ≤ (2 * exp |s|) ^ (1 / 8 : ℝ) := by
          have := h2W_pos (exp_pos s)
          gcongr; exact (h2W_exp s).2
      _ = 2 ^ (1 / 8 : ℝ) * exp (1 / 8 * |s|) := by
          rw [mul_rpow (by norm_num) (exp_pos _).le, ← exp_mul, mul_comm |s|]
      _ ≤ 2 ^ (1 : ℝ) * exp (|log a| + 1 / 8 * |s - log a|) := by
          gcongr ?_ * ?_
          · exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          · refine exp_le_exp.2 ?_
            have := abs_sub_abs_le_abs_sub s (log a)
            linarith [abs_nonneg (log a)]
      _ = _ := by rw [rpow_one, exp_add]; ring
  have h4 : 0 ≤ g (s - log a) := (abs_nonneg _).trans h2
  have h5 := rpow_nonneg (h2W_pos (exp_pos s)).le (1 / 8 : ℝ)
  rw [Real.norm_of_nonneg (by positivity)]
  calc _ ≤ g (s - log a) * (2 * exp |log a| * exp (1 / 8 * |s - log a|)) := by gcongr
    _ = _ := by ring

/-! ### The letters -/

section
variable {p q : ℝ}

/-- `S` at `u = 0`. -/
def h2H (p q t : ℝ) : ℝ :=
  p * q * t ^ 2 + 2 * p * q * t + p * t ^ 2 + p * q + 2 * p * t + q * t + p + q + t

/-- The argument of the logarithm `L`. -/
def h2S (p q t u : ℝ) : ℝ := h2H p q t + u * (t * (1 + t) * (1 + q))

/-- `(u + c₂) t`. -/
def h2V (p t u : ℝ) : ℝ := u * t + p * (1 + t)

theorem h2H_pos (hp : 0 < p) (hq : 0 < q) {t : ℝ} (ht : 0 < t) : 0 < h2H p q t := by
  unfold h2H; positivity

theorem h2S_pos (hp : 0 < p) (hq : 0 < q) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    0 < h2S p q t u := by
  have := h2H_pos hp hq ht
  unfold h2S; positivity

theorem h2V_pos (hp : 0 < p) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) : 0 < h2V p t u := by
  unfold h2V; positivity

theorem h2_pol (a b c : ℝ) : H2Pol fun x => a + b * x + c * (x * x) := .quad a b c fun _ => rfl

theorem h2_low {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : 0 < a + b + c) :
    H2Low fun x => a + b * x + c * (x * x) := h2Low_quad ha hb hc h fun _ => rfl

/-- `L` as a function of `t`. -/
theorem h2_L_t (hp : 0 < p) (hq : 0 < q) : H2Exp fun u t => log (h2S p q t u) := by
  have pA := h2_pol (p * q + p + q) 0 0
  have pA1 := h2_pol (2 * p * q + 2 * p + q + 1) (1 + q) 0
  have pA2 := h2_pol (p * (1 + q)) (1 + q) 0
  have pB := h2_pol 1 1 0
  have pB1 := h2_pol 2 2 0
  have lA : H2Low _ := h2_low (a := p * q + p + q) (b := 0) (c := 0) (by positivity) le_rfl le_rfl
    (by positivity)
  have lA2 : H2Low _ := h2_low (a := p * (1 + q)) (b := 1 + q) (c := 0) (by positivity)
    (by positivity) le_rfl (by positivity)
  have lB : H2Low _ := h2_low (a := 1) (b := 1) (c := 0) zero_le_one zero_le_one le_rfl
    (by norm_num)
  have h := H2Exp.log (ρ := fun u t => h2S p q t u / ((1 + u) * (1 + t) ^ 2))
    (h2Lim_ratio pA pA1 pA2 pB pB1 pB lB (fun x hx => by positivity) lB)
    (h2Lim_ratio pB pB1 pB pA pA1 pA2 lA (fun x hx => by positivity) lA2)
    (fun u hu t ht => div_pos (h2S_pos hp hq ht hu) (by positivity))
    (fun u _ t _ => by congr 1 <;> (try unfold h2S h2H) <;> ring)
    (fun u _ t _ => by rw [inv_div]; congr 1 <;> (try unfold h2S h2H) <;> ring)
  have h1 := H2Exp.of_snd ((h2_classE_log one_pos).const_mul 2)
  have h2 := H2Exp.of_fst (measurable_log.comp (measurable_id.add_const (1 : ℝ)))
    (H2Temp.classE (h2_classE_log one_pos))
  refine ((h1.add h2).add h).congr fun u hu t ht => ?_
  simp only [Function.comp_apply, id_eq]
  rw [log_div (h2S_pos hp hq ht hu).ne' (by positivity), log_mul (by positivity) (by positivity),
    log_pow, add_comm t, add_comm u]
  push_cast
  ring

theorem h2H_quad (t : ℝ) : h2H p q t =
    (p * q + p + q) + (2 * p * q + 2 * p + q + 1) * t + p * (1 + q) * (t * t) := by
  unfold h2H; ring

theorem h2H_pol : H2Pol (h2H p q) := .quad _ _ _ h2H_quad

theorem h2H_low (hp : 0 < p) (hq : 0 < q) : H2Low (h2H p q) :=
  h2Low_quad (by positivity) (by positivity) (by positivity) (by positivity) h2H_quad

/-- `L` as a function of `u`. -/
theorem h2_L_u (hp : 0 < p) (hq : 0 < q) : H2Exp fun t u => log (h2S p q t u) := by
  have pA := h2H_pol (p := p) (q := q)
  have pA1 := h2_pol 0 (1 + q) (1 + q)
  have pB := h2_pol 1 0 0
  have lA := h2H_low hp hq
  have lA1 : H2Low _ := h2_low (a := 0) (b := 1 + q) (c := 1 + q) le_rfl (by positivity)
    (by positivity) (by positivity)
  have lB : H2Low _ := h2_low (a := 1) (b := 0) (c := 0) zero_le_one le_rfl le_rfl (by norm_num)
  obtain ⟨r, hr, e⟩ := h2Lim_ratio₁ pA pA1 pB pB lB lB
  obtain ⟨r', hr', e'⟩ := h2Lim_ratio₁ pB pB pA pA1 lA lA1
  have h := H2Exp.log (ρ := fun t u => h2S p q t u / (1 + u)) hr hr'
    (fun t ht u hu => div_pos (h2S_pos hp hq ht hu) (by positivity))
    (fun t ht u hu => by rw [e t ht u hu]; congr 1 <;> (try unfold h2S) <;> ring)
    (fun t ht u hu => by rw [e' t ht u hu, inv_div]; congr 1 <;> (try unfold h2S) <;> ring)
  refine ((H2Exp.of_snd (h2_classE_log one_pos)).add h).congr fun t ht u hu => ?_
  rw [log_div (h2S_pos hp hq ht hu).ne' (by positivity), add_comm u]
  ring

/-- `log (x (u + a) / (u + c₂))` as a function of `t`. -/
theorem h2_E_t (hp : 0 < p) (hq : 0 < q) :
    H2Exp fun u t => log (q * (u + p / q) / ((1 + q) * h2V p t u)) := by
  have pA := h2_pol p q 0
  have pB := h2_pol ((1 + q) * p) 0 0
  have pB1 := h2_pol ((1 + q) * p) (1 + q) 0
  have lA : H2Low _ := h2_low (a := p) (b := q) (c := 0) hp.le hq.le le_rfl (by positivity)
  have lB : H2Low _ := h2_low (a := (1 + q) * p) (b := 0) (c := 0) (by positivity) le_rfl le_rfl
    (by positivity)
  have lB1 : H2Low _ := h2_low (a := (1 + q) * p) (b := 1 + q) (c := 0) (by positivity)
    (by positivity) le_rfl (by positivity)
  obtain ⟨r, hr, e⟩ := h2Lim_ratio₁ pA pA pB pB1 lB lB1
  obtain ⟨r', hr', e'⟩ := h2Lim_ratio₁ pB pB1 pA pA lA lA
  have en (u t : ℝ) : q * (u + p / q) * (1 + t) =
      p + q * u + 0 * (u * u) + (p + q * u + 0 * (u * u)) * t := by field_simp; ring
  have h := H2Exp.log (ρ := fun u t => q * (u + p / q) * (1 + t) / ((1 + q) * h2V p t u)) hr hr'
    (fun u hu t ht => by have := h2V_pos hp ht hu; positivity)
    (fun u hu t ht => by rw [e u hu t ht, en]; congr 1; unfold h2V; ring)
    (fun u hu t ht => by rw [e' u hu t ht, inv_div, en]; congr 1; unfold h2V; ring)
  refine (h.sub (H2Exp.of_snd (h2_classE_log one_pos))).congr fun u hu t ht => ?_
  have h1 := h2V_pos hp ht hu
  rw [← log_div (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

/-- `log (x (u + a) / (u + c₂))` as a function of `u`. -/
theorem h2_E_u (hp : 0 < p) (hq : 0 < q) :
    H2Exp fun t u => log (q * (u + p / q) / ((1 + q) * h2V p t u)) := by
  have pA := h2_pol p 0 0
  have pA1 := h2_pol q 0 0
  have pB := h2_pol ((1 + q) * p) ((1 + q) * p) 0
  have pB1 := h2_pol 0 (1 + q) 0
  have lA : H2Low _ := h2_low (a := p) (b := 0) (c := 0) hp.le le_rfl le_rfl (by positivity)
  have lA1 : H2Low _ := h2_low (a := q) (b := 0) (c := 0) hq.le le_rfl le_rfl (by positivity)
  have lB : H2Low _ := h2_low (a := (1 + q) * p) (b := (1 + q) * p) (c := 0) (by positivity)
    (by positivity) le_rfl (by positivity)
  have lB1 : H2Low _ := h2_low (a := 0) (b := 1 + q) (c := 0) le_rfl (by positivity) le_rfl
    (by positivity)
  obtain ⟨r, hr, e⟩ := h2Lim_ratio₁ pA pA1 pB pB1 lB lB1
  obtain ⟨r', hr', e'⟩ := h2Lim_ratio₁ pB pB1 pA pA1 lA lA1
  have en (u : ℝ) : q * (u + p / q) = p + q * u := by field_simp; ring
  refine H2Exp.log hr hr' (fun t ht u hu => by have := h2V_pos hp ht hu; positivity)
    (fun t ht u hu => by rw [e t ht u hu, en]; congr 1 <;> (try unfold h2V) <;> ring)
    (fun t ht u hu => by rw [e' t ht u hu, inv_div, en]; congr 1 <;> (try unfold h2V) <;> ring)

/-- The argument of the dilogarithm that vanishes on the pole line. -/
noncomputable def h2Z (p q t u : ℝ) : ℝ := (1 + t) * (p - q * u) / h2S p q t u

/-- `(u + c₂) / (u + c₄)`. -/
noncomputable def h2R (p q t u : ℝ) : ℝ := (1 + t) * (1 + q) * h2V p t u / h2S p q t u

theorem h2_DZ_t (hp : 0 < p) (hq : 0 < q) : H2Exp fun u t => D (h2Z p q t u) := by
  have pA := h2_pol p (-q) 0
  have pB := h2_pol (p * q + p + q) 0 0
  have pB1 := h2_pol (2 * p * q + 2 * p + q + 1) (1 + q) 0
  have pB2 := h2_pol (p * (1 + q)) (1 + q) 0
  have lB : H2Low _ := h2_low (a := p * q + p + q) (b := 0) (c := 0) (by positivity) le_rfl le_rfl
    (by positivity)
  have lB2 : H2Low _ := h2_low (a := p * (1 + q)) (b := 1 + q) (c := 0) (by positivity)
    (by positivity) le_rfl (by positivity)
  refine (H2Exp.of_edge ((h2Lim_ratio pA pA (.const 0) pB pB1 pB2 lB (fun x hx => by positivity)
    lB2).comp h2Fun_D)).congr fun u hu t ht => ?_
  congr 1
  unfold h2Z h2S h2H
  congr 1 <;> ring

theorem h2_DZ_u (hp : 0 < p) (hq : 0 < q) : H2Exp fun t u => D (h2Z p q t u) := by
  have pA := h2_pol p p 0
  have pA1 := h2_pol (-q) (-q) 0
  have pB1 := h2_pol 0 (1 + q) (1 + q)
  have lB1 : H2Low _ := h2_low (a := 0) (b := 1 + q) (c := 1 + q) le_rfl (by positivity)
    (by positivity) (by positivity)
  obtain ⟨r, hr, e⟩ := h2Lim_ratio₁ pA pA1 h2H_pol pB1 (h2H_low hp hq) lB1
  refine (H2Exp.of_edge (hr.comp h2Fun_D)).congr fun t ht u hu => ?_
  congr 1
  rw [e t ht u hu]
  unfold h2Z h2S
  congr 1 <;> ring

theorem h2_DR_t (hp : 0 < p) (hq : 0 < q) : H2Exp fun u t => D (h2R p q t u) := by
  have pA := h2_pol ((1 + q) * p) 0 0
  have pA1 := h2_pol ((1 + q) * (2 * p)) (1 + q) 0
  have pA2 := h2_pol ((1 + q) * p) (1 + q) 0
  have pB := h2_pol (p * q + p + q) 0 0
  have pB1 := h2_pol (2 * p * q + 2 * p + q + 1) (1 + q) 0
  have pB2 := h2_pol (p * (1 + q)) (1 + q) 0
  have lB : H2Low _ := h2_low (a := p * q + p + q) (b := 0) (c := 0) (by positivity) le_rfl le_rfl
    (by positivity)
  have lB2 : H2Low _ := h2_low (a := p * (1 + q)) (b := 1 + q) (c := 0) (by positivity)
    (by positivity) le_rfl (by positivity)
  refine (H2Exp.of_edge ((h2Lim_ratio pA pA1 pA2 pB pB1 pB2 lB (fun x hx => by positivity)
    lB2).comp h2Fun_D)).congr fun u hu t ht => ?_
  congr 1
  unfold h2R h2S h2H h2V
  congr 1 <;> ring

theorem h2_DR_u (hp : 0 < p) (hq : 0 < q) : H2Exp fun t u => D (h2R p q t u) := by
  have pA := h2_pol ((1 + q) * p) ((1 + q) * (2 * p)) ((1 + q) * p)
  have pA1 := h2_pol 0 (1 + q) (1 + q)
  have lB1 : H2Low _ := h2_low (a := 0) (b := 1 + q) (c := 1 + q) le_rfl (by positivity)
    (by positivity) (by positivity)
  obtain ⟨r, hr, e⟩ := h2Lim_ratio₁ pA pA1 h2H_pol pA1 (h2H_low hp hq) lB1
  refine (H2Exp.of_edge (hr.comp h2Fun_D)).congr fun t ht u hu => ?_
  congr 1
  rw [e t ht u hu]
  unfold h2R h2S h2V
  congr 1 <;> ring

/-- `M` without the logarithm that vanishes on the pole line. -/
noncomputable def h2M (p q t u : ℝ) : ℝ :=
  log (h2S p q t u) * log (q * (u + p / q) / ((1 + q) * h2V p t u)) - D (h2Z p q t u) +
    D (h2R p q t u)

theorem h2M_t (hp : 0 < p) (hq : 0 < q) : H2Exp fun u t => h2M p q t u :=
  (((h2_L_t hp hq).mul (h2_E_t hp hq)).sub (h2_DZ_t hp hq)).add (h2_DR_t hp hq)

theorem h2M_u (hp : 0 < p) (hq : 0 < q) : H2Exp fun t u => h2M p q t u :=
  (((h2_L_u hp hq).mul (h2_E_u hp hq)).sub (h2_DZ_u hp hq)).add (h2_DR_u hp hq)

/-! ### Bounded ratios -/

/-- `u / (u + c₂)` as a function of `u`. -/
theorem h2_k2_u (hp : 0 < p) : H2Exp fun t u => u * t / h2V p t u := by
  have pA1 := h2_pol 0 1 0
  have pB := h2_pol p p 0
  have lB : H2Low _ := h2_low (a := p) (b := p) (c := 0) hp.le hp.le le_rfl (by positivity)
  have lB1 : H2Low _ := h2_low (a := 0) (b := 1) (c := 0) le_rfl zero_le_one le_rfl (by norm_num)
  obtain ⟨r, hr, e⟩ := h2Lim_ratio₁ (.const 0) pA1 pB pA1 lB lB1
  refine hr.exp_of_bdd (K := 1) (fun t ht u hu => ?_) fun t ht u hu => ?_
  · rw [e t ht u hu]; congr 1 <;> (try unfold h2V) <;> ring
  · have := h2V_pos hp ht hu
    rw [abs_of_pos (by positivity), div_le_one this, h2V]
    nlinarith [mul_pos hp ht]

/-- `(u + p) / (u + c₂)` as a function of `t`. -/
theorem h2_k2_t (hp : 0 < p) : H2Exp fun u t => (u + p) * t / h2V p t u := by
  have pA1 := h2_pol p 1 0
  have pB := h2_pol p 0 0
  have lB : H2Low _ := h2_low (a := p) (b := 0) (c := 0) hp.le le_rfl le_rfl (by positivity)
  have lB1 : H2Low _ := h2_low (a := p) (b := 1) (c := 0) hp.le zero_le_one le_rfl (by positivity)
  obtain ⟨r, hr, e⟩ := h2Lim_ratio₁ (.const 0) pA1 pB pA1 lB lB1
  refine hr.exp_of_bdd (K := 1) (fun u hu t ht => ?_) fun u hu t ht => ?_
  · rw [e u hu t ht]; congr 1 <;> (try unfold h2V) <;> ring
  · have := h2V_pos hp ht hu
    rw [abs_of_pos (by positivity), div_le_one this, h2V]
    nlinarith [mul_pos hp ht]

/-- A factor over `u + c₅`, as a function of `t`. -/
theorem h2_k5_t (hp : 0 < p) (c b₀ b₁ : ℝ) (hc : 0 ≤ c) :
    H2Exp fun u t => (u + c) * (b₀ + b₁ * t) / (u + p + 1 + (u + p) * t) := by
  have pA := h2_pol (c * b₀) b₀ 0
  have pA1 := h2_pol (c * b₁) b₁ 0
  have pB := h2_pol (p + 1) 1 0
  have pB1 := h2_pol p 1 0
  have lB : H2Low _ := h2_low (a := p + 1) (b := 1) (c := 0) (by positivity) zero_le_one le_rfl
    (by positivity)
  have lB1 : H2Low _ := h2_low (a := p) (b := 1) (c := 0) hp.le zero_le_one le_rfl (by positivity)
  obtain ⟨r, hr, e⟩ := h2Lim_ratio₁ pA pA1 pB pB1 lB lB1
  refine hr.exp_of_bdd (K := (1 + c / p) * (|b₀| + |b₁|)) (fun u hu t ht => ?_) fun u hu t ht => ?_
  · rw [e u hu t ht]; congr 1 <;> ring
  · have h1 : 0 < u + p + 1 + (u + p) * t := by positivity
    rw [abs_div, abs_of_pos h1, div_le_iff₀ h1, abs_mul, abs_of_nonneg (by positivity)]
    have h2 : |b₀ + b₁ * t| ≤ (|b₀| + |b₁|) * (1 + t) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos ht]
      nlinarith [mul_nonneg (abs_nonneg b₀) ht.le, abs_nonneg b₁]
    have h3 : u + c ≤ (1 + c / p) * (u + p) := by
      have : (1 + c / p) * (u + p) = u + c + p + c / p * u := by field_simp; ring
      rw [this]
      have : 0 ≤ c / p * u := by positivity
      linarith
    calc (u + c) * |b₀ + b₁ * t| ≤ ((1 + c / p) * (u + p)) * ((|b₀| + |b₁|) * (1 + t)) := by
          gcongr
      _ = (1 + c / p) * (|b₀| + |b₁|) * ((u + p) * (1 + t)) := by ring
      _ ≤ _ := by gcongr; nlinarith

end

end QED.ThreeLoopE
