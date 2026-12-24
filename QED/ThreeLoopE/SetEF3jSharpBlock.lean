/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jDomInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-block estimates for the change of damping

For a block with photon parameter `a` and electron parameter `b`, `V = a + b`, `x = b / V`, the two
exponentials are `exp (-a)` (sharp) and `exp (-b ^ 2 / V)` (on shell).

* `jsGain`: their difference is at most `V ^ σ` times their sum, `0 ≤ σ ≤ 1`.
* `jsB`: one integrable function of `(a, b)` that bounds all the block densities that occur
  (`jsB_core`, `jsB_one`, `jsB_two`). The photon exponential is bounded by
  `exp (-V (1 - x) ^ 2)`, so that the integral is that of `jdBl` with `a, b` exchanged.
* `jsH`: the same for the outer block.
* `jsProd_integrable`: products of three such functions are integrable over the orthant.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal

namespace QED.ThreeLoopE.SetEF3j

open SetESep

variable {a b : ℝ}

/-! ### The majorants -/

/-- The majorant of the blocks `{2, 5}` and `{1, 4}`. -/
@[expose] noncomputable def jsB (a b : ℝ) : ℝ :=
  jdBl (-1) 2 0 a b + jdBl (-(5 / 4)) 2 0 a b + jdBl (-(7 / 4)) (-(1 / 4)) (-(1 / 4)) a b +
    jdBl (-(7 / 4)) (-(1 / 4)) (-(1 / 4)) b a

/-- The majorant of the outer block `{0, 3}`. -/
@[expose] noncomputable def jsH (a b : ℝ) : ℝ := jdBl 0 4 0 a b + jdBl (-1) 2 0 a b

theorem measurable_jdBl' (p q r : ℝ) : Measurable (uncurry fun a b : ℝ => jdBl p q r a b) := by
  unfold jdBl jdTwo sepBlock uncurry; fun_prop

theorem measurable_jsB : Measurable (uncurry jsB) :=
  (((measurable_jdBl' _ _ _).add (measurable_jdBl' _ _ _)).add (measurable_jdBl' _ _ _)).add
    ((measurable_jdBl' _ _ _).comp measurable_swap)

theorem measurable_jsH : Measurable (uncurry jsH) :=
  (measurable_jdBl' _ _ _).add (measurable_jdBl' _ _ _)

theorem jsB_nonneg (ha : 0 < a) (hb : 0 < b) : 0 ≤ jsB a b :=
  add_nonneg (add_nonneg (add_nonneg (jdBl_nonneg _ _ _ ha hb) (jdBl_nonneg _ _ _ ha hb))
    (jdBl_nonneg _ _ _ ha hb)) (jdBl_nonneg _ _ _ hb ha)

theorem jsH_nonneg (ha : 0 < a) (hb : 0 < b) : 0 ≤ jsH a b :=
  add_nonneg (jdBl_nonneg _ _ _ ha hb) (jdBl_nonneg _ _ _ ha hb)

private theorem jdI_add_lt {f g : ℝ → ℝ → ℝ} (mf : Measurable (uncurry f))
    (f0 : ∀ a b, 0 < a → 0 < b → 0 ≤ f a b) (g0 : ∀ a b, 0 < a → 0 < b → 0 ≤ g a b)
    (hf : jdI (fun a b => ENNReal.ofReal (f a b)) < ∞)
    (hg : jdI (fun a b => ENNReal.ofReal (g a b)) < ∞) :
    jdI (fun a b => ENNReal.ofReal (f a b + g a b)) < ∞ := by
  refine lt_of_eq_of_lt ?_ (ENNReal.add_lt_top.2 ⟨hf, hg⟩)
  have h1 (a : ℝ) : Measurable fun b => ENNReal.ofReal (f a b) :=
    (mf.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have h2 : Measurable fun a => ∫⁻ b in Ioi (0 : ℝ), ENNReal.ofReal (f a b) :=
    (show Measurable (uncurry fun a b => ENNReal.ofReal (f a b)) from
      mf.ennreal_ofReal).lintegral_prod_right'
  unfold jdI
  rw [← lintegral_add_left h2]
  refine setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
  beta_reduce
  rw [← lintegral_add_left (h1 a)]
  exact setLIntegral_congr_fun measurableSet_Ioi fun b hb =>
    ENNReal.ofReal_add (f0 a b ha hb) (g0 a b ha hb)

private theorem jdI_swap {f : ℝ → ℝ → ℝ≥0∞} (hf : Measurable (uncurry f)) :
    jdI (fun a b => f b a) = jdI f := by
  unfold jdI
  exact lintegral_lintegral_swap (hf.comp measurable_swap).aemeasurable

theorem jdI_jsB : jdI (fun a b => ENNReal.ofReal (jsB a b)) < ∞ := by
  have p (p q r : ℝ) : ∀ a b : ℝ, 0 < a → 0 < b → 0 ≤ jdBl p q r a b := fun a b ha hb =>
    jdBl_nonneg p q r ha hb
  have h3 : jdI (fun a b => ENNReal.ofReal (jdBl (-(7 / 4)) (-(1 / 4)) (-(1 / 4)) a b)) < ∞ :=
    jdI_jdBl_lt_top (by norm_num) (by norm_num) (by norm_num)
  refine jdI_add_lt (((measurable_jdBl' _ _ _).add (measurable_jdBl' _ _ _)).add
    (measurable_jdBl' _ _ _)) (fun a b ha hb => add_nonneg (add_nonneg (p _ _ _ a b ha hb)
      (p _ _ _ a b ha hb)) (p _ _ _ a b ha hb)) (fun a b ha hb => p _ _ _ b a hb ha) ?_
    ((jdI_swap (measurable_jdBl _ _ _)).trans_lt h3)
  refine jdI_add_lt ((measurable_jdBl' _ _ _).add (measurable_jdBl' _ _ _))
    (fun a b ha hb => add_nonneg (p _ _ _ a b ha hb) (p _ _ _ a b ha hb)) (p _ _ _) ?_ h3
  exact jdI_add_lt (measurable_jdBl' _ _ _) (p _ _ _) (p _ _ _)
    (jdI_jdBl_lt_top (by norm_num) (by norm_num) (by norm_num))
    (jdI_jdBl_lt_top (by norm_num) (by norm_num) (by norm_num))

theorem jdI_jsH : jdI (fun a b => ENNReal.ofReal (jsH a b)) < ∞ :=
  jdI_add_lt (measurable_jdBl' _ _ _) (fun _ _ => jdBl_nonneg _ _ _)
    (fun _ _ => jdBl_nonneg _ _ _) (jdI_jdBl_lt_top (by norm_num) (by norm_num) (by norm_num))
    (jdI_jdBl_lt_top (by norm_num) (by norm_num) (by norm_num))

/-- **A product of functions of the three blocks is integrable**, with the line `4` shifted or
not. -/
theorem jsProd_integrable {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun α : Fin 6 → ℝ => jsB (α 2) (α 5) * jsB (α 1) (jdB s α) * jsH (α 0) (α 3))
      jdOrth := by
  have mD : Measurable jdDel := by unfold jdDel jV; fun_prop
  have mB : Measurable (jdB s) := by unfold jdB; fun_prop
  have q (i : Fin 6) : Measurable fun α : Fin 6 → ℝ => α i := measurable_pi_apply i
  have m1 : Measurable fun α : Fin 6 → ℝ => jsB (α 2) (α 5) :=
    measurable_jsB.comp (f := fun α : Fin 6 → ℝ => (α 2, α 5)) ((q 2).prodMk (q 5))
  have m2 : Measurable fun α : Fin 6 → ℝ => jsB (α 1) (jdB s α) :=
    measurable_jsB.comp (f := fun α : Fin 6 → ℝ => (α 1, jdB s α)) ((q 1).prodMk mB)
  have m3 : Measurable fun α : Fin 6 → ℝ => jsH (α 0) (α 3) :=
    measurable_jsH.comp (f := fun α : Fin 6 → ℝ => (α 0, α 3)) ((q 0).prodMk (q 3))
  refine ⟨((m1.mul m2).mul m3).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.mul_lt_top jdI_jsB jdI_jsB) jdI_jsH)
  refine le_trans (le_of_eq ?_) (jd_three_block (f := fun a b => ENNReal.ofReal (jsB a b))
    (g := fun a b => ENNReal.ofReal (jsB a b)) (h := fun a b => ENNReal.ofReal (jsH a b))
    measurable_jsB.ennreal_ofReal measurable_jsB.ennreal_ofReal measurable_jsH.ennreal_ofReal
    (τ₁ := fun α => max (s * jdDel α) 0) (τ₂ := fun _ => 0)
    ((mD.const_mul s).max measurable_const) measurable_const
    (fun _ => le_max_right _ _) (fun _ => le_rfl) ?_ fun _ _ _ _ => rfl)
  · refine setLIntegral_congr_fun measurableSet_jdOrth fun α hα => ?_
    have h := mem_jdOrth.1 hα
    have b1 := jsB_nonneg (h 2) (h 5)
    have b2 := jsB_nonneg (h 1) (jdB_pos h hs)
    have w : max (s * jdDel α) 0 = s * jdDel α := max_eq_left (mul_nonneg hs (jdDel_pos h).le)
    beta_reduce
    rw [Real.enorm_of_nonneg (mul_nonneg (mul_nonneg b1 b2) (jsH_nonneg (h 0) (h 3))),
      ENNReal.ofReal_mul (mul_nonneg b1 b2), ENNReal.ofReal_mul b1, w, add_zero, jdB]
  · intro x c i hi
    fin_cases hi <;> simp [jdDel, jV]

/-! ### Bounds by the majorants -/

/-- The sharp and the on-shell exponential, and their sum. -/
@[expose] noncomputable def jsX (a b : ℝ) : ℝ := Real.exp (-a) + Real.exp (-(b ^ 2 / (a + b)))

theorem jsX_pos (a b : ℝ) : 0 < jsX a b := add_pos (Real.exp_pos _) (Real.exp_pos _)

private theorem shell (ha : 0 < a) (hb : 0 < b) : 0 ≤ b ^ 2 / (a + b) ∧ b ^ 2 / (a + b) ≤ a + b :=
  ⟨by positivity, (div_le_iff₀ (add_pos ha hb)).2 (by nlinarith)⟩

/-- **The gain of the change of damping.** -/
theorem jsGain (ha : 0 < a) (hb : 0 < b) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    |Real.exp (-a) - Real.exp (-(b ^ 2 / (a + b)))| ≤ (a + b) ^ σ * jsX a b := by
  obtain ⟨q0, q1⟩ := shell ha hb
  have hV := add_pos ha hb
  have E1 := Real.exp_pos (-a); have E2 := Real.exp_pos (-(b ^ 2 / (a + b)))
  have key (p q : ℝ) (hp : 0 ≤ p) (hq : q ≤ a + b) :
      Real.exp (-p) - Real.exp (-q) ≤ (a + b) * Real.exp (-p) := by
    have h := Real.add_one_le_exp (p - q)
    have e : Real.exp (-q) = Real.exp (-p) * Real.exp (p - q) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]; nlinarith [Real.exp_pos (-p)]
  have k1 := key a (b ^ 2 / (a + b)) ha.le q1
  have k2 := key (b ^ 2 / (a + b)) a q0 (by linarith)
  have m1 : |Real.exp (-a) - Real.exp (-(b ^ 2 / (a + b)))| ≤ (a + b) * jsX a b := by
    unfold jsX
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have m2 : |Real.exp (-a) - Real.exp (-(b ^ 2 / (a + b)))| ≤ 1 * jsX a b := by
    unfold jsX
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rcases le_total (a + b) 1 with h | h
  · refine m1.trans (mul_le_mul_of_nonneg_right ?_ (jsX_pos a b).le)
    calc a + b = (a + b) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hV h h1
  · exact m2.trans (mul_le_mul_of_nonneg_right (Real.one_le_rpow h h0) (jsX_pos a b).le)

/-- **The main bound of a block density.** -/
theorem jsB_core (ha : 0 < a) (hb : 0 < b) {e e' : ℝ} (he : -(1 / 4) ≤ e) (he' : -(1 / 4) ≤ e') :
    jdTwo (a + b) * ((a + b) ^ (-(7 / 4) : ℝ) * (b / (a + b)) ^ e * (a / (a + b)) ^ e' *
      jsX a b) ≤ jsB a b := by
  have hV := add_pos ha hb
  have x0 : 0 < b / (a + b) := div_pos hb hV
  have x1 : b / (a + b) ≤ 1 := (div_le_one hV).2 (by linarith)
  have y0 : 0 < a / (a + b) := div_pos ha hV
  have y1 : a / (a + b) ≤ 1 := (div_le_one hV).2 (by linarith)
  have t0 := jdTwo_nonneg hV
  have l1 := Real.rpow_le_rpow_of_exponent_ge x0 x1 he
  have l2 := Real.rpow_le_rpow_of_exponent_ge y0 y1 he'
  have E1 : Real.exp (-(b ^ 2 / (a + b))) = Real.exp (-((a + b) * (b / (a + b)) ^ 2)) := by
    congr 2; field_simp
  have E2 : Real.exp (-a) ≤ Real.exp (-((b + a) * (a / (b + a)) ^ 2)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have e : (b + a) * (a / (b + a)) ^ 2 = a * (a / (a + b)) := by
      rw [add_comm b a]; field_simp
    rw [e]; exact mul_le_of_le_one_right ha.le y1
  have r1 : 0 ≤ jdBl (-1) 2 0 a b + jdBl (-(5 / 4)) 2 0 a b :=
    add_nonneg (jdBl_nonneg _ _ _ ha hb) (jdBl_nonneg _ _ _ ha hb)
  calc _ ≤ jdTwo (a + b) * ((a + b) ^ (-(7 / 4) : ℝ) * (b / (a + b)) ^ (-(1 / 4) : ℝ) *
        (a / (a + b)) ^ (-(1 / 4) : ℝ) * (Real.exp (-((b + a) * (a / (b + a)) ^ 2)) +
          Real.exp (-((a + b) * (b / (a + b)) ^ 2)))) := by
        rw [jsX, E1]; gcongr
    _ = jdBl (-(7 / 4)) (-(1 / 4)) (-(1 / 4)) a b + jdBl (-(7 / 4)) (-(1 / 4)) (-(1 / 4)) b a := by
        simp only [jdBl, sepBlock, add_comm b a]; ring
    _ ≤ _ := by unfold jsB; linarith

private theorem jdBl_eq (ha : 0 < a) (hb : 0 < b) (p q : ℝ) : jdBl p q 0 a b =
    jdTwo (a + b) * ((a + b) ^ p * (b / (a + b)) ^ q * Real.exp (-(b ^ 2 / (a + b)))) := by
  have hV := (add_pos ha hb).ne'
  rw [jdBl, sepBlock, Real.rpow_zero, mul_one]
  congr 4; field_simp

theorem jsB_one (ha : 0 < a) (hb : 0 < b) : jdTwo (a + b) * ((a + b)⁻¹ * (b / (a + b)) ^ 2 *
    Real.exp (-(b ^ 2 / (a + b)))) ≤ jsB a b := by
  have e := jdBl_eq ha hb (-1) 2
  rw [Real.rpow_neg_one, Real.rpow_two] at e
  rw [← e]; unfold jsB
  linarith [jdBl_nonneg (-(5 / 4)) 2 0 ha hb, jdBl_nonneg (-(7 / 4)) (-(1 / 4)) (-(1 / 4)) ha hb,
    jdBl_nonneg (-(7 / 4)) (-(1 / 4)) (-(1 / 4)) hb ha]

theorem jsB_two (ha : 0 < a) (hb : 0 < b) : jdTwo (a + b) * ((a + b) ^ (-(5 / 4) : ℝ) *
    (b / (a + b)) ^ 2 * Real.exp (-(b ^ 2 / (a + b)))) ≤ jsB a b := by
  have e := jdBl_eq ha hb (-(5 / 4)) 2
  rw [Real.rpow_two] at e
  rw [← e]; unfold jsB
  linarith [jdBl_nonneg (-1) 2 0 ha hb, jdBl_nonneg (-(7 / 4)) (-(1 / 4)) (-(1 / 4)) ha hb,
    jdBl_nonneg (-(7 / 4)) (-(1 / 4)) (-(1 / 4)) hb ha]

/-- The outer block with a numerator `w ^ k z ^ c` of positive soft order. -/
theorem jsH_bound (ha : 0 < a) (hb : 0 < b) {k c : ℕ} (h : k = 0 ∧ 2 ≤ c ∨ k = 1) :
    jdTwo (a + b) * (b ^ 2 * (a + b)⁻¹ ^ 2 * ((a + b)⁻¹ ^ k * (b / (a + b)) ^ c) *
      Real.exp (-(b ^ 2 / (a + b)))) ≤ jsH a b := by
  have hV := add_pos ha hb
  have x0 : 0 < b / (a + b) := div_pos hb hV
  have x1 : b / (a + b) ≤ 1 := (div_le_one hV).2 (by linarith)
  have t0 := jdTwo_nonneg hV
  have e : b ^ 2 * (a + b)⁻¹ ^ 2 = (b / (a + b)) ^ 2 := by rw [div_eq_mul_inv]; ring
  rw [e]
  rcases h with ⟨rfl, hc⟩ | rfl
  · have h4 := jdBl_eq ha hb 0 4
    rw [Real.rpow_zero, one_mul, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] at h4
    have l := pow_le_pow_of_le_one x0.le x1 hc
    calc _ ≤ jdTwo (a + b) * ((b / (a + b)) ^ 2 * (1 * (b / (a + b)) ^ 2) *
          Real.exp (-(b ^ 2 / (a + b)))) := by rw [pow_zero]; gcongr
      _ = jdBl 0 4 0 a b := by rw [← Nat.cast_ofNat (R := ℝ) (n := 4), h4]; ring
      _ ≤ _ := le_add_of_nonneg_right (jdBl_nonneg _ _ _ ha hb)
  · have h2 := jdBl_eq ha hb (-1) 2
    rw [Real.rpow_neg_one, Real.rpow_two] at h2
    have l : (b / (a + b)) ^ c ≤ 1 := pow_le_one₀ x0.le x1
    calc _ ≤ jdTwo (a + b) * ((b / (a + b)) ^ 2 * ((a + b)⁻¹ ^ 1 * 1) *
          Real.exp (-(b ^ 2 / (a + b)))) := by gcongr
      _ = jdBl (-1) 2 0 a b := by rw [h2]; ring
      _ ≤ _ := le_add_of_nonneg_left (jdBl_nonneg _ _ _ ha hb)

end QED.ThreeLoopE.SetEF3j
