/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translation of a slowly decaying function on four-space

`surface`: if `f` is bounded by `C (1 + ‖x‖)⁻⁴` on four-space and `f x - f (x + k)` is integrable,
then the integral of this difference is zero, although `f` itself need not be integrable.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace QED.FourLoop.QuenchedLoop

/-- The damping factor `(1 + ‖x‖) ^ (-ε)` changes slowly. -/
theorem damp_le {E : Type*} [NormedAddCommGroup E] {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (x y : E) :
    |(1 + ‖x‖) ^ (-ε) - (1 + ‖y‖) ^ (-ε)| ≤ ‖x - y‖ * (1 + ‖x‖)⁻¹ := by
  have key {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
      0 ≤ a ^ (-ε) - b ^ (-ε) ∧ a ^ (-ε) - b ^ (-ε) ≤ (b - a) / b := by
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have e : b ^ (-ε) = a ^ (-ε) * (a / b) ^ ε := by
      rw [Real.div_rpow ha0.le hb0.le, Real.rpow_neg ha0.le, Real.rpow_neg hb0.le]
      have := (Real.rpow_pos_of_pos ha0 ε).ne'
      field_simp
    have h2 : a / b ≤ 1 := (div_le_one hb0).mpr hab
    have h3 : a / b ≤ (a / b) ^ ε := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity) h2 h1
    have h4 : (a / b) ^ ε ≤ 1 := Real.rpow_le_one (by positivity) h2 h0.le
    have h5 : a ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by linarith)
    have h6 : 0 ≤ a ^ (-ε) := Real.rpow_nonneg ha0.le _
    have h7 : (b - a) / b = 1 - a / b := by field_simp
    rw [e, h7]
    constructor <;> nlinarith
  have hx : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hy : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have hd : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
  obtain ⟨d1, d2⟩ := abs_le.mp hd
  have hx0 : 0 < 1 + ‖x‖ := by linarith
  have hy0 : 0 < 1 + ‖y‖ := by linarith
  rcases le_total (1 + ‖x‖) (1 + ‖y‖) with h | h
  · obtain ⟨k0, k1⟩ := key hx h
    rw [abs_of_nonneg k0]
    refine k1.trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul (by linarith) (inv_anti₀ hx0 h) (inv_nonneg.mpr hy0.le) (norm_nonneg _)
  · obtain ⟨k0, k1⟩ := key hy h
    rw [abs_sub_comm, abs_of_nonneg k0]
    refine k1.trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hx0.le)

/-- **Translation of a function that decays like the fourth power.** -/
theorem surface {f : (Fin 4 → ℝ) → ℂ} (hf : AEStronglyMeasurable f) {C : ℝ}
    (hb : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-4 : ℝ)) {k : Fin 4 → ℝ}
    (hi : Integrable fun x => f x - f (x + k)) : (∫ x, f x - f (x + k)) = 0 := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb 0)
  have hw (x : Fin 4 → ℝ) : 0 < 1 + ‖x‖ := by positivity
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he0 : ∀ n, 0 < δ n := fun n => Nat.one_div_pos_of_nat
  have he1 : ∀ n, δ n ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have he : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let φ : ℕ → (Fin 4 → ℝ) → ℝ := fun n x => (1 + ‖x‖) ^ (-δ n)
  have hφc (n : ℕ) : Continuous (φ n) :=
    (continuous_const.add continuous_norm).rpow_const fun x => .inl (hw x).ne'
  have hφ0 (n : ℕ) (x : Fin 4 → ℝ) : 0 ≤ φ n x := Real.rpow_nonneg (hw x).le _
  have hφ1 (n : ℕ) (x : Fin 4 → ℝ) : φ n x ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by linarith [he0 n])
  have hφt (x : Fin 4 → ℝ) : Tendsto (fun n => φ n x) atTop (𝓝 1) := by
    have : ContinuousAt (fun e : ℝ => (1 + ‖x‖) ^ (-e)) 0 :=
      (Real.continuousAt_const_rpow (hw x).ne').comp continuousAt_neg
    have h := this.tendsto.comp he
    rw [neg_zero, Real.rpow_zero] at h
    exact h
  have hdim : (Module.finrank ℝ (Fin 4 → ℝ) : ℝ) = 4 := by simp
  -- the damped integrals
  have h1 : Tendsto (fun n => ∫ x, (φ n x : ℂ) * (f x - f (x + k))) atTop
      (𝓝 (∫ x, f x - f (x + k))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x - f (x + k)‖) (fun n => ?_)
      hi.norm (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · exact (Complex.continuous_ofReal.comp (hφc n)).aestronglyMeasurable.mul
        hi.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ0 n x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 n x)
    · have := ((Complex.continuous_ofReal.tendsto _).comp (hφt x)).mul_const (f x - f (x + k))
      simpa using this
  have i1 (n : ℕ) : Integrable fun x => (φ n x : ℂ) * f x := by
    have hj : Integrable fun x : Fin 4 → ℝ => C * (1 + ‖x‖) ^ (-(4 + δ n)) :=
      (integrable_one_add_norm (by rw [hdim]; linarith [he0 n])).const_mul C
    refine hj.mono' ((Complex.continuous_ofReal.comp (hφc n)).aestronglyMeasurable.mul hf)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ0 n x)]
    refine (mul_le_mul_of_nonneg_left (hb x) (hφ0 n x)).trans (le_of_eq ?_)
    rw [neg_add, Real.rpow_add (hw x)]
    simp only [φ]
    ring
  have i2 (n : ℕ) : Integrable fun x => (φ n x : ℂ) * f (x + k) := by
    have h : Integrable fun x => (φ n x : ℂ) * (f x - f (x + k)) := by
      refine hi.norm.mono' ((Complex.continuous_ofReal.comp (hφc n)).aestronglyMeasurable.mul
        hi.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ0 n x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 n x)
    refine ((i1 n).sub h).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  have h2 (n : ℕ) : ∫ x, (φ n x : ℂ) * (f x - f (x + k)) =
      ∫ x, ((φ n x - φ n (x - k) : ℝ) : ℂ) * f x := by
    have e := integral_add_right_eq_self (μ := (volume : Measure (Fin 4 → ℝ)))
      (fun x => (φ n (x - k) : ℂ) * f x) k
    simp only [add_sub_cancel_right] at e
    have i3 : Integrable fun x => (φ n (x - k) : ℂ) * f x := by
      simpa using (i2 n).comp_sub_right k
    simp only [mul_sub, Complex.ofReal_sub, sub_mul]
    rw [integral_sub (i1 n) (i2 n), integral_sub (i1 n) i3, e]
  have h3 : Tendsto (fun n => ∫ x, ((φ n x - φ n (x - k) : ℝ) : ℂ) * f x) atTop (𝓝 0) := by
    have hj : Integrable fun x : Fin 4 → ℝ => (‖k‖ * C) * (1 + ‖x‖) ^ (-5 : ℝ) :=
      (integrable_one_add_norm (by rw [hdim]; norm_num)).const_mul _
    have := tendsto_integral_of_dominated_convergence
      (F := fun n x => ((φ n x - φ n (x - k) : ℝ) : ℂ) * f x) (f := fun _ => 0) _ (fun n => ?_) hj
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · simpa using this
    · have hc : Continuous fun x => φ n x - φ n (x - k) :=
        (hφc n).sub ((hφc n).comp (continuous_id.sub continuous_const))
      exact (Complex.continuous_ofReal.comp hc).aestronglyMeasurable.mul hf
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have a := damp_le (he0 n) (he1 n) x (x - k)
      rw [sub_sub_cancel] at a
      refine (mul_le_mul a (hb x) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
      have e : (1 + ‖x‖) ^ (-5 : ℝ) = (1 + ‖x‖)⁻¹ * (1 + ‖x‖) ^ (-4 : ℝ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add (hw x)]
        norm_num
      rw [e]
      ring
    · have a := (Complex.continuous_ofReal.tendsto _).comp ((hφt x).sub (hφt (x - k)))
      have := a.mul_const (f x)
      simpa using this
  simp only [h2] at h1
  exact tendsto_nhds_unique h1 h3

end QED.FourLoop.QuenchedLoop
end
