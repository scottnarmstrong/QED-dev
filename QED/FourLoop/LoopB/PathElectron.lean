/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.PathBound
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import QED.FourLoop.SetFour.OuterPowers

/-!
# Group IV(b): the electron line on the path as a weight

* `pathElec`: the inverse of the lower bound of the real part of an electron line on the path;
* `inv_re_electron_le`: the inverse of the real part is at most `pathElec`;
* `pathElec_large`: for `‖v‖ ≥ 1` it is at most a multiple of `‖v‖ ^ (-2)`;
* `pathElec_small`: near zero a power of `‖v‖ ^ n * ‖v‖ ^ (-2) * pathElec v` is integrable.
-/

@[expose] public section

open MeasureTheory QED.DimReg

namespace QED.FourLoop.LoopB.Link

/-- The inverse of the lower bound of the real part of an electron line on the path. -/
noncomputable def pathElec (v : Fin 4 → ℝ) : ℝ :=
  (3 / 4 * ∑ μ, v μ ^ 2 + len (fun b => v b.succ) / (1 + len fun b => v b.succ))⁻¹

theorem pathElec_nonneg (v : Fin 4 → ℝ) : 0 ≤ pathElec v := by
  have := len_nonneg fun b => v b.succ
  unfold pathElec
  positivity

theorem measurable_pathElec : Measurable pathElec := by
  unfold pathElec len
  fun_prop

theorem inv_re_electron_le {E : Fin 3} {M : ℝ} (i : Fin 2) (x : Point)
    (hx : x.1 (i.castLE (by norm_num)) ≠ 0) :
    (((formX E M).lineAt (gramAt pathShift 2 x) (linesX (![4, 5] i))).re)⁻¹ ≤
      pathElec (x.1 (i.castLE (by norm_num))) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  have h1 : 0 < ∑ μ, x.1 (i.castLE (by norm_num)) μ ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by
      have : x.1 (i.castLE (by norm_num)) j ≠ 0 := hj
      positivity⟩
  exact inv_anti₀ (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) h1) (len_div_nonneg _))
    (le_re_electron i x)

theorem sq_norm_le_sum (v : Fin 4 → ℝ) : ‖v‖ ^ 2 ≤ ∑ μ, v μ ^ 2 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun μ => ‖v μ‖₊
  have e : ‖v‖ = |v j| := by
    rw [← Real.norm_eq_abs, Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty, hj]
    rfl
  rw [e, sq_abs]
  exact Finset.single_le_sum (f := fun μ => v μ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

/-- **The weight for large momenta.** -/
theorem pathElec_large (v : Fin 4 → ℝ) (hv : 1 ≤ ‖v‖) :
    pathElec v ≤ 4 / 3 * ‖v‖ ^ (-2 : ℤ) := by
  have h1 := sq_norm_le_sum v
  have h2 := len_nonneg fun b => v b.succ
  have h3 : 0 < ‖v‖ := by linarith
  rw [zpow_neg, show ‖v‖ ^ (2 : ℤ) = ‖v‖ ^ 2 from zpow_ofNat _ 2,
    show 4 / 3 * (‖v‖ ^ 2)⁻¹ = (3 / 4 * ‖v‖ ^ 2)⁻¹ by rw [mul_inv]; norm_num]
  refine inv_anti₀ (by positivity) ?_
  have : 0 ≤ len (fun b => v b.succ) / (1 + len fun b => v b.succ) := by positivity
  linarith

/-! ### Powers near zero -/

theorem integrable_axis {s : ℝ} (hs : s < 1) :
    Integrable ((Metric.ball (0 : ℝ) 1).indicator fun x => |x| ^ (-s)) := by
  rw [integrable_indicator_iff measurableSet_ball]
  have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -s) (by linarith)
  have h1 : IntegrableOn (fun x : ℝ => |x| ^ (-s)) (Set.Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h).congr_fun
      (fun x hx => by simp only [abs_of_pos hx.1]) measurableSet_Ioc
  have h2 : IntegrableOn (fun x : ℝ => |x| ^ (-s)) (Set.Ico (-1) 0) := by
    have h3 := (h1.integrable_indicator measurableSet_Ioc).comp_neg
    rw [← integrable_indicator_iff measurableSet_Ico]
    refine h3.congr (.of_forall fun x => ?_)
    have e : -x ∈ Set.Ioc (0 : ℝ) 1 ↔ x ∈ Set.Ico (-1 : ℝ) 0 := by
      rw [Set.mem_Ioc, Set.mem_Ico]
      constructor <;> rintro ⟨h4, h5⟩ <;> constructor <;> linarith
    simp only [Set.indicator, e, abs_neg]
  have h4 : IntegrableOn (fun x : ℝ => |x| ^ (-s)) {0} := by
    rw [IntegrableOn, Measure.restrict_eq_zero.2 (by simp)]
    exact integrable_zero_measure
  refine ((h1.union h2).union h4).mono_set fun x hx => ?_
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hx
  rcases lt_trichotomy x 0 with h | h | h
  · exact .inl (.inr ⟨hx.1.le, h⟩)
  · exact .inr h
  · exact .inl (.inl ⟨h, hx.2.le⟩)

/-- A product of powers of the components is integrable near zero. -/
theorem integrableOn_axes {s : Fin 4 → ℝ} (hs : ∀ μ, s μ < 1) :
    IntegrableOn (fun v : Fin 4 → ℝ => ∏ μ, |v μ| ^ (-s μ)) {v | ‖v‖ < 1} := by
  have hm : MeasurableSet {v : Fin 4 → ℝ | ‖v‖ < 1} := measurableSet_lt measurable_norm
    measurable_const
  rw [← integrable_indicator_iff hm]
  refine (Integrable.fintype_prod fun μ => integrable_axis (hs μ)).congr (.of_forall fun v => ?_)
  by_cases hv : ‖v‖ < 1
  · rw [Set.indicator_of_mem (by exact hv)]
    refine Finset.prod_congr rfl fun μ _ => Set.indicator_of_mem ?_ _
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_le_pi_norm v μ).trans_lt hv
  · rw [Set.indicator_of_notMem (by exact hv)]
    have h1 : ∃ μ, 1 ≤ ‖v μ‖ := by
      by_contra! h
      exact hv ((pi_norm_lt_iff zero_lt_one).2 h)
    obtain ⟨μ, hμ⟩ := h1
    refine Finset.prod_eq_zero (Finset.mem_univ μ) (Set.indicator_of_notMem ?_ _)
    rw [Metric.mem_ball, dist_zero_right]
    exact hμ.not_gt

/-- The power that is needed near zero. -/
noncomputable def pathNeed (n : ℕ) : ℝ := max ((3 - n) / 4) ((4 - n) / 5)

/-- The power of the spatial components in the bound, for `n ≤ 3`. -/
noncomputable def expSpace : ℕ → ℝ | 0 => 12 / 5 | 1 => 9 / 5 | 2 => 1 | _ => 1 / 2

/-- The power of the energy in the bound. -/
noncomputable def expTime : ℕ → ℝ | 0 => 3 / 5 | 1 => 1 / 5 | _ => 0

/-- The bound near zero, with a number `q` below the length of the spatial part. -/
theorem pathElec_le {n : ℕ} (hn : n ≤ 3) {v : Fin 4 → ℝ} (hv : ‖v‖ < 1) {q : ℝ} (hq : 0 < q)
    (hq1 : q ≤ len fun b => v b.succ) (hq2 : q ≤ ‖v‖) (h0 : v 0 ≠ 0) :
    ‖v‖ ^ n * ‖v‖ ^ (-2 : ℤ) * pathElec v ≤ 7 * (q ^ (-expSpace n) * |v 0| ^ (-expTime n)) := by
  set r := len fun b => v b.succ with hr
  have hr0 : 0 < r := hq.trans_le hq1
  have hN : 0 < ‖v‖ := hq.trans_le hq2
  have hv0 : 0 < |v 0| := abs_pos.2 h0
  have hNv : |v 0| ≤ ‖v‖ := norm_le_pi_norm v 0
  have hs : ∑ μ, v μ ^ 2 = |v 0| ^ 2 + r ^ 2 := by
    rw [hr, len_sq, sq_abs, Fin.sum_univ_succ (n := 3)]
  have hr2 : r < 2 := by
    have h1 : r ^ 2 < 2 ^ 2 := by
      rw [hr, len_sq]
      have h2 (b : Fin 3) : v b.succ ^ 2 ≤ 1 := by
        have h3 : |v b.succ| ≤ 1 := (norm_le_pi_norm v b.succ).trans hv.le
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) h3
      rw [Fin.sum_univ_three]
      linarith [h2 0, h2 1, h2 2]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h1
  have hr3 : r / 3 ≤ r / (1 + r) := div_le_div_of_nonneg_left hr0.le (by linarith) (by linarith)
  have he : pathElec v = (3 / 4 * (|v 0| ^ 2 + r ^ 2) + r / (1 + r))⁻¹ := by rw [pathElec, hs]
  have he1 : pathElec v ≤ 3 * q ^ (-1 : ℝ) := by
    rw [he, Real.rpow_neg_one, show 3 * q⁻¹ = (q / 3)⁻¹ by rw [inv_div]; rfl]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [sq_nonneg |v 0|, sq_nonneg r]
  have hpow (a : ℝ) (ha : 0 ≤ a) : ‖v‖ ^ (-a) ≤ q ^ (-a) :=
    Real.rpow_le_rpow_of_nonpos hq hq2 (by linarith)
  have hpow' (a : ℝ) (ha : 0 ≤ a) : ‖v‖ ^ (-a) ≤ |v 0| ^ (-a) :=
    Real.rpow_le_rpow_of_nonpos hv0 hNv (by linarith)
  have hpe := pathElec_nonneg v
  -- the first three cases
  have main (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c = a + 1)
      (hX : ‖v‖ ^ n * ‖v‖ ^ (-2 : ℤ) = ‖v‖ ^ (-a) * ‖v‖ ^ (-b)) :
      ‖v‖ ^ n * ‖v‖ ^ (-2 : ℤ) * pathElec v ≤ 7 * (q ^ (-c) * |v 0| ^ (-b)) := by
    rw [hX, hc, show -(a + 1) = -a + -1 by ring, Real.rpow_add hq]
    calc _ ≤ q ^ (-a) * |v 0| ^ (-b) * (3 * q ^ (-1 : ℝ)) := by
          have := hpow a ha
          have := hpow' b hb
          gcongr
      _ = 3 * (q ^ (-a) * q ^ (-1 : ℝ) * |v 0| ^ (-b)) := by ring
      _ ≤ _ := by gcongr; norm_num
  have hz : ‖v‖ ^ (-2 : ℤ) = ‖v‖ ^ (-2 : ℝ) := by
    rw [← Real.rpow_intCast]
    norm_num
  interval_cases n
  · refine main (7 / 5) (3 / 5) _ (by norm_num) (by norm_num) (by norm_num [expSpace]) ?_
    rw [pow_zero, one_mul, hz, ← Real.rpow_add hN]
    norm_num
  · refine main (4 / 5) (1 / 5) _ (by norm_num) (by norm_num) (by norm_num [expSpace]) ?_
    rw [hz, ← Real.rpow_add hN, ← Real.rpow_natCast, ← Real.rpow_add hN]
    norm_num
  · refine main 0 0 _ le_rfl le_rfl (by norm_num [expSpace]) ?_
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_add hN, ← Real.rpow_add hN]
    norm_num
  · have hx : ‖v‖ ^ 3 * ‖v‖ ^ (-2 : ℤ) = ‖v‖ := by
      rw [zpow_neg, show ‖v‖ ^ (2 : ℤ) = ‖v‖ ^ 2 from zpow_ofNat _ 2]
      field_simp
    have hN1 : ‖v‖ ≤ |v 0| + r := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => ?_
      rw [Real.norm_eq_abs]
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have h1 := Finset.single_le_sum (f := fun μ => v μ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ μ)
      rw [hs] at h1
      nlinarith [mul_nonneg hv0.le hr0.le]
    -- the root of the length
    set u := √r with hu
    have hu0 : 0 < u := Real.sqrt_pos.2 hr0
    have hu2 : u ^ 2 = r := Real.sq_sqrt hr0.le
    have hqu : u⁻¹ ≤ q ^ (-(1 / 2) : ℝ) := by
      rw [Real.rpow_neg hq.le, ← Real.sqrt_eq_rpow]
      exact inv_anti₀ (Real.sqrt_pos.2 hq) (Real.sqrt_le_sqrt hq1)
    have hu3 : u ≤ 3 / 2 := by nlinarith
    rw [hx, he]
    simp only [expSpace, expTime, neg_zero, Real.rpow_zero, mul_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hqu (by norm_num))
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hu0]
    have h5 : ‖v‖ * u ≤ (|v 0| + r) * u := by gcongr
    refine h5.trans ?_
    have h6 : r * u ≤ 3 / 2 * r := by nlinarith
    have h7 : |v 0| * u ≤ (|v 0| ^ 2 + r) / 2 := by nlinarith [sq_nonneg (|v 0| - u)]
    nlinarith [sq_nonneg |v 0|, sq_nonneg r]

/-- **The weight near zero**: the powers up to the inverse of any number above `pathNeed n` are
integrable. -/
theorem pathElec_small {n : ℕ} (hn : n ≤ 3) {θ : ℝ} (hθ : pathNeed n < θ) :
    IntegrableOn (fun v : Fin 4 → ℝ => (‖v‖ ^ n * ‖v‖ ^ (-2 : ℤ) * pathElec v) ^ θ⁻¹)
      {v | ‖v‖ < 1} := by
  have hm : MeasurableSet {v : Fin 4 → ℝ | ‖v‖ < 1} := measurableSet_lt measurable_norm
    measurable_const
  have hθ1 : (3 - n : ℝ) / 4 < θ := (le_max_left _ _).trans_lt hθ
  have hθ2 : (4 - n : ℝ) / 5 < θ := (le_max_right _ _).trans_lt hθ
  have hθ0 : 0 < θ := by
    have : (n : ℝ) ≤ 3 := by exact_mod_cast hn
    linarith
  have ha : expSpace n / 3 * θ⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hθ0]
    interval_cases n <;> norm_num [expSpace] at hθ1 hθ2 ⊢ <;> linarith
  have hb : expTime n * θ⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hθ0]
    interval_cases n <;> norm_num [expTime] at hθ1 hθ2 ⊢ <;> linarith
  let s : Fin 4 → ℝ := Fin.cons (expTime n * θ⁻¹) fun _ => expSpace n / 3 * θ⁻¹
  have hs : ∀ μ, s μ < 1 := Fin.cases hb fun _ => ha
  refine Integrable.mono' ((integrableOn_axes hs).const_mul ((7 : ℝ) ^ θ⁻¹)) ?_ ?_
  · have := measurable_pathElec
    refine Measurable.aestronglyMeasurable ?_
    fun_prop
  have hne : ∀ᵐ v : Fin 4 → ℝ, ∀ μ, v μ ≠ 0 := ae_all_iff.2 fun μ =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin 4 => (volume : Measure ℝ)) μ).ae
      (Measure.ae_ne volume 0)
  rw [ae_restrict_iff' hm]
  filter_upwards [hne] with v hv hv1
  have h0 : 0 ≤ ‖v‖ ^ n * ‖v‖ ^ (-2 : ℤ) * pathElec v :=
    mul_nonneg (by positivity) (pathElec_nonneg v)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
  -- the geometric mean of the spatial components
  have hp (b : Fin 3) : 0 < |v b.succ| := abs_pos.2 (hv _)
  set q : ℝ := ∏ b : Fin 3, |v b.succ| ^ (1 / 3 : ℝ) with hq
  have hq0 : 0 < q := Finset.prod_pos fun b _ => Real.rpow_pos_of_pos (hp b) _
  have hqle (c : ℝ) (hc : ∀ b : Fin 3, |v b.succ| ≤ c) : q ≤ c := by
    have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
    calc q ≤ ∏ _b : Fin 3, c ^ (1 / 3 : ℝ) :=
          Finset.prod_le_prod₀ (fun b _ => by positivity) fun b _ =>
            Real.rpow_le_rpow (abs_nonneg _) (hc b) (by norm_num)
      _ = c := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
            ← Real.rpow_mul hc0]
          norm_num
  have h1 := pathElec_le hn hv1 hq0 (hqle _ fun b => by
    refine Real.abs_le_sqrt ?_
    exact Finset.single_le_sum (f := fun b : Fin 3 => v b.succ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ b)) (hqle _ fun b => norm_le_pi_norm v b.succ) (hv 0)
  refine (Real.rpow_le_rpow h0 h1 (by positivity)).trans (le_of_eq ?_)
  have hv0 : 0 < |v 0| := abs_pos.2 (hv 0)
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Fin.prod_univ_succ (n := 3), hq, ← Real.finsetProd_rpow _ _ (fun b _ => by positivity),
    ← Real.finsetProd_rpow _ _ (fun b _ => by positivity), ← Real.rpow_mul hv0.le]
  simp only [s, Fin.cons_zero, Fin.cons_succ]
  rw [mul_comm (∏ b : Fin 3, _), neg_mul]
  congr 2
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [← Real.rpow_mul (hp b).le, ← Real.rpow_mul (hp b).le]
  congr 1
  ring

end QED.FourLoop.LoopB.Link

end
