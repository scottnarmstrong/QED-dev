/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.PathElectron
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Group IV(c): powers near zero momentum

`integrableOn_small`: near zero a power of `‖v‖ ^ (-a) * pathElec v ^ p * ρ ^ (-s)` is integrable,
with the length `ρ` of the spatial part, if `a + p + s < 4 θ`, `a + 2 p + 2 s < 7 θ` and `s < 3 θ`.
The first condition is that of the scaling of all components, the second that of the scaling in
which the energy is the root of the spatial part, the third that of the spatial part alone. The
number `s` may have any sign.
-/

@[expose] public section

open MeasureTheory

namespace QED.FourLoop.LoopC

open QED.FourLoop.LoopB.Link (len len_nonneg len_sq pathElec pathElec_nonneg measurable_pathElec
  integrableOn_axes)

/-- The powers are distributed between the energy and the spatial part. -/
theorem exists_split {a p s θ : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (hθ : 0 < θ) (h1 : a + p + s < 4 * θ)
    (h2 : a + 2 * p + 2 * s < 7 * θ) (h3 : s < 3 * θ) : ∃ a' p' : ℝ, 0 ≤ a' ∧ a' ≤ a ∧ 0 ≤ p' ∧
      p' ≤ p ∧ a' + 2 * p' < θ ∧ a - a' + (p - p') + s < 3 * θ := by
  rcases lt_or_ge (a + 2 * p) θ with h | h
  · exact ⟨a, p, ha, le_rfl, hp, le_rfl, h, by linarith⟩
  rcases lt_or_ge a θ with h' | h'
  · obtain ⟨η, h4, h5⟩ : ∃ η, 0 < η ∧ η < min (θ - a) (7 * θ - (a + 2 * p + 2 * s)) :=
      exists_between (lt_min (by linarith) (by linarith))
    rw [lt_min_iff] at h5
    exact ⟨a, (θ - a - η) / 2, ha, le_rfl, by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨η, h4, h5⟩ : ∃ η, 0 < η ∧ η < min θ (4 * θ - (a + p + s)) :=
      exists_between (lt_min hθ (by linarith))
    rw [lt_min_iff] at h5
    exact ⟨θ - η, 0, by linarith, by linarith, le_rfl, hp, by linarith, by linarith⟩

/-- The spatial length is at most twice the maximum of the components. -/
theorem len_le (v : Fin 4 → ℝ) : len (fun b => v b.succ) ≤ 2 * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have h (b : Fin 3) : v b.succ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v b.succ) 2
  rw [len_sq, Fin.sum_univ_three]
  nlinarith [h 0, h 1, h 2, sq_nonneg ‖v‖]

/-- The bound near zero, with a number `q` below the length of the spatial part. -/
theorem small_le {a p s a' p' t : ℝ} (ha : a' ≤ a) (ha' : 0 ≤ a') (hp : p' ≤ p) (hp' : 0 ≤ p')
    (ht : 0 ≤ t) (hs : a - a' + (p - p') + s ≤ t) {v : Fin 4 → ℝ} (hv : ‖v‖ < 1) {q : ℝ}
    (hq : 0 < q) (hq1 : q ≤ len fun b => v b.succ) (h0 : v 0 ≠ 0) :
    ‖v‖ ^ (-a) * pathElec v ^ p * (len fun b => v b.succ) ^ (-s) ≤
      2 ^ (a - a') * 3 ^ (p - p') * (4 / 3) ^ p' * 2 ^ (t - (a - a' + (p - p') + s)) *
        (q ^ (-t) * |v 0| ^ (-(a' + 2 * p'))) := by
  set r := len fun b => v b.succ with hr
  have hr0 : 0 < r := hq.trans_le hq1
  have hv0 : 0 < |v 0| := abs_pos.2 h0
  have hNv : |v 0| ≤ ‖v‖ := norm_le_pi_norm v 0
  have hN : 0 < ‖v‖ := hv0.trans_le hNv
  have hrN : r ≤ 2 * ‖v‖ := len_le v
  have hr2 : r ≤ 2 := by linarith
  have hs2 : ∑ μ, v μ ^ 2 = |v 0| ^ 2 + r ^ 2 := by
    rw [hr, len_sq, sq_abs, Fin.sum_univ_succ (n := 3)]
  have hr3 : r / 3 ≤ r / (1 + r) := div_le_div_of_nonneg_left hr0.le (by linarith) (by linarith)
  have he : pathElec v = (3 / 4 * (|v 0| ^ 2 + r ^ 2) + r / (1 + r))⁻¹ := by rw [pathElec, hs2]
  have he1 : pathElec v ≤ 3 * r⁻¹ := by
    rw [he, show 3 * r⁻¹ = (r / 3)⁻¹ by rw [inv_div]; rfl]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [sq_nonneg |v 0|, sq_nonneg r]
  have he2 : pathElec v ≤ 4 / 3 * (|v 0| ^ 2)⁻¹ := by
    rw [he, show 4 / 3 * (|v 0| ^ 2)⁻¹ = (3 / 4 * |v 0| ^ 2)⁻¹ by rw [mul_inv]; norm_num]
    refine inv_anti₀ (by positivity) ?_
    have : 0 ≤ r / (1 + r) := by positivity
    nlinarith [sq_nonneg r]
  have hpe : 0 < pathElec v := by
    rw [he]
    positivity
  -- the four factors
  have f1 : ‖v‖ ^ (-(a - a')) ≤ 2 ^ (a - a') * r ^ (-(a - a')) := by
    have h : (2 : ℝ) ^ (a - a') * r ^ (-(a - a')) = (r / 2) ^ (-(a - a')) := by
      rw [Real.div_rpow hr0.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
    rw [h]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have f2 : ‖v‖ ^ (-a') ≤ |v 0| ^ (-a') := Real.rpow_le_rpow_of_nonpos hv0 hNv (by linarith)
  have f3 : pathElec v ^ (p - p') ≤ 3 ^ (p - p') * r ^ (-(p - p')) := by
    refine (Real.rpow_le_rpow hpe.le he1 (by linarith)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow hr0.le, Real.rpow_neg hr0.le]
  have f4 : pathElec v ^ p' ≤ (4 / 3) ^ p' * |v 0| ^ (-(2 * p')) := by
    refine (Real.rpow_le_rpow hpe.le he2 hp').trans (le_of_eq ?_)
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul hv0.le, Real.rpow_neg hv0.le]
    norm_num
  have f5 : r ^ (-(a - a' + (p - p') + s)) ≤ 2 ^ (t - (a - a' + (p - p') + s)) * q ^ (-t) := by
    rw [show -(a - a' + (p - p') + s) = (t - (a - a' + (p - p') + s)) + -t by ring,
      Real.rpow_add hr0]
    exact mul_le_mul (Real.rpow_le_rpow hr0.le hr2 (by linarith))
      (Real.rpow_le_rpow_of_nonpos hq hq1 (by linarith)) (by positivity) (by positivity)
  calc _ = ‖v‖ ^ (-(a - a')) * ‖v‖ ^ (-a') * (pathElec v ^ (p - p') * pathElec v ^ p') *
        r ^ (-s) := by
        rw [← Real.rpow_add hN, ← Real.rpow_add hpe]
        ring_nf
    _ ≤ 2 ^ (a - a') * r ^ (-(a - a')) * |v 0| ^ (-a') * (3 ^ (p - p') * r ^ (-(p - p')) *
        ((4 / 3) ^ p' * |v 0| ^ (-(2 * p')))) * r ^ (-s) := by gcongr
    _ = 2 ^ (a - a') * 3 ^ (p - p') * (4 / 3) ^ p' * (r ^ (-(a - a')) * r ^ (-(p - p')) *
        r ^ (-s)) * (|v 0| ^ (-a') * |v 0| ^ (-(2 * p'))) := by ring
    _ = 2 ^ (a - a') * 3 ^ (p - p') * (4 / 3) ^ p' * r ^ (-(a - a' + (p - p') + s)) *
        |v 0| ^ (-(a' + 2 * p')) := by
        rw [← Real.rpow_add hr0, ← Real.rpow_add hr0, ← Real.rpow_add hv0]
        ring_nf
    _ ≤ 2 ^ (a - a') * 3 ^ (p - p') * (4 / 3) ^ p' * (2 ^ (t - (a - a' + (p - p') + s)) *
        q ^ (-t)) * |v 0| ^ (-(a' + 2 * p')) := by gcongr
    _ = _ := by ring

/-- The function of the powers near zero. -/
noncomputable def smallFac (a p s : ℝ) (v : Fin 4 → ℝ) : ℝ :=
  ‖v‖ ^ (-a) * pathElec v ^ p * (len fun b => v b.succ) ^ (-s)

theorem measurable_smallFac (a p s : ℝ) : Measurable (smallFac a p s) := by
  have := measurable_pathElec
  unfold smallFac len
  fun_prop

theorem smallFac_nonneg (a p s : ℝ) (v : Fin 4 → ℝ) : 0 ≤ smallFac a p s v := by
  have h1 := pathElec_nonneg v
  have h2 := len_nonneg fun b => v b.succ
  unfold smallFac
  positivity

/-- **Powers near zero momentum are integrable** under three conditions on the exponents. -/
theorem integrableOn_small {a p s θ : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (hθ : 0 < θ)
    (h1 : a + p + s < 4 * θ) (h2 : a + 2 * p + 2 * s < 7 * θ) (h3 : s < 3 * θ) :
    IntegrableOn (fun v => smallFac a p s v ^ θ⁻¹) {v | ‖v‖ < 1} := by
  have hm : MeasurableSet {v : Fin 4 → ℝ | ‖v‖ < 1} := measurableSet_lt measurable_norm
    measurable_const
  obtain ⟨a', p', ha0, haa, hp0, hpp, hy, hr⟩ := exists_split ha hp hθ h1 h2 h3
  set t := max (a - a' + (p - p') + s) 0 with ht
  have ht3 : t < 3 * θ := max_lt hr (by linarith)
  have ht0 : 0 ≤ t := le_max_right _ _
  have hA : t / 3 * θ⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hθ]
    linarith
  have hB : (a' + 2 * p') * θ⁻¹ < 1 := by rwa [← div_eq_mul_inv, div_lt_one hθ]
  set C : ℝ := 2 ^ (a - a') * 3 ^ (p - p') * (4 / 3) ^ p' * 2 ^ (t - (a - a' + (p - p') + s))
    with hC
  have hC0 : 0 ≤ C := by positivity
  let e : Fin 4 → ℝ := Fin.cons ((a' + 2 * p') * θ⁻¹) fun _ => t / 3 * θ⁻¹
  have hs : ∀ μ, e μ < 1 := Fin.cases hB fun _ => hA
  refine Integrable.mono' ((integrableOn_axes hs).const_mul (C ^ θ⁻¹))
    ((measurable_smallFac a p s).pow_const _).aestronglyMeasurable ?_
  have hne : ∀ᵐ v : Fin 4 → ℝ, ∀ μ, v μ ≠ 0 := ae_all_iff.2 fun μ =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin 4 => (volume : Measure ℝ)) μ).ae
      (Measure.ae_ne volume 0)
  rw [ae_restrict_iff' hm]
  filter_upwards [hne] with v hv hv1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (smallFac_nonneg _ _ _ _) _)]
  -- the geometric mean of the spatial components
  have hb (b : Fin 3) : 0 < |v b.succ| := abs_pos.2 (hv _)
  set q : ℝ := ∏ b : Fin 3, |v b.succ| ^ (1 / 3 : ℝ) with hq
  have hq0 : 0 < q := Finset.prod_pos fun b _ => Real.rpow_pos_of_pos (hb b) _
  have hqle : q ≤ len fun b => v b.succ := by
    have hc0 := len_nonneg fun b => v b.succ
    calc q ≤ ∏ _b : Fin 3, (len fun b => v b.succ) ^ (1 / 3 : ℝ) :=
          Finset.prod_le_prod₀ (fun b _ => by positivity) fun b _ =>
            Real.rpow_le_rpow (abs_nonneg _) (Real.abs_le_sqrt
              (Finset.single_le_sum (f := fun b : Fin 3 => v b.succ ^ 2) (fun _ _ => sq_nonneg _)
                (Finset.mem_univ b))) (by norm_num)
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
            ← Real.rpow_mul hc0]
          norm_num
  have h4 : smallFac a p s v ≤ C * (q ^ (-t) * |v 0| ^ (-(a' + 2 * p'))) :=
    small_le haa ha0 hpp hp0 ht0 (le_max_left _ _) hv1 hq0 hqle (hv 0) (s := s)
  clear_value C
  refine (Real.rpow_le_rpow (smallFac_nonneg _ _ _ _) h4 (by positivity)).trans (le_of_eq ?_)
  have hv0 : 0 < |v 0| := abs_pos.2 (hv 0)
  rw [Real.mul_rpow hC0 (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Fin.prod_univ_succ (n := 3), hq, ← Real.finsetProd_rpow _ _ (fun b _ => by positivity),
    ← Real.finsetProd_rpow _ _ (fun b _ => by positivity), ← Real.rpow_mul hv0.le]
  simp only [e, Fin.cons_zero, Fin.cons_succ]
  rw [mul_comm (∏ b : Fin 3, _), neg_mul]
  congr 2
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [← Real.rpow_mul (hb b).le, ← Real.rpow_mul (hb b).le]
  congr 1
  ring

/-- **The case without the spatial length**, with natural numbers as powers. -/
theorem integrableOn_small_nat {a p : ℕ} {θ : ℝ} (hθ : 0 < θ) (h1 : (a + p : ℝ) < 4 * θ)
    (h2 : (a + 2 * p : ℝ) < 7 * θ) :
    IntegrableOn (fun v : Fin 4 → ℝ => ((‖v‖ ^ a)⁻¹ * pathElec v ^ p) ^ θ⁻¹) {v | ‖v‖ < 1} := by
  refine (integrableOn_small (s := 0) (Nat.cast_nonneg a) (Nat.cast_nonneg p) hθ (by linarith)
    (by linarith) (by linarith)).congr_fun (fun v _ => ?_)
      (measurableSet_lt measurable_norm measurable_const)
  simp only [smallFac, neg_zero, Real.rpow_zero, mul_one, Real.rpow_natCast,
    Real.rpow_neg (norm_nonneg v)]

end QED.FourLoop.LoopC

end
