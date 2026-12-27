/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopTensorB
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Power counting for the loop momentum

The weight `wt p = 1 / (1 + ‖p‖)` of a four-momentum stands for a propagator.

* `wt_mul_le`: two lines cannot both be soft if the difference of their momenta is large;
* `prod_wt_le`: a product of powers is at most the sum of the pure powers;
* `one_loop`: a product of powers of `wt (L + q i)` with a total power above `4` has an integral
  that is bounded uniformly in the momenta `q i`.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.FourLoop.LoopB

/-- The weight of a line with the momentum `p`. -/
noncomputable def wt (p : E4) : ℝ := (1 + ‖p‖)⁻¹

theorem wt_pos (p : E4) : 0 < wt p := by unfold wt; positivity

theorem wt_le_one (p : E4) : wt p ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg p))

theorem wt_neg (p : E4) : wt (-p) = wt p := by rw [wt, wt, norm_neg]

theorem continuous_wt : Continuous wt := by
  unfold wt
  exact (continuous_const.add continuous_norm).inv₀ fun p =>
    (add_pos_of_pos_of_nonneg one_pos (norm_nonneg p)).ne'

theorem wt_rpow_le_one (p : E4) {a : ℝ} (ha : 0 ≤ a) : wt p ^ a ≤ 1 :=
  Real.rpow_le_one (wt_pos p).le (wt_le_one p) ha

theorem wt_rpow_anti (p : E4) {a b : ℝ} (h : a ≤ b) : wt p ^ b ≤ wt p ^ a :=
  Real.rpow_le_rpow_of_exponent_ge (wt_pos p) (wt_le_one p) h

/-- **Two lines whose momenta differ by a hard momentum are not both soft.** -/
theorem wt_mul_le (p q : E4) : wt p * wt q ≤ wt (p - q) := by
  unfold wt
  rw [← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  have := norm_sub_le p q
  nlinarith [mul_nonneg (norm_nonneg p) (norm_nonneg q)]

/-- The power of a weight at a sum of momenta, at the cost of a negative power. -/
theorem wt_shift (p q : E4) : wt p ≤ wt (p + q) * (wt q)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (wt_pos q)]
  have h := wt_mul_le p (-q)
  rwa [wt_neg, sub_neg_eq_add] at h

/-- A product of powers of finitely many numbers in `(0, 1]` is at most the sum of the pure
powers. -/
theorem prod_wt_le {n : ℕ} (x a : Fin (n + 1) → ℝ) (hx : ∀ i, 0 < x i) (ha : ∀ i, 0 ≤ a i) :
    ∏ i, x i ^ a i ≤ ∑ i, x i ^ ∑ j, a j := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  calc ∏ i, x i ^ a i ≤ ∏ i, x m ^ a i := by
        gcongr with i hi
        · exact fun i _ => Real.rpow_nonneg (hx i).le _
        · exact (hx i).le
        · exact ha i
        · exact hm i hi
    _ = x m ^ ∑ j, a j := (Real.rpow_sum_of_pos (hx m) a Finset.univ).symm
    _ ≤ _ := Finset.single_le_sum (f := fun i => x i ^ ∑ j, a j)
        (fun i _ => Real.rpow_nonneg (hx i).le _) (Finset.mem_univ m)

/-! ### One loop -/

theorem integrable_wt {r : ℝ} (hr : 4 < r) : Integrable fun p : E4 => wt p ^ r := by
  have h := integrable_one_add_norm (E := E4) (μ := volume) (r := r) (by simpa using hr)
  refine h.congr (.of_forall fun p => ?_)
  change (1 + ‖p‖) ^ (-r) = ((1 + ‖p‖)⁻¹) ^ r
  rw [ Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]

/-- **One loop**: a product of weights with the total power `r > 4` has an integral that is bounded
uniformly in the momenta of the lines. -/
theorem one_loop {n : ℕ} (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 ≤ a i) (hr : 4 < ∑ i, a i) :
    ∃ C, 0 ≤ C ∧ ∀ q : Fin (n + 1) → E4, Integrable (fun L => ∏ i, wt (L + q i) ^ a i) ∧
      ∫ L, ∏ i, wt (L + q i) ^ a i ≤ C := by
  set r := ∑ i, a i
  have hw := integrable_wt hr
  refine ⟨(n + 1) * ∫ p, wt p ^ r, mul_nonneg (by positivity)
    (integral_nonneg fun p => Real.rpow_nonneg (wt_pos p).le _), fun q => ?_⟩
  have hs : Integrable fun L => ∑ i, wt (L + q i) ^ r :=
    integrable_finsetSum _ fun i _ => hw.comp_add_right (q i)
  have hle (L : E4) : ∏ i, wt (L + q i) ^ a i ≤ ∑ i, wt (L + q i) ^ r :=
    prod_wt_le (fun i => wt (L + q i)) a (fun i => wt_pos _) ha
  have h0 (L : E4) : 0 ≤ ∏ i, wt (L + q i) ^ a i :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (wt_pos _).le _
  have hc : Continuous fun L => ∏ i, wt (L + q i) ^ a i :=
    continuous_finsetProd _ fun i _ =>
      (continuous_wt.comp (continuous_id.add continuous_const)).rpow_const
        fun L => Or.inl (wt_pos _).ne'
  have hi : Integrable fun L => ∏ i, wt (L + q i) ^ a i := hs.mono' hc.aestronglyMeasurable
    (.of_forall fun L => by rw [Real.norm_of_nonneg (h0 L)]; exact hle L)
  refine ⟨hi, (integral_mono hi hs hle).trans_eq ?_⟩
  rw [integral_finsetSum _ fun i _ => hw.comp_add_right (q i)]
  simp only [fun i => integral_add_right_eq_self (μ := (volume : Measure E4))
    (fun p => wt p ^ r) (q i)]
  simp

end QED.FourLoop.LoopB

end
