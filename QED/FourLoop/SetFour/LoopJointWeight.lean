/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopRadBoundB

/-!
# Power counting for a loop and an inner photon together

`L` is the momentum of the loop and `l` that of the inner photon. A line of the loop has the weight
`wt L`, a line inside the photon `wt (L + l)`, and a line of a subtraction at zero momentum `wt l`.

* `reach`: the product of weights of the loop with the subtracted corrections;
* `room`: the small extra power `(1 + ‖L‖ + ‖l‖) ^ (1/8)`;
* `room_mul_reach_le`: their product is bounded by `peak`, a sum of two products of powers which
  are integrable one momentum after the other;
* `integrable_peak`: `peak`, divided by the square of `l`, is integrable in both momenta.
-/

@[expose] public section

open MeasureTheory
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB.Joint

/-- The weights of the loop with one subtracted correction. -/
noncomputable def reach (x : E4 × E4) : ℝ :=
  wt x.1 ^ 4 * (wt x.2 ^ 2 * wt (x.1 + x.2) + wt x.2 * wt (x.1 + x.2) ^ 2 + wt (x.1 + x.2) ^ 3)

/-- A small power of both momenta. -/
noncomputable def room (x : E4 × E4) : ℝ := (1 + ‖x.1‖ + ‖x.2‖) ^ (1 / 8 : ℝ)

/-- The integrable bound. -/
noncomputable def peak (x : E4 × E4) : ℝ :=
  wt x.1 ^ (17 / 4 : ℝ) * wt x.2 ^ (5 / 2 : ℝ) +
    wt (x.1 + x.2) ^ (17 / 4 : ℝ) * wt x.2 ^ (5 / 2 : ℝ)

/-! ### The inequality -/

/-- The eighth root. -/
private theorem exists_eighth {x : ℝ} (hx : 0 < x) : ∃ a, 0 < a ∧ x = a ^ 8 ∧
    x ^ (1 / 8 : ℝ) = a ∧ x ^ (17 / 4 : ℝ) = a ^ 34 ∧ x ^ (5 / 2 : ℝ) = a ^ 20 := by
  have h (n : ℕ) (e : ℝ) (he : e = 1 / 8 * n) : x ^ e = (x ^ (1 / 8 : ℝ)) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, he]
  refine ⟨x ^ (1 / 8 : ℝ), by positivity, ?_, rfl, h 34 _ (by norm_num), h 20 _ (by norm_num)⟩
  rw [← h 8 1 (by norm_num), Real.rpow_one]

/-- Both momenta are at most of the order of their sum. -/
private theorem spread {a b c w : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hw : 0 < w)
    (h1 : c ≤ 4 * a ^ 8) (h2 : c ≤ 4 * b ^ 8) (h3 : w ^ 8 * (a ^ 8 * b ^ 8) ≤ 1) :
    w * ((a ^ 8) ^ 4 * ((b ^ 8) ^ 2 * c + b ^ 8 * c ^ 2 + c ^ 3)) ≤ 96 * (a ^ 34 * b ^ 20) := by
  have e1 : c ≤ 4 * (a ^ 3 * b ^ 5) := by
    refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) ?_
    calc c ^ 8 = c ^ 3 * c ^ 5 := by ring
      _ ≤ (4 * a ^ 8) ^ 3 * (4 * b ^ 8) ^ 5 := by gcongr
      _ = (4 * (a ^ 3 * b ^ 5)) ^ 8 := by ring
  have e2 : w * (a * b) ≤ 1 := by
    refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) zero_le_one ?_
    calc (w * (a * b)) ^ 8 = w ^ 8 * (a ^ 8 * b ^ 8) := by ring
      _ ≤ 1 ^ 8 := by simpa using h3
  have e3 : (b ^ 8) ^ 2 * c + b ^ 8 * c ^ 2 + c ^ 3 ≤ 21 * (b ^ 16 * c) := by
    calc _ = b ^ 16 * c + b ^ 8 * c * c + c * c * c := by ring
      _ ≤ b ^ 16 * c + b ^ 8 * (4 * b ^ 8) * c + 4 * b ^ 8 * (4 * b ^ 8) * c := by gcongr
      _ = _ := by ring
  calc _ ≤ w * ((a ^ 8) ^ 4 * (21 * (b ^ 16 * (4 * (a ^ 3 * b ^ 5))))) := by
        gcongr
        exact e3.trans (by gcongr)
    _ = 84 * (w * (a * b)) * (a ^ 34 * b ^ 20) := by ring
    _ ≤ 96 * 1 * (a ^ 34 * b ^ 20) := by gcongr; norm_num
    _ = _ := by ring

/-- The sum of the momenta is small compared with both. -/
private theorem close {a b c w : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1) (hw : 0 < w)
    (h1 : b ≤ c) (h2 : a ≤ 2 * b ^ 8) (h3 : w ^ 8 * b ^ 8 ≤ 3) :
    w * (a ^ 4 * ((b ^ 8) ^ 2 * c ^ 8 + b ^ 8 * (c ^ 8) ^ 2 + (c ^ 8) ^ 3)) ≤
      96 * (c ^ 34 * b ^ 20) := by
  have hc : 0 < c := hb.trans_le h1
  have e2 : w * b ≤ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) zero_le_two ?_
    calc (w * b) ^ 8 = w ^ 8 * b ^ 8 := by ring
      _ ≤ 2 ^ 8 := h3.trans (by norm_num)
  have e3 : (b ^ 8) ^ 2 * c ^ 8 + b ^ 8 * (c ^ 8) ^ 2 + (c ^ 8) ^ 3 ≤ 3 * c ^ 24 := by
    calc _ ≤ (c ^ 8) ^ 2 * c ^ 8 + c ^ 8 * (c ^ 8) ^ 2 + (c ^ 8) ^ 3 := by gcongr
      _ = _ := by ring
  have e4 : b ^ 11 ≤ c ^ 10 := by
    calc b ^ 11 = b ^ 10 * b := by ring
      _ ≤ c ^ 10 * 1 := by gcongr
      _ = _ := mul_one _
  calc _ ≤ w * ((2 * b ^ 8) ^ 4 * (3 * c ^ 24)) := by gcongr
    _ = 48 * (w * b) * (b ^ 20 * b ^ 11 * c ^ 24) := by ring
    _ ≤ 48 * 2 * (b ^ 20 * c ^ 10 * c ^ 24) := by gcongr
    _ = _ := by ring

/-- **The power counting of both momenta together.** -/
theorem room_mul_reach_le (x : E4 × E4) : room x * reach x ≤ 96 * peak x := by
  obtain ⟨a, ha, ea, -, a1, a2⟩ := exists_eighth (wt_pos x.1)
  obtain ⟨b, hb, eb, -, b1, b2⟩ := exists_eighth (wt_pos x.2)
  obtain ⟨c, hc, ec, -, c1, c2⟩ := exists_eighth (wt_pos (x.1 + x.2))
  have h0 : 0 < 1 + ‖x.1‖ + ‖x.2‖ := by positivity
  obtain ⟨w, hw, ew, e0, -, -⟩ := exists_eighth h0
  have n1 := norm_nonneg x.1
  have n2 := norm_nonneg x.2
  have n3 := norm_nonneg (x.1 + x.2)
  have t1 : ‖x.1‖ ≤ ‖x.1 + x.2‖ + ‖x.2‖ := by simpa using norm_sub_le (x.1 + x.2) x.2
  have t2 : ‖x.2‖ ≤ ‖x.1 + x.2‖ + ‖x.1‖ := by simpa using norm_sub_le (x.1 + x.2) x.1
  have inv {u v k : ℝ} (hu : 0 < u) (hv : 0 < v) (h : v ≤ k * u) : u⁻¹ ≤ k * v⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hv, inv_mul_le_iff₀ hu]
    linarith
  rw [room, reach, peak, e0, a1, b2, c1]
  by_cases h : 1 + ‖x.1‖ ≤ 4 * (1 + ‖x.1 + x.2‖) ∧ 1 + ‖x.2‖ ≤ 4 * (1 + ‖x.1 + x.2‖)
  · have h1 : wt (x.1 + x.2) ≤ 4 * a ^ 8 := by
      rw [← ea]
      exact inv (by positivity) (by positivity) h.1
    have h2 : wt (x.1 + x.2) ≤ 4 * b ^ 8 := by
      rw [← eb]
      exact inv (by positivity) (by positivity) h.2
    have h3 : w ^ 8 * (a ^ 8 * b ^ 8) ≤ 1 := by
      rw [← ea, ← eb, ← ew, wt, wt, ← mul_inv, ← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith [mul_nonneg n1 n2]
    have := spread ha hb (wt_pos (x.1 + x.2)) hw h1 h2 h3
    rw [← ea, ← eb] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact le_add_of_nonneg_right (by positivity)
  · have h1 : ‖x.1 + x.2‖ ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ 2 * ‖x.1‖ + 1 ∧ ‖x.1‖ ≤ 2 * ‖x.2‖ + 2 := by
      rcases not_and_or.1 h with h | h <;> push Not at h <;>
        exact ⟨by linarith, by linarith, by linarith⟩
    have h2 : b ≤ c := by
      refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) hc.le ?_
      rw [← eb, ← ec]
      exact inv_anti₀ (by positivity) (by linarith)
    have hb1 : b ≤ 1 := by
      refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) zero_le_one ?_
      rw [← eb, one_pow]
      exact wt_le_one _
    have h3 : wt x.1 ≤ 2 * b ^ 8 := by
      rw [← eb]
      exact inv (by positivity) (by positivity) (by linarith)
    have h4 : w ^ 8 * b ^ 8 ≤ 3 := by
      rw [← eb, ← ew, wt, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have := close (wt_pos x.1) hb hb1 hw h2 h3 h4
    rw [← eb, ← ec] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact le_add_of_nonneg_left (by positivity)

/-! ### The integrability of the bound -/

/-- The propagator of the inner photon with some decay at infinity. -/
theorem integrable_photon {r : ℝ} (hr : 2 < r) :
    Integrable fun l : E4 => (sqE l)⁻¹ * wt l ^ r := by
  have hc : Continuous sqE := by unfold sqE; fun_prop
  have hm : Measurable fun l : E4 => (sqE l)⁻¹ * wt l ^ r :=
    hc.measurable.inv.mul (continuous_wt.measurable.pow_const r)
  have h1 := (integral_gauss_inv one_pos).1.const_mul (Real.exp 4)
  have h2 := (integrable_wt (r := r + 2) (by linarith)).const_mul 4
  refine (h1.add h2).mono' hm.aestronglyMeasurable (.of_forall fun l => ?_)
  have h0 := inv_nonneg.2 (sqE_nonneg l)
  have hw := wt_pos l
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  have p1 : 0 ≤ Real.exp 4 * (gaussE 1 l * (sqE l)⁻¹) :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (gaussE_pos 1 l).le h0)
  have p2 : 0 ≤ 4 * wt l ^ (r + 2) := by positivity
  rcases le_total ‖l‖ 1 with h | h
  · refine le_trans ?_ (le_add_of_nonneg_right p2)
    have h3 : sqE l ≤ 4 := by
      calc sqE l ≤ ∑ _μ : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun μ _ => by
            have := (norm_le_pi_norm l μ).trans h
            rw [← sq_abs]
            exact pow_le_one₀ (abs_nonneg _) this
        _ = 4 := by simp
    have h4 : 1 ≤ Real.exp 4 * gaussE 1 l := by
      rw [gaussE, ← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc (sqE l)⁻¹ * wt l ^ r ≤ (sqE l)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (wt_rpow_le_one l (by linarith)) h0
      _ ≤ (sqE l)⁻¹ * (Real.exp 4 * gaussE 1 l) := mul_le_mul_of_nonneg_left h4 h0
      _ = _ := by ring
  · refine le_trans ?_ (le_add_of_nonneg_left p1)
    have h3 : (sqE l)⁻¹ ≤ 4 * wt l ^ (2 : ℝ) := by
      have h4 := norm_sq_le_sqE l
      rw [Real.rpow_two, wt, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
        inv_mul_le_iff₀ (by nlinarith)]
      nlinarith
    calc (sqE l)⁻¹ * wt l ^ r ≤ 4 * wt l ^ (2 : ℝ) * wt l ^ r := by gcongr
      _ = 4 * wt l ^ (r + 2) := by rw [Real.rpow_add hw]; ring

/-- **The bound is integrable in both momenta.** -/
theorem integrable_peak : Integrable fun x : E4 × E4 => (sqE x.2)⁻¹ * peak x := by
  have h := (integrable_wt (r := 17 / 4) (by norm_num)).mul_prod
    (integrable_photon (r := 5 / 2) (by norm_num))
  have h' := (shear (ν := (volume : Measure E4)) (h := fun l => l)
    measurable_id).integrable_comp_of_integrable h
  refine (h.add h').congr (.of_forall fun x => ?_)
  simp only [Pi.add_apply, Function.comp_apply, peak]
  ring

end QED.FourLoop.LoopB.Joint

end
