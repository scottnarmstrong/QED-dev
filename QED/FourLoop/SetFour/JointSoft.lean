/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenMeasurable
public import QED.FourLoop.SetFour.OuterBound
public import QED.FourLoop.SetFour.GraphSoft
import QED.ChainProof.SetCMainBFub
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Powers of the denominator of an electron at rest

The denominator `k² + 2 i y k₀` of an electron line next to the rest momentum vanishes at `k = 0`,
and it is of order `|k|²` only for small energies. So the powers `-q` of its size with `q < 5/2`
are integrable at `k = 0` (`integrableOn_den`), although `|k|⁻⁴` is not.

`restSize k = 1 + 1 / |D(k)|` is the factor by which such a line exceeds the bound of a line off the
mass shell. `integrable_rows`: an integrable function which varies slowly in all momenta stays
integrable with the factors `restSize ^ (9/4)` of three independent lines.
-/

@[expose] public section

open MeasureTheory Set Metric
open QED.TotalProof.Lbl (electronDen)
open QED.FourLoop.LoopB (electronDen_im sq_le_electronDen)
open QED.FourLoop.Ring (integrable_mul_soft)
open QED.ChainProof.SetECtProj (rowv continuous_rowv)

namespace QED.FourLoop.OpenPhoton

private theorem integrableOn_energy {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    IntegrableOn (fun t : ℝ => ‖t‖ ^ (-a)) (ball 0 1) :=
  integrableOn_ball_of_norm_le_rpow (C := 1) (α := a) (by simp) (by simpa using ha1)
    (.of_forall fun t => by rw [Real.norm_of_nonneg (by positivity), one_mul])
    (measurable_norm.pow_const _).aestronglyMeasurable

private theorem integrableOn_space {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 3) :
    IntegrableOn (fun v : Fin 3 → ℝ => ‖v‖ ^ (-b)) (ball 0 1) :=
  integrableOn_ball_of_norm_le_rpow (C := 1) (α := b) (by simp) (by simpa using hb1)
    (.of_forall fun t => by rw [Real.norm_of_nonneg (by positivity), one_mul])
    (measurable_norm.pow_const _).aestronglyMeasurable

/-- **The powers of the denominator which are integrable at zero.** The exponent is `a + b`: the
part `a < 1` is taken by the energy, the part `2 b < 3` by the spatial momentum. -/
theorem integrableOn_den {y a b : ℝ} (hy : 0 < y) (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hb1 : 2 * b < 3) :
    IntegrableOn (fun k : Fin 4 → ℝ => ‖electronDen y k‖ ^ (-(a + b))) (ball 0 1) := by
  have h1 := ((integrableOn_energy ha ha1).integrable_indicator measurableSet_ball).mul_prod
    ((integrableOn_space (by linarith) hb1).integrable_indicator measurableSet_ball)
  have hm : Measurable fun k : Fin 4 → ℝ => ‖electronDen y k‖ ^ (-(a + b)) :=
    ((electronDen_measurable y).norm).pow_const _
  rw [← integrable_indicator_iff measurableSet_ball]
  have h2 : Integrable fun k : Fin 4 → ℝ => ((((2 * y) ^ (-a) *
      ((ball (0 : ℝ) 1).indicator (fun t : ℝ => ‖t‖ ^ (-a)) (k 0) *
        (ball (0 : Fin 3 → ℝ) 1).indicator (fun v => ‖v‖ ^ (-(2 * b)))
          (Fin.tail k)) : ℝ)) : ℂ) := by
    refine (QED.ChainProof.SetCMainB.integrable_fin_cons_iff (n := 3) _).mpr ?_
    have h := (h1.const_mul ((2 * y) ^ (-a))).ofReal (𝕜 := ℂ)
    simp only [Fin.cons_zero, Fin.tail_cons]
    exact h
  have h3 := h2.norm
  refine h3.mono' (hm.indicator measurableSet_ball).aestronglyMeasurable ?_
  have hz : ∀ᵐ k : Fin 4 → ℝ, k 0 ≠ 0 ∧ Fin.tail k ≠ 0 := by
    have e0 : ∀ᵐ k : Fin 4 → ℝ, k 0 ≠ 0 :=
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin 4 => (volume : Measure ℝ)) 0).ae
        (Measure.ae_ne volume 0)
    have e1 : ∀ᵐ k : Fin 4 → ℝ, k 1 ≠ 0 :=
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin 4 => (volume : Measure ℝ)) 1).ae
        (Measure.ae_ne volume 0)
    filter_upwards [e0, e1] with k h0 h1
    exact ⟨h0, fun h => h1 (congrFun h 0)⟩
  filter_upwards [hz] with k hk
  have hnn : 0 ≤ (2 * y) ^ (-a) *
      ((ball (0 : ℝ) 1).indicator (fun t : ℝ => ‖t‖ ^ (-a)) (k 0) *
        (ball (0 : Fin 3 → ℝ) 1).indicator (fun v => ‖v‖ ^ (-(2 * b))) (Fin.tail k)) :=
    mul_nonneg (by positivity) (mul_nonneg (indicator_nonneg (fun _ _ => by positivity) _)
      (indicator_nonneg (fun _ _ => by positivity) _))
  rw [Complex.norm_real, Real.norm_of_nonneg hnn]
  by_cases hb0 : k ∈ ball (0 : Fin 4 → ℝ) 1
  · have hn : ‖k‖ < 1 := by simpa using hb0
    have h4 : k 0 ∈ ball (0 : ℝ) 1 := by simpa using (norm_le_pi_norm k 0).trans_lt hn
    have ht : ‖Fin.tail k‖ ≤ ‖k‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l => norm_le_pi_norm k l.succ
    have h5 : Fin.tail k ∈ ball (0 : Fin 3 → ℝ) 1 := by simpa using ht.trans_lt hn
    rw [indicator_of_mem hb0, indicator_of_mem h4, indicator_of_mem h5,
      Real.norm_of_nonneg (by positivity)]
    have p0 : 0 < ‖k 0‖ := norm_pos_iff.mpr hk.1
    have p1 : 0 < ‖Fin.tail k‖ := norm_pos_iff.mpr hk.2
    have d0 : 2 * y * ‖k 0‖ ≤ ‖electronDen y k‖ := by
      refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
      rw [electronDen_im, abs_mul, abs_of_pos (by positivity : 0 < 2 * y), Real.norm_eq_abs]
    have d1 : ‖Fin.tail k‖ ^ 2 ≤ ‖electronDen y k‖ :=
      (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (sq_le_electronDen y k)
    have d2 : 0 < ‖electronDen y k‖ := (by positivity : 0 < 2 * y * ‖k 0‖).trans_le d0
    rw [neg_add, Real.rpow_add d2, ← mul_assoc, ← Real.mul_rpow (by positivity) p0.le]
    refine mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) d0 (by linarith)) ?_
      (by positivity) (by positivity)
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) d1 (by linarith)).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul p1.le]
    congr 1
    push_cast
    ring
  · rw [indicator_of_notMem hb0, norm_zero]
    exact hnn

/-! ### The factor of a line at rest -/

/-- `1 + 1 / |D(k)|` for the denominator `D(k)` of an electron at rest of mass `1`. -/
noncomputable def restSize (k : Fin 4 → ℝ) : ℝ := 1 + ‖electronDen 1 k‖⁻¹

theorem one_le_restSize (k : Fin 4 → ℝ) : 1 ≤ restSize k :=
  le_add_of_nonneg_right (inv_nonneg.2 (norm_nonneg _))

theorem restSize_pos (k : Fin 4 → ℝ) : 0 < restSize k := one_pos.trans_le (one_le_restSize k)

theorem measurable_restSize : Measurable restSize :=
  measurable_const.add (electronDen_measurable 1).norm.inv

theorem restSize_neg (k : Fin 4 → ℝ) : restSize (-k) = restSize k := by
  have e : electronDen 1 (-k) = (starRingEnd ℂ) (electronDen 1 k) := by
    have h2 : (starRingEnd ℂ) 2 = 2 := Complex.conj_ofNat 2
    simp [electronDen, QED.TotalProof.Lbl.sqE, h2]
  rw [restSize, restSize, e, RCLike.norm_conj]

theorem restSize_le {k : Fin 4 → ℝ} (hk : 1 ≤ ‖k‖) : restSize k ≤ 2 := by
  have h : 1 ≤ ‖electronDen 1 k‖ := (one_le_pow₀ hk).trans (sq_le_electronDen 1 k)
  have := inv_le_one_of_one_le₀ h
  unfold restSize
  linarith

theorem integrableOn_restSize :
    IntegrableOn (fun k => restSize k ^ (9 / 4 : ℝ)) (ball 0 1) := by
  have h := integrableOn_den (y := 1) (a := 15 / 16) (b := 21 / 16) one_pos (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h1 : IntegrableOn (fun _ : Fin 4 → ℝ => (1 : ℝ)) (ball 0 1) :=
    integrableOn_const measure_ball_lt_top.ne
  refine ((h1.add h).const_mul (2 ^ (9 / 4 : ℝ))).mono'
    (measurable_restSize.pow_const _).aestronglyMeasurable (.of_forall fun k => ?_)
  have h0 := restSize_pos k
  rw [Real.norm_of_nonneg (by positivity)]
  set x := ‖electronDen 1 k‖⁻¹ with hx
  have hx0 : 0 ≤ x := inv_nonneg.2 (norm_nonneg _)
  have e : ‖electronDen 1 k‖ ^ (-(15 / 16 + 21 / 16 : ℝ)) = x ^ (9 / 4 : ℝ) := by
    rw [hx, Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
    norm_num
  change (1 + x) ^ (9 / 4 : ℝ) ≤
    2 ^ (9 / 4 : ℝ) * (1 + ‖electronDen 1 k‖ ^ (-(15 / 16 + 21 / 16 : ℝ)))
  rw [e]
  have h2 : (1 + x) ^ (9 / 4 : ℝ) ≤ (2 * max 1 x) ^ (9 / 4 : ℝ) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    linarith [le_max_left 1 x, le_max_right 1 x]
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h3 : 0 ≤ x ^ (9 / 4 : ℝ) := by positivity
  rcases max_cases 1 x with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · rw [Real.one_rpow]
    linarith
  · linarith

/-- One line at rest next to a slowly varying function. The momentum `s` occurs in the line with the
coefficient `1` or `-1`. -/
theorem integrable_row {n : ℕ} {G : (Fin (n + 1) → Fin 4 → ℝ) → ℝ} (hG : Measurable G)
    (h0 : ∀ ℓ, 0 ≤ G ℓ) (hI : Integrable G) (r : Fin (n + 1) → ℤ) (s : Fin (n + 1))
    (hr : r s = 1 ∨ r s = -1) {C : ℝ}
    (hC : ∀ ℓ h, ‖h‖ ≤ 1 → G (Function.update ℓ s (ℓ s + h)) ≤ C * G ℓ) :
    Integrable fun ℓ => G ℓ * restSize (rowv r ℓ) ^ (9 / 4 : ℝ) := by
  have hm : Measurable fun ℓ : Fin (n + 1) → Fin 4 → ℝ => (r s : ℝ) • rowv r ℓ - ℓ s :=
    Continuous.measurable (((continuous_rowv r).const_smul (r s : ℝ)).sub (continuous_apply s))
  have hs : ((r s : ℝ)) * (r s : ℝ) = 1 := by rcases hr with h | h <;> simp [h]
  have h := integrable_mul_soft s hG h0 hC hI (u := fun k => restSize k ^ (9 / 4 : ℝ))
    (measurable_restSize.pow_const _) (fun k => (Real.rpow_pos_of_pos (restSize_pos k) _).le)
    integrableOn_restSize (D := 2 ^ (9 / 4 : ℝ))
    (fun k hk => Real.rpow_le_rpow (restSize_pos k).le (restSize_le hk) (by norm_num)) hm
    fun ℓ k => by
      have e : rowv r (Function.update ℓ s k) = rowv r ℓ + (r s : ℝ) • (k - ℓ s) := by
        unfold rowv
        have e1 (ℓ : Fin (n + 1) → Fin 4 → ℝ) := Finset.sum_erase_add Finset.univ
          (fun s => (r s : ℝ) • ℓ s) (Finset.mem_univ s)
        rw [← e1, ← e1 ℓ, Function.update_self, Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)], smul_sub]
        abel
      rw [e, smul_add, smul_smul, hs, one_smul, Function.update_self]
      abel
  refine h.congr (.of_forall fun ℓ => ?_)
  simp only [add_sub_cancel]
  rcases hr with h | h
  · simp [h]
  · simp [h, restSize_neg]

/-- **Three independent lines at rest** next to a slowly varying function: the momentum `s j` occurs
in the line `j` and not in the lines before. -/
theorem integrable_rows {n : ℕ} {G : (Fin (n + 1) → Fin 4 → ℝ) → ℝ} (hG : Measurable G)
    (h0 : ∀ ℓ, 0 ≤ G ℓ) (hI : Integrable G)
    (hC : ∀ s, ∃ C, ∀ ℓ h, ‖h‖ ≤ 1 → G (Function.update ℓ s (ℓ s + h)) ≤ C * G ℓ)
    (r : Fin 3 → Fin (n + 1) → ℤ) (s : Fin 3 → Fin (n + 1))
    (hr : ∀ j, r j (s j) = 1 ∨ r j (s j) = -1)
    (h01 : r 0 (s 1) = 0) (h02 : r 0 (s 2) = 0) (h12 : r 1 (s 2) = 0) :
    Integrable fun ℓ => G ℓ * ∏ j, restSize (rowv (r j) ℓ) ^ (9 / 4 : ℝ) := by
  have hm (j) : Measurable fun ℓ : Fin (n + 1) → Fin 4 → ℝ =>
      restSize (rowv (r j) ℓ) ^ (9 / 4 : ℝ) :=
    (measurable_restSize.comp (continuous_rowv (r j)).measurable).pow_const _
  have hp (k : Fin 4 → ℝ) : 0 ≤ restSize k ^ (9 / 4 : ℝ) :=
    (Real.rpow_pos_of_pos (restSize_pos k) _).le
  have hu {r : Fin (n + 1) → ℤ} {s : Fin (n + 1)} (h : r s = 0) (ℓ : Fin (n + 1) → Fin 4 → ℝ) (k) :
      rowv r (Function.update ℓ s k) = rowv r ℓ := by
    unfold rowv
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = s
    · subst hj; simp [h]
    · rw [Function.update_of_ne hj]
  obtain ⟨C₀, hC₀⟩ := hC (s 0)
  obtain ⟨C₁, hC₁⟩ := hC (s 1)
  obtain ⟨C₂, hC₂⟩ := hC (s 2)
  have i0 := integrable_row hG h0 hI (r 0) (s 0) (hr 0) hC₀
  have i1 := integrable_row (hG.mul (hm 0)) (fun ℓ => mul_nonneg (h0 ℓ) (hp _)) i0 (r 1) (s 1)
    (hr 1) (C := C₁) fun ℓ h hh => by
      simp only [Pi.mul_apply, hu h01]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hC₁ ℓ h hh) (hp _)
  have i2 := integrable_row ((hG.mul (hm 0)).mul (hm 1))
    (fun ℓ => mul_nonneg (mul_nonneg (h0 ℓ) (hp _)) (hp _)) i1 (r 2) (s 2) (hr 2) (C := C₂)
    fun ℓ h hh => by
      simp only [Pi.mul_apply, hu h02, hu h12]
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC₂ ℓ h hh) (hp _)) (hp _)
  refine i2.congr (.of_forall fun ℓ => ?_)
  simp only [Pi.mul_apply, Fin.prod_univ_three]
  ring

end QED.FourLoop.OpenPhoton

end
