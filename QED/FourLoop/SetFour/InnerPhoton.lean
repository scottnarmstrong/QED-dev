/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerLineBound
public import QED.FourLoop.SetFour.InnerTame

/-!
# Group IV(d): the photon propagators

For tame momenta the square of a photon momentum has a real part of the size `‖k j‖²`. So the
regulated propagator is bounded by `C / ‖k j‖²`, uniformly in the photon mass and in the cutoff
(`photonReg_bound`). The change by the shift of the energies has a factor `‖δ‖ / ‖k j‖` more.

The last section compares the photon momenta on the shifted path with those at real momenta.
-/

@[expose] public section

open Complex
open QED.TotalProof.Lbl (castE)

namespace QED.FourLoop.InnerLight

/-! ### The square of a photon momentum -/

theorem sqC_re (v : Fin 4 → ℂ) (h : ∀ l : Fin 3, (v l.succ).im = 0) :
    (sqC v).re = (v 0).re ^ 2 - (v 0).im ^ 2 + ∑ l : Fin 3, (v l.succ).re ^ 2 := by
  rw [sqC, Fin.sum_univ_succ, add_re, re_sum]
  congr 1
  · simp [pow_two]
  · exact Finset.sum_congr rfl fun l _ => by simp [pow_two, h l]

/-- The bound of the energy of one tame photon. -/
theorem Tame.sq_im_le {k : Fin 4 → Fin 4 → ℂ} (h : Tame k) (j : Fin 4) :
    (k j 0).im ^ 2 ≤ 1 / 4 * ∑ l : Fin 3, (k j l.succ).re ^ 2 := by
  have h1 := h.2.2.1 j
  have h2 : 0 ≤ ∑ l : Fin 3, (k j l.succ).re ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 := Real.sq_sqrt h2
  rw [← sq_abs]
  nlinarith [abs_nonneg (k j 0).im, Real.sqrt_nonneg (∑ l : Fin 3, (k j l.succ).re ^ 2)]

theorem Tame.norm_sq_le {k : Fin 4 → Fin 4 → ℂ} (h : Tame k) (j : Fin 4) :
    ‖k j‖ ^ 2 ≤ (k j 0).re ^ 2 + ∑ l : Fin 3, (k j l.succ).re ^ 2 := by
  have hs : 0 ≤ ∑ l : Fin 3, (k j l.succ).re ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h0 := h.sq_im_le j
  suffices h1 : ‖k j‖ ≤ √((k j 0).re ^ 2 + ∑ l : Fin 3, (k j l.succ).re ^ 2) by
    calc _ ≤ √((k j 0).re ^ 2 + ∑ l : Fin 3, (k j l.succ).re ^ 2) ^ 2 := by gcongr
      _ = _ := Real.sq_sqrt (by positivity)
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun μ => Real.le_sqrt_of_sq_le ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  refine Fin.cases (by nlinarith) (fun l => ?_) μ
  rw [h.2.1 j l]
  have := Finset.single_le_sum (f := fun l : Fin 3 => (k j l.succ).re ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
  nlinarith [sq_nonneg (k j 0).re]

theorem Tame.le_re {k : Fin 4 → Fin 4 → ℂ} (h : Tame k) (j : Fin 4) :
    3 / 4 * ‖k j‖ ^ 2 ≤ (sqC (k j)).re := by
  rw [sqC_re _ (h.2.1 j)]
  nlinarith [h.sq_im_le j, h.norm_sq_le j, sq_nonneg (k j 0).re]

/-- Every propagator with a positive mass square. -/
theorem Tame.le_den {k : Fin 4 → Fin 4 → ℂ} (h : Tame k) (j : Fin 4) (x : ℝ) :
    3 / 4 * (‖k j‖ ^ 2 + x ^ 2) ≤ ‖sqC (k j) + (x : ℂ) ^ 2‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  have e : (sqC (k j) + (x : ℂ) ^ 2).re = (sqC (k j)).re + x ^ 2 := by
    rw [add_re, ← ofReal_pow, ofReal_re]
  rw [e]
  nlinarith [h.le_re j, sq_nonneg x]

theorem norm_photonReg_le {k : Fin 4 → Fin 4 → ℂ} (h : Tame k) {j : Fin 4} (hj : k j ≠ 0)
    {μ Λ : ℝ} (h0 : 0 ≤ μ) (hΛ : μ ≤ Λ) : ‖photonReg μ Λ (sqC (k j))‖ ≤ 2 / ‖k j‖ ^ 2 := by
  have hq : 0 < ‖k j‖ ^ 2 := by have := norm_pos_iff.2 hj; positivity
  have h1 := h.le_den j μ
  have h2 := h.le_den j Λ
  have p1 : 0 < ‖sqC (k j) + (μ : ℂ) ^ 2‖ := lt_of_lt_of_le (by positivity) h1
  have p2 : 0 < ‖sqC (k j) + (Λ : ℂ) ^ 2‖ := lt_of_lt_of_le (by positivity) h2
  have e : photonReg μ Λ (sqC (k j)) = ((Λ ^ 2 - μ ^ 2 : ℝ) : ℂ) /
      ((sqC (k j) + (μ : ℂ) ^ 2) * (sqC (k j) + (Λ : ℂ) ^ 2)) := by
    have n1 := norm_pos_iff.1 p1
    have n2 := norm_pos_iff.1 p2
    rw [photonReg]
    field_simp
    push_cast
    ring
  have hd : 0 ≤ Λ ^ 2 - μ ^ 2 := by nlinarith
  rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd,
    div_le_div_iff₀ (mul_pos p1 p2) hq]
  have h3 : 3 / 4 * ‖k j‖ ^ 2 * (3 / 4 * (‖k j‖ ^ 2 + Λ ^ 2)) ≤
      ‖sqC (k j) + (μ : ℂ) ^ 2‖ * ‖sqC (k j) + (Λ : ℂ) ^ 2‖ :=
    mul_le_mul (le_trans (by nlinarith [sq_nonneg μ]) h1) h2 (by positivity) p1.le
  nlinarith [mul_nonneg hq.le (sq_nonneg μ), mul_nonneg hq.le (sq_nonneg Λ), mul_pos hq hq]

theorem norm_realPart_le (k : Fin 4 → Fin 4 → ℂ) (j : Fin 4) : ‖realPart k j‖ ≤ ‖k j‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ => ?_
  rw [realPart, Complex.norm_real]
  exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm _ μ)

theorem norm_sqC_sub_le (v w : Fin 4 → ℂ) : ‖sqC v - sqC w‖ ≤ 4 * (‖v - w‖ * (‖v‖ + ‖w‖)) := by
  have e : sqC v - sqC w = ∑ μ, (v μ - w μ) * (v μ + w μ) := by
    rw [sqC, sqC, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  calc _ ≤ ∑ _μ : Fin 4, ‖v - w‖ * (‖v‖ + ‖w‖) := norm_sum_le_of_le _ fun μ _ => by
        rw [norm_mul]
        gcongr
        · exact norm_le_pi_norm (v - w) μ
        · exact (norm_add_le _ _).trans (add_le_add (norm_le_pi_norm _ μ) (norm_le_pi_norm _ μ))
    _ = _ := by simp

theorem Tame.le_den_real {k : Fin 4 → Fin 4 → ℂ} (h : Tame k) (j : Fin 4) (x : ℝ) :
    3 / 4 * ‖k j‖ ^ 2 ≤ ‖sqC (realPart k j) + (x : ℂ) ^ 2‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  have e : (sqC (realPart k j) + (x : ℂ) ^ 2).re =
      (k j 0).re ^ 2 + ∑ l : Fin 3, (k j l.succ).re ^ 2 + x ^ 2 := by
    rw [add_re, ← ofReal_pow, ofReal_re, sqC_re _ fun l => by simp [realPart]]
    simp [realPart]
  rw [e]
  nlinarith [h.norm_sq_le j, sq_nonneg x, sq_nonneg ‖k j‖]

/-- **The photons, uniformly in the regulators.** -/
theorem photonReg_bound : ∃ C : ℝ, ∀ k, Tame k → ∀ j, k j ≠ 0 → ∀ μ Λ : ℝ, 0 ≤ μ → μ ≤ Λ →
    ‖photonReg μ Λ (sqC (k j))‖ ≤ C / ‖k j‖ ^ 2 ∧
    ‖photonReg μ Λ (sqC (k j)) - photonReg μ Λ (sqC (realPart k j))‖ ≤
      C / ‖k j‖ ^ 2 * (‖k j - realPart k j‖ / ‖k j‖) := by
  refine ⟨32, fun k h j hj μ Λ h0 hΛ => ⟨(norm_photonReg_le h hj h0 hΛ).trans ?_, ?_⟩⟩
  · gcongr; norm_num
  have hq : 0 < ‖k j‖ := norm_pos_iff.2 hj
  have hd : ‖sqC (realPart k j) - sqC (k j)‖ ≤ 8 * (‖k j - realPart k j‖ * ‖k j‖) := by
    refine (norm_sqC_sub_le _ _).trans ?_
    rw [norm_sub_rev]
    nlinarith [norm_realPart_le k j, norm_nonneg (k j - realPart k j)]
  have key (x : ℝ) : ‖(sqC (k j) + (x : ℂ) ^ 2)⁻¹ - (sqC (realPart k j) + (x : ℂ) ^ 2)⁻¹‖ ≤
      16 / ‖k j‖ ^ 2 * (‖k j - realPart k j‖ / ‖k j‖) := by
    have h1 : 3 / 4 * ‖k j‖ ^ 2 ≤ ‖sqC (k j) + (x : ℂ) ^ 2‖ :=
      le_trans (by nlinarith [sq_nonneg x]) (h.le_den j x)
    have h2 := h.le_den_real j x
    have p1 : 0 < ‖sqC (k j) + (x : ℂ) ^ 2‖ := lt_of_lt_of_le (by positivity) h1
    have p2 : 0 < ‖sqC (realPart k j) + (x : ℂ) ^ 2‖ := lt_of_lt_of_le (by positivity) h2
    rw [inv_sub_inv (norm_pos_iff.1 p1) (norm_pos_iff.1 p2), norm_div, norm_mul,
      add_sub_add_right_eq_sub]
    calc _ ≤ 8 * (‖k j - realPart k j‖ * ‖k j‖) / (3 / 4 * ‖k j‖ ^ 2 * (3 / 4 * ‖k j‖ ^ 2)) := by
          gcongr
      _ = 128 / 9 / ‖k j‖ ^ 2 * (‖k j - realPart k j‖ / ‖k j‖) := by field_simp; ring
      _ ≤ _ := by gcongr; norm_num
  have e : photonReg μ Λ (sqC (k j)) - photonReg μ Λ (sqC (realPart k j)) =
      ((sqC (k j) + (μ : ℂ) ^ 2)⁻¹ - (sqC (realPart k j) + (μ : ℂ) ^ 2)⁻¹) -
        ((sqC (k j) + (Λ : ℂ) ^ 2)⁻¹ - (sqC (realPart k j) + (Λ : ℂ) ^ 2)⁻¹) := by
    simp only [photonReg]; ring
  rw [e]
  refine (norm_sub_le_of_le (key μ) (key Λ)).trans_eq ?_
  ring

/-! ### The photons on the shifted path -/

/-- The length of the photon `j` at real momenta. -/
noncomputable def photonSize (a : Fin 3 → Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![‖a 0‖, ‖a 1 - a 0‖, ‖a 2 - a 1‖, ‖a 2‖]

theorem realPart_photon (a : Fin 3 → Fin 4 → ℝ) :
    realPart (photon fun j => path (a j)) = photon fun j => castE (a j) := by
  have h (j : Fin 3) (μ : Fin 4) : (path (a j) μ).re = a j μ := by
    refine Fin.cases ?_ (fun l => ?_) μ
    · simp [path_zero]
    · simp [path_succ]
  funext j μ
  fin_cases j <;> simp [realPart, photon, castE, h]

theorem norm_photon_castE (a : Fin 3 → Fin 4 → ℝ) (j : Fin 4) :
    ‖photon (fun j => castE (a j)) j‖ = photonSize a j := by
  have h (v w : Fin 4 → ℝ) : castE v - castE w = castE (v - w) := by
    funext μ; simp [castE]
  fin_cases j
  · exact norm_castE _
  · exact (congrArg _ (h _ _)).trans (norm_castE _)
  · exact (congrArg _ (h _ _)).trans (norm_castE _)
  · exact (norm_neg _).trans (norm_castE _)

theorem Tame.norm_sub_real_le {k : Fin 4 → Fin 4 → ℂ} (h : Tame k) (j : Fin 4) :
    ‖k j - realPart k j‖ = |(k j 0).im| := by
  have e (μ : Fin 4) : k j μ - realPart k j μ = ((k j μ).im : ℂ) * I := by
    apply Complex.ext <;> simp [realPart]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun μ => ?_) ?_
  · rw [Pi.sub_apply, e, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    refine Fin.cases le_rfl (fun l => ?_) μ
    rw [h.2.1 j l, abs_zero]
    exact abs_nonneg _
  · have := norm_le_pi_norm (k j - realPart k j) 0
    rwa [Pi.sub_apply, e, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at this

/-- The shift of a photon energy is bounded. -/
theorem Tame.norm_sub_real_le_two {k : Fin 4 → Fin 4 → ℂ} (h : Tame k) (j : Fin 4) :
    ‖k j - realPart k j‖ ≤ 2 := by
  rw [h.norm_sub_real_le]
  exact (h.wide.2.2.1 j).trans (by norm_num)

theorem Tame.norm_le_real {k : Fin 4 → Fin 4 → ℂ} (h : Tame k) (j : Fin 4) :
    ‖k j‖ ≤ 2 * ‖realPart k j‖ := by
  have h1 := h.sq_im_le j
  have h2 : ∑ l : Fin 3, (k j l.succ).re ^ 2 ≤ 3 * ‖realPart k j‖ ^ 2 := by
    calc _ ≤ ∑ _l : Fin 3, ‖realPart k j‖ ^ 2 := Finset.sum_le_sum fun l _ => by
          have := norm_le_pi_norm (realPart k j) l.succ
          rw [realPart, Complex.norm_real, Real.norm_eq_abs] at this
          rw [← sq_abs]
          gcongr
      _ = _ := by simp
  have h3 : ‖k j - realPart k j‖ ≤ ‖realPart k j‖ := by
    rw [h.norm_sub_real_le]
    refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith [sq_nonneg ‖realPart k j‖]
  have := norm_add_le (k j - realPart k j) (realPart k j)
  rw [sub_add_cancel] at this
  linarith

/-- The momenta of the lines are sums of photon momenta. -/
theorem norm_le_photon (a : Fin 3 → Fin 4 → ℝ) :
    ‖a‖ ≤ 2 * ‖photon fun j => castE (a j)‖ := by
  set k := photon fun j => castE (a j)
  have h (j : Fin 4) : photonSize a j ≤ ‖k‖ := by
    rw [← norm_photon_castE]; exact norm_le_pi_norm k j
  have h0 : ‖a 0‖ ≤ ‖k‖ := h 0
  have h1 : ‖a 1 - a 0‖ ≤ ‖k‖ := h 1
  have h2 : ‖a 2‖ ≤ ‖k‖ := h 3
  have h3 := norm_add_le (a 1 - a 0) (a 0)
  rw [sub_add_cancel] at h3
  have hk := norm_nonneg k
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj' with rfl | rfl | rfl <;> linarith

theorem norm_realPart_le_norm (k : Fin 4 → Fin 4 → ℂ) : ‖realPart k‖ ≤ ‖k‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
    (norm_realPart_le k j).trans (norm_le_pi_norm k j)

/-- A smaller scale keeps the momenta tame. -/
theorem Tame.smul {k : Fin 4 → Fin 4 → ℂ} (h : Tame k) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Tame ((t : ℂ) • k) := by
  refine ⟨by simp only [Pi.smul_apply, ← Finset.smul_sum, h.1, smul_zero],
    fun j l => ?_, fun j => ?_, fun i j hij => ?_⟩
  · simp [h.2.1 j l]
  · have e : ∑ l : Fin 3, (((t : ℂ) • k) j l.succ).re ^ 2 =
        t ^ 2 * ∑ l : Fin 3, (k j l.succ).re ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by simp [mul_pow]
    rw [e, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq h0]
    have := h.2.2.1 j
    simp only [Pi.smul_apply, smul_eq_mul, im_ofReal_mul, abs_mul, abs_of_nonneg h0]
    nlinarith
  · have := h.2.2.2 i j hij
    have e : (((t : ℂ) • k) i 0 + ((t : ℂ) • k) j 0).im = t * (k i 0 + k j 0).im := by
      simp [mul_add]
    rw [e, abs_mul, abs_of_nonneg h0]
    nlinarith [abs_nonneg (k i 0 + k j 0).im]

theorem realPart_smul (t : ℝ) (k : Fin 4 → Fin 4 → ℂ) :
    realPart ((t : ℂ) • k) = (t : ℂ) • realPart k := by
  funext j μ; simp [realPart]

end QED.FourLoop.InnerLight

end
