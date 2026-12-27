/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenPhoton
public import QED.TotalProof.LblEuclidSoft
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Group IV(c): Gaussian integrals of the singular powers of an electron denominator

`lineRoot k = |D(k)|^(-1/2)` for the electron denominator `D(k) = k² + 2 i k₀`. Its powers up to
the fourth are integrable at `k = 0`, because `|D|` is at least `|k|²` and at least `2 |k₀|`.
The integral of `exp(-s l²) lineRoot (k + l)^q` is bounded by a power of `s`, uniformly in `k`:

* `gauss_lineRoot`: at most `C s^(q/2 - 2)` for `q = 0, 1, 2, 3`;
* `gauss_lineRoot_four`: at most `C s^(-3/8)` for `q = 4`;
* `gauss_root`: the same as the first for the powers of `1/|l|`.

The proof bounds each power by a product of powers of the four coordinates.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set
open QED.TotalProof.Lbl (sqE electronDen sqE_nonneg continuous_sqE norm_sq_le_sqE)

namespace QED.FourLoop.OpenPhoton

/-! ### The denominator -/

/-- The inverse square root of the size of the electron denominator. -/
noncomputable def lineRoot (k : E4) : ℝ := (√‖electronDen 1 k‖)⁻¹

theorem lineRoot_nonneg (k : E4) : 0 ≤ lineRoot k := inv_nonneg.2 (Real.sqrt_nonneg _)

theorem electronDen_re (k : E4) : (electronDen 1 k).re = sqE k := by
  simp [electronDen]

theorem electronDen_im (k : E4) : (electronDen 1 k).im = 2 * k 0 := by
  simp [electronDen]

theorem sqE_le_den (k : E4) : sqE k ≤ ‖electronDen 1 k‖ := by
  have h := (le_abs_self _).trans (Complex.abs_re_le_norm (electronDen 1 k))
  rwa [electronDen_re] at h

theorem energy_le_den (k : E4) : 2 * |k 0| ≤ ‖electronDen 1 k‖ := by
  have h := Complex.abs_im_le_norm (electronDen 1 k)
  rwa [electronDen_im, abs_mul, abs_two] at h

theorem den_le (k : E4) : ‖electronDen 1 k‖ ≤ sqE k + 2 * |k 0| := by
  have h := Complex.norm_le_abs_re_add_abs_im (electronDen 1 k)
  rwa [electronDen_re, electronDen_im, abs_mul, abs_two, abs_of_nonneg (sqE_nonneg k)] at h

theorem sq_le_sqE (k : E4) (i : Fin 4) : k i ^ 2 ≤ sqE k :=
  Finset.single_le_sum (f := fun i => k i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem sqE_pos {k : E4} (hk : k ≠ 0) : 0 < sqE k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  exact (by have : k i ≠ 0 := hi
            positivity : 0 < k i ^ 2).trans_le (sq_le_sqE k i)

theorem den_pos {k : E4} (hk : k ≠ 0) : 0 < ‖electronDen 1 k‖ :=
  (sqE_pos hk).trans_le (sqE_le_den k)

theorem electronDen_ne {k : E4} (hk : k ≠ 0) : electronDen 1 k ≠ 0 := norm_pos_iff.1 (den_pos hk)

theorem continuous_electronDen : Continuous (electronDen 1) := by
  unfold electronDen
  have := continuous_sqE
  fun_prop

theorem measurable_lineRoot : Measurable lineRoot :=
  (Real.continuous_sqrt.comp continuous_electronDen.norm).measurable.inv

theorem lineRoot_sq (k : E4) : lineRoot k ^ 2 = ‖electronDen 1 k‖⁻¹ := by
  rw [lineRoot, inv_pow, Real.sq_sqrt (norm_nonneg _)]

theorem lineRoot_pos {k : E4} (hk : k ≠ 0) : 0 < lineRoot k :=
  inv_pos.2 (Real.sqrt_pos.2 (den_pos hk))

/-- The inverse of the length. -/
noncomputable def root (k : E4) : ℝ := (√(sqE k))⁻¹

theorem root_nonneg (k : E4) : 0 ≤ root k := inv_nonneg.2 (Real.sqrt_nonneg _)

theorem measurable_root : Measurable root :=
  (Real.continuous_sqrt.comp continuous_sqE).measurable.inv

theorem root_sq (k : E4) : root k ^ 2 = (sqE k)⁻¹ := by
  rw [root, inv_pow, Real.sq_sqrt (sqE_nonneg _)]

theorem lineRoot_le_root {k : E4} (hk : k ≠ 0) : lineRoot k ≤ root k :=
  inv_anti₀ (Real.sqrt_pos.2 (sqE_pos hk)) (Real.sqrt_le_sqrt (sqE_le_den k))

/-! ### One coordinate -/

private theorem box_integral {a R : ℝ} (ha : a < 1) (hR : 0 < R) :
    Integrable (fun y : ℝ => if |y| ≤ R then |y| ^ (-a) else 0) ∧
      ∫ y : ℝ, (if |y| ≤ R then |y| ^ (-a) else 0) = 2 * (R ^ (1 - a) / (1 - a)) := by
  have h1 : IntegrableOn (fun y : ℝ => y ^ (-a)) (Ioc 0 R) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hi : (fun y : ℝ => if y ≤ R then y ^ (-a) else 0) =
      (Iic R).indicator fun y => y ^ (-a) := by
    funext y; simp [indicator_apply]
  have h2 : IntegrableOn (fun y : ℝ => if y ≤ R then y ^ (-a) else 0) (Ioi 0) := by
    rw [hi, integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet, inter_comm,
      Ioi_inter_Iic]
    exact h1
  refine ⟨?_, ?_⟩
  · have h3 : IntegrableOn (fun y : ℝ => if |y| ≤ R then |y| ^ (-a) else 0) (Ioi 0) :=
      h2.congr_fun (fun y hy => by simp only [abs_of_pos (mem_Ioi.1 hy)]) measurableSet_Ioi
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    refine ⟨?_, h3⟩
    rw [← integrableOn_Ici_iff_integrableOn_Ioi] at h3
    have := h3.comp_neg
    simpa using this
  · rw [integral_comp_abs (f := fun y : ℝ => if y ≤ R then y ^ (-a) else 0), hi,
      setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le hR.le, integral_rpow (Or.inl (by linarith))]
    rw [Real.zero_rpow (by linarith), show -a + 1 = 1 - a by ring, sub_zero]

/-- A shifted power under a Gaussian, on the line. -/
theorem gauss_line {a s : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) (hs : 0 < s) (k : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-(s * x ^ 2)) * |k + x| ^ (-a)) ∧
      ∫ x : ℝ, Real.exp (-(s * x ^ 2)) * |k + x| ^ (-a) ≤
        (2 / (1 - a) + 2) * s ^ ((a - 1) / 2) := by
  set R : ℝ := s ^ (-(1 / 2) : ℝ) with hR'
  have hR : 0 < R := Real.rpow_pos_of_pos hs _
  obtain ⟨b1, b2⟩ := box_integral ha hR
  have g1 : Integrable fun x : ℝ => Real.exp (-(s * x ^ 2)) := by
    simpa only [neg_mul] using integrable_exp_neg_mul_sq hs
  have g2 : ∫ x : ℝ, Real.exp (-(s * x ^ 2)) = √(Real.pi / s) := by
    simpa only [neg_mul] using integral_gaussian s
  have hM := (b1.comp_add_left k).add (g1.const_mul (R ^ (-a)))
  have hle : ∀ x : ℝ, Real.exp (-(s * x ^ 2)) * |k + x| ^ (-a) ≤
      (if |k + x| ≤ R then |k + x| ^ (-a) else 0) + R ^ (-a) * Real.exp (-(s * x ^ 2)) := by
    intro x
    have e1 : Real.exp (-(s * x ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_nonneg hs.le (sq_nonneg x); linarith)
    have e0 := Real.exp_pos (-(s * x ^ 2))
    have p0 : 0 ≤ |k + x| ^ (-a) := Real.rpow_nonneg (abs_nonneg _) _
    have q0 : 0 ≤ R ^ (-a) := Real.rpow_nonneg hR.le _
    split_ifs with h
    · nlinarith [mul_nonneg q0 e0.le]
    · have : |k + x| ^ (-a) ≤ R ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos hR (not_le.1 h).le (by linarith)
      nlinarith
  have hI : Integrable (fun x : ℝ => Real.exp (-(s * x ^ 2)) * |k + x| ^ (-a)) := by
    refine hM.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _))]
    exact hle x
  refine ⟨hI, (integral_mono hI hM hle).trans ?_⟩
  have e := integral_add (b1.comp_add_left k) (g1.const_mul (R ^ (-a)))
  simp only [Pi.add_apply] at e ⊢
  rw [e, integral_add_left_eq_self (fun y : ℝ => if |y| ≤ R then |y| ^ (-a) else 0) k, b2,
    integral_const_mul, g2]
  have r1 : R ^ (1 - a) = s ^ ((a - 1) / 2) := by
    rw [hR', ← Real.rpow_mul hs.le]; congr 1; ring
  have r2 : R ^ (-a) * √(Real.pi / s) ≤ 2 * s ^ ((a - 1) / 2) := by
    have t : √(Real.pi / s) ≤ 2 * R := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, hR', ← Real.rpow_natCast (s ^ _),
        ← Real.rpow_mul hs.le]
      norm_num
      rw [Real.rpow_neg_one, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (inv_pos.2 hs).le
    calc R ^ (-a) * √(Real.pi / s) ≤ R ^ (-a) * (2 * R) :=
          mul_le_mul_of_nonneg_left t (Real.rpow_nonneg hR.le _)
      _ = 2 * R ^ (1 - a) := by
          rw [show 1 - a = -a + 1 by ring, Real.rpow_add_one hR.ne']; ring
      _ = _ := by rw [r1]
  rw [r1]
  calc _ ≤ 2 * (s ^ ((a - 1) / 2) / (1 - a)) + 2 * s ^ ((a - 1) / 2) := by linarith
    _ = _ := by ring

/-! ### Four coordinates -/

/-- The product of powers of the coordinates under a Gaussian. -/
theorem gauss_prod (a : Fin 4 → ℝ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ k : E4,
      Integrable (fun l : E4 => Real.exp (-(s * sqE l)) * ∏ i, |k i + l i| ^ (-a i)) ∧
        ∫ l : E4, Real.exp (-(s * sqE l)) * ∏ i, |k i + l i| ^ (-a i) ≤
          C * s ^ ((∑ i, a i) / 2 - 2) := by
  refine ⟨∏ i, (2 / (1 - a i) + 2), Finset.prod_nonneg fun i _ => ?_, fun s hs k => ?_⟩
  · have := sub_pos.2 (h1 i); positivity
  have e : (fun l : E4 => Real.exp (-(s * sqE l)) * ∏ i, |k i + l i| ^ (-a i)) =
      fun l => ∏ i, (Real.exp (-(s * l i ^ 2)) * |k i + l i| ^ (-a i)) := by
    funext l
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, sqE, Finset.mul_sum, Finset.sum_neg_distrib]
  have h := fun i => gauss_line (h0 i) (h1 i) hs (k i)
  rw [e]
  refine ⟨Integrable.fintype_prod (f := fun i x =>
    Real.exp (-(s * x ^ 2)) * |k i + x| ^ (-a i)) fun i => (h i).1, ?_⟩
  rw [integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (fun i (x : ℝ) =>
    Real.exp (-(s * x ^ 2)) * |k i + x| ^ (-a i))]
  refine (Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun x =>
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _)) fun i _ => (h i).2).trans
    (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hs]
  congr 2
  simp only [Fin.sum_univ_four]; ring

/-- Almost every shifted point has no zero coordinate. -/
theorem ae_coord_ne (k : E4) : ∀ᵐ l : E4, ∀ i, k i + l i ≠ 0 := by
  refine ae_all_iff.2 fun i => ?_
  have h : (volume : Measure ℝ) {x | k i + x = 0} = 0 := by
    have : {x : ℝ | k i + x = 0} = {-k i} := by ext x; simp [eq_neg_iff_add_eq_zero, add_comm]
    rw [this]; simp
  have := (Measure.quasiMeasurePreserving_eval (fun _ : Fin 4 => (volume : Measure ℝ)) i).ae
    (p := fun x => k i + x ≠ 0) (by rw [ae_iff]; simpa using h)
  exact this

theorem ae_add_ne (k : E4) : ∀ᵐ l : E4, k + l ≠ 0 :=
  (ae_coord_ne k).mono fun _ h e => h 0 (congrFun e 0)

/-- A bound under a Gaussian passes to a smaller function. -/
theorem gauss_mono {s B : ℝ} {F G : E4 → ℝ} (hF : Measurable F) (h0 : ∀ l, 0 ≤ F l)
    (hle : ∀ᵐ l, F l ≤ G l) (hG : Integrable (fun l : E4 => Real.exp (-(s * sqE l)) * G l) ∧
      ∫ l : E4, Real.exp (-(s * sqE l)) * G l ≤ B) :
    Integrable (fun l : E4 => Real.exp (-(s * sqE l)) * F l) ∧
      ∫ l : E4, Real.exp (-(s * sqE l)) * F l ≤ B := by
  have hm : Measurable fun l : E4 => Real.exp (-(s * sqE l)) * F l :=
    (Real.continuous_exp.comp (continuous_sqE.const_mul s).neg).measurable.mul hF
  have hle' : ∀ᵐ l, Real.exp (-(s * sqE l)) * F l ≤ Real.exp (-(s * sqE l)) * G l :=
    hle.mono fun l h => mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  have hI : Integrable (fun l : E4 => Real.exp (-(s * sqE l)) * F l) :=
    hG.1.mono' hm.aestronglyMeasurable (hle'.mono fun l h => by
      rwa [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (h0 l))])
  exact ⟨hI, (integral_mono_ae hI hG.1 hle').trans hG.2⟩

private theorem root_pow_le {q : ℕ} {k : E4} (h : ∀ i, k i ≠ 0) :
    root k ^ q ≤ ∏ i, |k i| ^ (-(q / 4 : ℝ)) := by
  have hk : k ≠ 0 := fun e => h 0 (congrFun e 0)
  have hS := sqE_pos hk
  have hr : 0 < root k := inv_pos.2 (Real.sqrt_pos.2 hS)
  have e : root k ^ q = ∏ _i : Fin 4, root k ^ (q / 4 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast (root k ^ _),
      ← Real.rpow_mul hr.le, ← Real.rpow_natCast]
    congr 1; push_cast; ring
  rw [e]
  refine Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hr.le _) fun i _ => ?_
  rw [Real.rpow_neg (abs_nonneg _), ← Real.inv_rpow (abs_nonneg _)]
  refine Real.rpow_le_rpow hr.le (inv_anti₀ (abs_pos.2 (h i)) ?_) (by positivity)
  exact Real.abs_le_sqrt (sq_le_sqE k i)

theorem gauss_root {q : ℕ} (hq : q < 4) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ k : E4,
    Integrable (fun l : E4 => Real.exp (-(s * sqE l)) * root (k + l) ^ q) ∧
      ∫ l : E4, Real.exp (-(s * sqE l)) * root (k + l) ^ q ≤ C * s ^ ((q : ℝ) / 2 - 2) := by
  obtain ⟨C, hC, h⟩ := gauss_prod (fun _ => (q : ℝ) / 4) (fun _ => by positivity)
    (fun _ => by rw [div_lt_one (by norm_num)]; exact_mod_cast hq)
  refine ⟨C, hC, fun s hs k => gauss_mono
    ((measurable_root.comp (measurable_const_add k)).pow_const q)
    (fun l => pow_nonneg (root_nonneg _) _) ((ae_coord_ne k).mono fun l hl => root_pow_le hl) ?_⟩
  have := h s hs k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rwa [show ((4 : ℕ) : ℝ) * ((q : ℝ) / 4) / 2 - 2 = (q : ℝ) / 2 - 2 by push_cast; ring] at this

theorem gauss_lineRoot {q : ℕ} (hq : q < 4) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ k : E4,
    Integrable (fun l : E4 => Real.exp (-(s * sqE l)) * lineRoot (k + l) ^ q) ∧
      ∫ l : E4, Real.exp (-(s * sqE l)) * lineRoot (k + l) ^ q ≤ C * s ^ ((q : ℝ) / 2 - 2) := by
  obtain ⟨C, hC, h⟩ := gauss_root hq
  exact ⟨C, hC, fun s hs k => gauss_mono
    ((measurable_lineRoot.comp (measurable_const_add k)).pow_const q)
    (fun l => pow_nonneg (lineRoot_nonneg _) _) ((ae_add_ne k).mono fun l hl =>
      pow_le_pow_left₀ (lineRoot_nonneg _) (lineRoot_le_root hl) q) (h s hs k)⟩

private theorem lineRoot_four_le {k : E4} (h : ∀ i, k i ≠ 0) :
    lineRoot k ^ 4 ≤ ∏ i, |k i| ^ (-(![3 / 4, 5 / 6, 5 / 6, 5 / 6] i : ℝ)) := by
  have hk : k ≠ 0 := fun e => h 0 (congrFun e 0)
  set D := ‖electronDen 1 k‖ with hD
  have hD0 : 0 < D := den_pos hk
  have a0 : ∀ i, 0 < |k i| := fun i => abs_pos.2 (h i)
  have e : lineRoot k ^ 4 = D ^ (-(3 / 4) : ℝ) * (D ^ (-(5 / 12) : ℝ) * D ^ (-(5 / 12) : ℝ) *
      D ^ (-(5 / 12) : ℝ)) := by
    rw [show lineRoot k ^ 4 = (lineRoot k ^ 2) ^ 2 by ring, lineRoot_sq, ← hD, ← Real.rpow_add hD0,
      ← Real.rpow_add hD0, ← Real.rpow_add hD0, inv_pow, ← Real.rpow_natCast D 2,
      ← Real.rpow_neg hD0.le]
    norm_num
  have t0 : D ^ (-(3 / 4) : ℝ) ≤ |k 0| ^ (-(3 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (a0 0)
      ((by linarith [abs_nonneg (k 0)] : |k 0| ≤ 2 * |k 0|).trans (energy_le_den k)) (by norm_num)
  have ti : ∀ i, D ^ (-(5 / 12) : ℝ) ≤ |k i| ^ (-(5 / 6) : ℝ) := fun i => by
    have : |k i| ^ (-(5 / 6) : ℝ) = (|k i| ^ 2) ^ (-(5 / 12) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
    rw [this]
    refine Real.rpow_le_rpow_of_nonpos (pow_pos (a0 i) 2) ?_ (by norm_num)
    rw [sq_abs]
    exact (sq_le_sqE k i).trans (sqE_le_den k)
  have p := fun r => Real.rpow_nonneg hD0.le r
  rw [e, Fin.prod_univ_four]
  simp only [Matrix.cons_val]
  calc _ ≤ |k 0| ^ (-(3 / 4) : ℝ) * (|k 1| ^ (-(5 / 6) : ℝ) * |k 2| ^ (-(5 / 6) : ℝ) *
        |k 3| ^ (-(5 / 6) : ℝ)) := by
        gcongr
        · exact ti 1
        · exact ti 2
        · exact ti 3
    _ = _ := by ring

theorem gauss_lineRoot_four : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ k : E4,
    Integrable (fun l : E4 => Real.exp (-(s * sqE l)) * lineRoot (k + l) ^ 4) ∧
      ∫ l : E4, Real.exp (-(s * sqE l)) * lineRoot (k + l) ^ 4 ≤ C * s ^ (-(3 / 8) : ℝ) := by
  obtain ⟨C, hC, h⟩ := gauss_prod ![3 / 4, 5 / 6, 5 / 6, 5 / 6]
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
  refine ⟨C, hC, fun s hs k => gauss_mono
    ((measurable_lineRoot.comp (measurable_const_add k)).pow_const 4)
    (fun l => pow_nonneg (lineRoot_nonneg _) _)
    ((ae_coord_ne k).mono fun l hl => lineRoot_four_le hl) ?_⟩
  have := h s hs k
  rw [Fin.sum_univ_four] at this
  norm_num at this ⊢
  exact this

end QED.FourLoop.OpenPhoton

end
