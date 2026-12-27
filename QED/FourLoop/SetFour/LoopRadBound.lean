/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopRadB
public import QED.FourLoop.SetFour.LoopWords
public import Mathlib.Analysis.Matrix.Normed

/-!
# Group IV(b): the inner photon at a fixed parameter, differences

The bounds of the inner photon around no, one or two sites. They are uniform in the momenta, and
their weight `radWeight s` is integrable in the parameter `s` of the inner photon.

* `propE_le`, `propE_sub_le`, `propE_sub_half`: the propagator and its differences;
* `innerMean_le`, `innerMean_sub`: the integral over the momentum of the inner photon;
* `vertRen_sub`: the difference of two vertex corrections;
* `selfRen_sub_eq`: the difference of two self-energies as a vertex correction;
* `pairE_le`, `pairE_sub`: the inner photon around two sites.
-/

public section

open MeasureTheory Matrix
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-! ### Continuity -/

theorem continuous_vertE (N : Mat) : Continuous fun x : (E4 × E4) × E4 =>
    vertE N x.1.1 x.1.2 x.2 := by
  unfold vertE
  refine continuous_finsetSum _ fun ν _ => ?_
  have h1 := continuous_propE.comp (f := fun x : (E4 × E4) × E4 => x.1.1 + x.2) (by fun_prop)
  have h2 := continuous_propE.comp (f := fun x : (E4 × E4) × E4 => x.1.2 + x.2) (by fun_prop)
  exact (((continuous_const.matrix_mul h1).matrix_mul continuous_const).matrix_mul
    h2).matrix_mul continuous_const

theorem continuous_selfE : Continuous fun x : E4 × E4 => selfE x.1 x.2 := by
  unfold selfE
  refine continuous_finsetSum _ fun ν _ => ?_
  have h1 := continuous_propE.comp (f := fun x : E4 × E4 => x.1 + x.2) (by fun_prop)
  exact (continuous_const.matrix_mul h1).matrix_mul continuous_const

/-- The integrand of `pairE`. -/
@[expose] noncomputable def pairInt (μ σ : Fin 4) (p q r l : E4) : Mat := ∑ ν,
  gammaE ν * propE (p + l) * gammaE μ * propE (q + l) * gammaE σ * propE (r + l) * gammaE ν

theorem continuous_pairInt (μ σ : Fin 4) : Continuous fun x : (E4 × E4 × E4) × E4 =>
    pairInt μ σ x.1.1 x.1.2.1 x.1.2.2 x.2 := by
  unfold pairInt
  refine continuous_finsetSum _ fun ν _ => ?_
  have h1 := continuous_propE.comp (f := fun x : (E4 × E4 × E4) × E4 => x.1.1 + x.2) (by fun_prop)
  have h2 := continuous_propE.comp (f := fun x : (E4 × E4 × E4) × E4 => x.1.2.1 + x.2)
    (by fun_prop)
  have h3 := continuous_propE.comp (f := fun x : (E4 × E4 × E4) × E4 => x.1.2.2 + x.2)
    (by fun_prop)
  exact (((((continuous_const.matrix_mul h1).matrix_mul continuous_const).matrix_mul
    h2).matrix_mul continuous_const).matrix_mul h3).matrix_mul continuous_const

/-- The integral over the inner momentum is measurable in the parameters. -/
theorem measurable_innerMean {T : Type*} [MeasurableSpace T] [TopologicalSpace T]
    [OpensMeasurableSpace (T × E4)] {F : T → E4 → Mat}
    (hF : Continuous fun x : T × E4 => F x.1 x.2)
    (i j : Fin 4) : Measurable fun x : ℝ × T => innerMean x.1 (F x.2) i j := by
  have hf : Measurable fun x : T × E4 => F x.1 x.2 i j :=
    (hF.matrix_elem i j).measurable
  have hg : Measurable fun x : (ℝ × T) × E4 => (gaussE x.1.1 x.2 : ℂ) * F x.1.2 x.2 i j := by
    refine Measurable.mul ?_ (hf.comp (f := fun x : (ℝ × T) × E4 => (x.1.2, x.2)) (by fun_prop))
    exact Complex.measurable_ofReal.comp
      (measurable_gaussE.comp (f := fun x : (ℝ × T) × E4 => (x.1.1, x.2)) (by fun_prop))
  exact (hg.stronglyMeasurable.integral_prod_right (ν := volume)).measurable.const_mul _

/-! ### Sizes -/

open scoped Matrix.Norms.Operator

theorem mat_norm_le {A : Mat} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ∑ j, ‖A i j‖ ≤ c) : ‖A‖ ≤ c := by
  lift c to NNReal using hc
  rw [Matrix.linfty_opNorm_def]
  refine NNReal.coe_le_coe.2 (Finset.sup_le fun i _ => ?_)
  have := h i
  rw [← NNReal.coe_le_coe]
  simpa using this

theorem mat_entry_le (A : Mat) (i j : Fin 4) : ‖A i j‖ ≤ ‖A‖ := by
  have h : ∑ j, ‖A i j‖₊ ≤ ‖A‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i)
  have h1 := (Finset.single_le_sum (f := fun j => ‖A i j‖₊) (fun _ _ => zero_le)
    (Finset.mem_univ j)).trans h
  exact_mod_cast h1

theorem gammaE_norm_le (μ : Fin 4) : ‖gammaE μ‖ ≤ 1 := by
  refine mat_norm_le zero_le_one fun i => ?_
  fin_cases μ <;> fin_cases i <;> simp [gammaE, QED.Dirac.gamma, Fin.sum_univ_four]

theorem slashE_norm_le (v : E4) : ‖slashE (castE v)‖ ≤ 4 * ‖v‖ := by
  rw [slashE]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖v‖) fun μ _ => ?_).trans ?_)
  · rw [norm_smul, castE, Complex.norm_real]
    exact (mul_le_of_le_one_right (norm_nonneg _) (gammaE_norm_le μ)).trans (norm_le_pi_norm v μ)
  · simp

/-- The decay of a line. -/
@[expose] noncomputable def decay (p : E4) : ℝ := (1 + ‖p‖)⁻¹

theorem decay_pos (p : E4) : 0 < decay p := by unfold decay; positivity

theorem decay_le_one (p : E4) : decay p ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [norm_nonneg p])

theorem decay_rpow (p : E4) (e : ℝ) : decay p ^ e = (1 + ‖p‖) ^ (-e) := by
  rw [decay, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]

theorem propE_le (p : E4) : ‖propE p‖ ≤ 7 * decay p := by
  have hx := norm_nonneg p
  have hs := norm_sq_le_sqE p
  have h0 : 0 < sqE p + 1 := by nlinarith [sq_nonneg ‖p‖]
  have hn : ‖numE 1 (castE p)‖ ≤ 1 + 4 * ‖p‖ := by
    rw [numE]
    exact (norm_sub_le _ _).trans (add_le_add (by simp) (slashE_norm_le p))
  rw [propE, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h0.le, decay,
    ← div_eq_inv_mul, ← div_eq_mul_inv, div_le_div_iff₀ h0 (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 1 + ‖p‖), sq_nonneg (‖p‖ - 1)]

theorem propE_sub (p q : E4) :
    propE p - propE q = propE p * slashE (castE (q - p)) * propE q := by
  have h := prop_ward p (q - p)
  rw [add_sub_cancel] at h
  exact h.symm

theorem propE_sub_le (p q : E4) : ‖propE p - propE q‖ ≤ 196 * ‖p - q‖ * (decay p * decay q) := by
  rw [propE_sub]
  have h1 := decay_pos p
  have h2 := decay_pos q
  refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul (propE_le p)
    (slashE_norm_le _) (norm_nonneg _) (by positivity))) (propE_le q) (norm_nonneg _)
    (by positivity)).trans_eq ?_)
  rw [norm_sub_rev q p]
  ring

/-- The difference of two propagators with half a power of the difference of the momenta. -/
theorem propE_sub_half (p q : E4) : ‖propE p - propE q‖ ≤
    53 * ‖p - q‖ ^ (1 / 2 : ℝ) * (decay p ^ (3 / 2 : ℝ) + decay q ^ (3 / 2 : ℝ)) := by
  have key {a b d D : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) (hd : 0 ≤ d) (hD : 0 ≤ D)
      (h1 : D ≤ 7 * a + 7 * b) (h2 : D ≤ 196 * d * (a * b)) :
      D ≤ 53 * d ^ (1 / 2 : ℝ) * b ^ (3 / 2 : ℝ) := by
    have e1 : (d ^ (1 / 2 : ℝ)) ^ 2 = d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd]; norm_num
    have e2 : (b ^ (3 / 2 : ℝ)) ^ 2 = b ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, ← Real.rpow_natCast]; norm_num
    refine le_of_sq_le_sq (a := D) (b := 53 * d ^ (1 / 2 : ℝ) * b ^ (3 / 2 : ℝ)) ?_ (by positivity)
    rw [mul_pow, mul_pow, e1, e2]
    have h3 : D ≤ 14 * b := by linarith
    have h4 : D ≤ 196 * d * (b * b) :=
      h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hab hb.le) (by positivity))
    calc D ^ 2 = D * D := sq D
      _ ≤ 14 * b * (196 * d * (b * b)) := mul_le_mul h3 h4 hD (by positivity)
      _ ≤ 53 ^ 2 * d * b ^ 3 := by
        have : 0 ≤ d * b ^ 3 := by positivity
        nlinarith
  have h1 : ‖propE p - propE q‖ ≤ 7 * decay p + 7 * decay q :=
    (norm_sub_le _ _).trans (add_le_add (propE_le p) (propE_le q))
  have h2 := propE_sub_le p q
  have hp := decay_pos p
  have hq := decay_pos q
  rw [mul_add]
  rcases le_total (decay p) (decay q) with h | h
  · refine (key hp hq h (norm_nonneg _) (norm_nonneg _) h1 h2).trans ?_
    exact le_add_of_nonneg_left (by positivity)
  · refine (key hq hp h (norm_nonneg _) (norm_nonneg _) (by linarith)
      (by rwa [mul_comm (decay q)])).trans ?_
    exact le_add_of_nonneg_right (by positivity)

/-! ### The integral over the inner momentum -/

/-- The integrand is continuous and bounded. -/
structure Tame (F : E4 → Mat) : Prop where
  cont : ∀ i j, Continuous fun l => F l i j
  bound : ∃ C : ℝ, ∀ l, ‖F l‖ ≤ C

theorem Tame.integrable {F : E4 → Mat} (hF : Tame F) {s : ℝ} (hs : 0 < s) (i j : Fin 4) :
    Integrable fun l => (gaussE s l : ℂ) * F l i j := by
  obtain ⟨C, hC⟩ := hF.bound
  refine (integrable_gaussE hs).ofReal.mul_bdd (c := C) (hF.cont i j).aestronglyMeasurable
    (.of_forall fun l => (mat_entry_le _ i j).trans (hC l))

theorem innerMean_sub {F G : E4 → Mat} (hF : Tame F) (hG : Tame G) {s : ℝ} (hs : 0 < s) :
    innerMean s F - innerMean s G = innerMean s fun l => F l - G l := by
  ext i j
  simp only [innerMean, Matrix.sub_apply, Matrix.of_apply, mul_sub]
  rw [integral_sub (hF.integrable hs i j) (hG.integrable hs i j), mul_sub]

/-- **The norm goes under the integral.** -/
theorem innerMean_le {F : E4 → Mat} {g : E4 → ℝ} {s : ℝ}
    (hg : Integrable fun l => gaussE s l * g l) (h : ∀ l, ‖F l‖ ≤ g l) :
    ‖innerMean s F‖ ≤ ∫ l, gaussE s l * g l := by
  have h0 : 0 ≤ ∫ l, gaussE s l * g l := integral_nonneg fun l =>
    mul_nonneg (gaussE_pos s l).le ((norm_nonneg _).trans (h l))
  refine mat_norm_le h0 fun i => ?_
  have e (j : Fin 4) : ‖innerMean s F i j‖ ≤ (4 * Real.pi ^ 2)⁻¹ * ∫ l, gaussE s l * g l := by
    rw [innerMean, Matrix.of_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hg (.of_forall fun l => ?_))
      (by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussE_pos s l).le]
    exact mul_le_mul_of_nonneg_left ((mat_entry_le _ i j).trans (h l)) (gaussE_pos s l).le
  refine (Finset.sum_le_sum fun j _ => e j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_of_le_one_left h0 ?_
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  push_cast
  nlinarith [Real.pi_gt_three]

private theorem sandwich_le (A : Mat) : ‖∑ ν, gammaE ν * A * gammaE ν‖ ≤ 4 * ‖A‖ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖A‖) fun ν _ => ?_).trans ?_)
  · refine (norm_mul_le _ _).trans ?_
    have h1 : ‖gammaE ν * A‖ ≤ ‖A‖ := (norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (gammaE_norm_le ν))
    exact (mul_le_of_le_one_right (norm_nonneg _) (gammaE_norm_le ν)).trans h1
  · simp

private theorem mul_gamma_le (A B : Mat) (μ : Fin 4) {a b : ℝ} (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) :
    ‖A * gammaE μ * B‖ ≤ a * b := by
  have ha := (norm_nonneg _).trans hA
  refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans ?_) hB (norm_nonneg _) ha)
  exact (mul_le_of_le_one_right (norm_nonneg _) (gammaE_norm_le μ)).trans hA

private theorem propE_le_seven (p : E4) : ‖propE p‖ ≤ 7 :=
  (propE_le p).trans (by linarith [decay_le_one p])

private theorem vertE_eq (N : Mat) (p q l : E4) :
    vertE N p q l = ∑ ν, gammaE ν * (propE (p + l) * N * propE (q + l)) * gammaE ν := by
  simp only [vertE, Matrix.mul_assoc]

theorem tame_vertE (μ : Fin 4) (p q : E4) : Tame (vertE (gammaE μ) p q) := by
  refine ⟨fun i j => ?_, 4 * (7 * 7), fun l => ?_⟩
  · exact ((continuous_vertE (gammaE μ)).comp (f := fun l : E4 => ((p, q), l))
      (by fun_prop)).matrix_elem i j
  · rw [vertE_eq]
    exact (sandwich_le _).trans (mul_le_mul_of_nonneg_left
      (mul_gamma_le _ _ μ (propE_le_seven _) (propE_le_seven _)) (by norm_num))

theorem tame_selfE (p : E4) : Tame (selfE p) := by
  refine ⟨fun i j => ?_, 4 * 7, fun l => ?_⟩
  · exact (continuous_selfE.comp (f := fun l : E4 => (p, l)) (by fun_prop)).matrix_elem i j
  · exact (sandwich_le _).trans (mul_le_mul_of_nonneg_left (propE_le_seven _) (by norm_num))

/-! ### One site -/

/-- The power of a line in the integrals of the differences. -/
private noncomputable def five₂ (p : E4) : ℝ := (1 + ‖p‖) ^ (-(5 / 2) : ℝ)

private theorem five₂_nonneg (p : E4) : 0 ≤ five₂ p := by unfold five₂; positivity

private theorem share (p q : E4) :
    decay p ^ (3 / 2 : ℝ) * decay q ≤ five₂ p + five₂ q := by
  have hp := decay_pos p
  have hq := decay_pos q
  have e (x : E4) : five₂ x = decay x ^ (3 / 2 : ℝ) * decay x := by
    rw [five₂, ← decay_rpow, ← Real.rpow_add_one (decay_pos x).ne']; norm_num
  rcases le_total (decay p) (decay q) with h | h
  · refine le_add_of_nonneg_of_le (five₂_nonneg p) ?_
    rw [e q]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le h (by norm_num)) hq.le
  · refine le_add_of_le_of_nonneg ?_ (five₂_nonneg q)
    rw [e p]
    exact mul_le_mul_of_nonneg_left h (by positivity)

private theorem vertE_sub_le (μ : Fin 4) (p q p' q' l : E4) :
    ‖vertE (gammaE μ) p q l - vertE (gammaE μ) p' q' l‖ ≤
      2968 * (‖p - p'‖ ^ (1 / 2 : ℝ) + ‖q - q'‖ ^ (1 / 2 : ℝ)) *
        (five₂ (p + l) + five₂ (p' + l) + five₂ (q + l) + five₂ (q' + l)) := by
  have e : vertE (gammaE μ) p q l - vertE (gammaE μ) p' q' l = ∑ ν, gammaE ν *
      ((propE (p + l) - propE (p' + l)) * gammaE μ * propE (q + l) +
        propE (p' + l) * gammaE μ * (propE (q + l) - propE (q' + l))) * gammaE ν := by
    rw [vertE_eq, vertE_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    noncomm_ring
  have h1 := propE_sub_half (p + l) (p' + l)
  have h2 := propE_sub_half (q + l) (q' + l)
  rw [add_sub_add_right_eq_sub] at h1 h2
  rw [e]
  refine (sandwich_le _).trans ?_
  have t1 := mul_gamma_le _ _ μ h1 (propE_le (q + l))
  have t2 := mul_gamma_le _ _ μ (propE_le (p' + l)) h2
  have s1 := share (p + l) (q + l)
  have s2 := share (p' + l) (q + l)
  have s3 := share (q + l) (p' + l)
  have s4 := share (q' + l) (p' + l)
  have n1 := five₂_nonneg (p + l)
  have n2 := five₂_nonneg (p' + l)
  have n3 := five₂_nonneg (q + l)
  have n4 := five₂_nonneg (q' + l)
  set d₁ := ‖p - p'‖ ^ (1 / 2 : ℝ) with hd₁
  set d₂ := ‖q - q'‖ ^ (1 / 2 : ℝ) with hd₂
  have hd1 : 0 ≤ d₁ := by positivity
  have hd2 : 0 ≤ d₂ := by positivity
  set T := five₂ (p + l) + five₂ (p' + l) + five₂ (q + l) + five₂ (q' + l) with hT
  have u1 : 53 * d₁ * (decay (p + l) ^ (3 / 2 : ℝ) + decay (p' + l) ^ (3 / 2 : ℝ)) *
      (7 * decay (q + l)) ≤ 371 * d₁ * (2 * T) := by
    calc _ = 371 * d₁ * (decay (p + l) ^ (3 / 2 : ℝ) * decay (q + l) +
          decay (p' + l) ^ (3 / 2 : ℝ) * decay (q + l)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have u2 : 7 * decay (p' + l) *
      (53 * d₂ * (decay (q + l) ^ (3 / 2 : ℝ) + decay (q' + l) ^ (3 / 2 : ℝ))) ≤
      371 * d₂ * (2 * T) := by
    calc _ = 371 * d₂ * (decay (q + l) ^ (3 / 2 : ℝ) * decay (p' + l) +
          decay (q' + l) ^ (3 / 2 : ℝ) * decay (p' + l)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have := (norm_add_le _ _).trans (add_le_add (t1.trans u1) (t2.trans u2))
  linarith

/-- **The difference of two vertex corrections.** -/
theorem vertRen_sub : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ (μ : Fin 4) (p q p' q' : E4),
    ‖vertRen s μ p q - vertRen s μ p' q'‖ ≤
      C * radWeight s * (‖p - p'‖ ^ (1 / 2 : ℝ) + ‖q - q'‖ ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := gauss_five
  refine ⟨2968 * (4 * C), by positivity, fun s hs μ p q p' q' => ?_⟩
  set d := ‖p - p'‖ ^ (1 / 2 : ℝ) + ‖q - q'‖ ^ (1 / 2 : ℝ) with hd
  have hd0 : 0 ≤ d := by positivity
  have i1 := h s hs p
  have i2 := h s hs p'
  have i3 := h s hs q
  have i4 := h s hs q'
  have hi := (((i1.1.fun_add i2.1).fun_add i3.1).fun_add i4.1).const_mul (2968 * d)
  rw [vertRen, vertRen, add_sub_add_right_eq_sub, innerMean_sub (tame_vertE μ p q)
    (tame_vertE μ p' q') hs]
  have e (l : E4) : gaussE s l * (2968 * d *
      (five₂ (p + l) + five₂ (p' + l) + five₂ (q + l) + five₂ (q' + l))) =
      2968 * d * (gaussE s l * (1 + ‖p + l‖) ^ (-(5 / 2) : ℝ) +
        gaussE s l * (1 + ‖p' + l‖) ^ (-(5 / 2) : ℝ) +
        gaussE s l * (1 + ‖q + l‖) ^ (-(5 / 2) : ℝ) +
        gaussE s l * (1 + ‖q' + l‖) ^ (-(5 / 2) : ℝ)) := by
    simp only [five₂]; ring
  refine (innerMean_le (hi.congr (.of_forall fun l => (e l).symm))
    (vertE_sub_le μ p q p' q')).trans ?_
  simp only [e]
  rw [integral_const_mul, integral_add ((i1.1.fun_add i2.1).fun_add i3.1) i4.1,
    integral_add (i1.1.fun_add i2.1) i3.1, integral_add i1.1 i2.1]
  calc _ ≤ 2968 * d * (C * radWeight s + C * radWeight s + C * radWeight s + C * radWeight s) := by
        gcongr
        exacts [i1.2, i2.2, i3.2, i4.2]
    _ = _ := by ring

/-! ### No site -/

private theorem slashE_eq (v : E4) : slashE (castE v) = ∑ ρ, (v ρ : ℂ) • gammaE ρ := rfl

/-- **The difference of two self-energies** is a vertex correction. -/
theorem selfRen_sub_eq {s : ℝ} (hs : 0 < s) (p p' : E4) :
    selfRen s p - selfRen s p' = ∑ ρ, ((p' ρ - p ρ : ℝ) : ℂ) • vertRen s ρ p p' := by
  have h1 (l : E4) : selfE p l - selfE p' l =
      ∑ ρ, ((p' ρ - p ρ : ℝ) : ℂ) • vertE (gammaE ρ) p p' l := by
    have hd : p' + l - (p + l) = p' - p := by abel
    simp only [selfE, vertE, Finset.smul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← sub_mul, ← mul_sub, propE_sub, hd, slashE_eq]
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, Pi.sub_apply]
  have h2 : innerMean s (selfE p) - innerMean s (selfE p') =
      ∑ ρ, ((p' ρ - p ρ : ℝ) : ℂ) • innerMean s (vertE (gammaE ρ) p p') := by
    rw [innerMean_sub (tame_selfE p) (tame_selfE p') hs]
    simp only [h1]
    ext i j
    simp only [innerMean, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have e (l : E4) : (gaussE s l : ℂ) *
        ∑ ρ, ((p' ρ - p ρ : ℝ) : ℂ) * vertE (gammaE ρ) p p' l i j =
        ∑ ρ, ((p' ρ - p ρ : ℝ) : ℂ) * ((gaussE s l : ℂ) * vertE (gammaE ρ) p p' l i j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ρ _ => mul_left_comm _ _ _
    simp only [e]
    rw [integral_finsetSum _ fun ρ _ => ((tame_vertE ρ p p').integrable hs i j).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [integral_const_mul]
    exact mul_left_comm _ _ _
  have h3 : slashE (castE p) - slashE (castE p') =
      -∑ ρ, ((p' ρ - p ρ : ℝ) : ℂ) • gammaE ρ := by
    rw [slashE_eq, slashE_eq, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    push_cast
    module
  have h4 : selfRen s p - selfRen s p' = innerMean s (selfE p) - innerMean s (selfE p') -
      (fieldLoop s : ℂ) • (slashE (castE p) - slashE (castE p')) := by
    simp only [selfRen]; module
  rw [h4, h2, h3]
  simp only [vertRen, smul_add, Finset.sum_add_distrib, smul_neg, sub_neg_eq_add, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun ρ _ => smul_comm _ _ _

/-! ### Two sites -/

private theorem pairE_eq (s : ℝ) (μ σ : Fin 4) (p q r : E4) :
    pairE s μ σ p q r = innerMean s (pairInt μ σ p q r) := rfl

private theorem pairInt_eq (μ σ : Fin 4) (p q r l : E4) : pairInt μ σ p q r l = ∑ ν, gammaE ν *
    (propE (p + l) * gammaE μ * propE (q + l) * gammaE σ * propE (r + l)) * gammaE ν := by
  simp only [pairInt, Matrix.mul_assoc]

private theorem three_le {A B D : Mat} (μ σ : Fin 4) {a b d : ℝ} (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b)
    (hD : ‖D‖ ≤ d) : ‖A * gammaE μ * B * gammaE σ * D‖ ≤ a * b * d :=
  mul_gamma_le _ _ σ (mul_gamma_le _ _ μ hA hB) hD

theorem tame_pairInt (μ σ : Fin 4) (p q r : E4) : Tame (pairInt μ σ p q r) := by
  refine ⟨fun i j => ?_, 4 * (7 * 7 * 7), fun l => ?_⟩
  · exact ((continuous_pairInt μ σ).comp (f := fun l : E4 => ((p, q, r), l))
      (by fun_prop)).matrix_elem i j
  · rw [pairInt_eq]
    exact (sandwich_le _).trans (mul_le_mul_of_nonneg_left (three_le μ σ (propE_le_seven _)
      (propE_le_seven _) (propE_le_seven _)) (by norm_num))

private theorem cube_share {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (add_nonneg (add_nonneg
    (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (c - a))), pow_nonneg ha 3,
    pow_nonneg hb 3, pow_nonneg hc 3, mul_nonneg (mul_nonneg ha hb) hc]

private theorem decay_cube (p : E4) : decay p ^ 3 ≤ five₂ p := by
  rw [five₂, ← decay_rpow, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (decay_pos p) (decay_le_one p) (by norm_num)

private theorem pairInt_sub_le (μ σ : Fin 4) (p q r p' q' r' l : E4) :
    ‖pairInt μ σ p q r l - pairInt μ σ p' q' r' l‖ ≤
      38416 * (‖p - p'‖ + ‖q - q'‖ + ‖r - r'‖) *
        (five₂ (p + l) + five₂ (p' + l) + five₂ (q + l) + five₂ (q' + l) + five₂ (r + l)) := by
  have e : pairInt μ σ p q r l - pairInt μ σ p' q' r' l = ∑ ν, gammaE ν *
      ((propE (p + l) - propE (p' + l)) * gammaE μ * propE (q + l) * gammaE σ * propE (r + l) +
        propE (p' + l) * gammaE μ * (propE (q + l) - propE (q' + l)) * gammaE σ * propE (r + l) +
        propE (p' + l) * gammaE μ * propE (q' + l) * gammaE σ *
          (propE (r + l) - propE (r' + l))) * gammaE ν := by
    rw [pairInt_eq, pairInt_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    noncomm_ring
  have h1 := propE_sub_le (p + l) (p' + l)
  have h2 := propE_sub_le (q + l) (q' + l)
  have h3 := propE_sub_le (r + l) (r' + l)
  rw [add_sub_add_right_eq_sub] at h1 h2 h3
  rw [e]
  refine (sandwich_le _).trans ?_
  have t1 := three_le μ σ h1 (propE_le (q + l)) (propE_le (r + l))
  have t2 := three_le μ σ (propE_le (p' + l)) h2 (propE_le (r + l))
  have t3 := three_le μ σ (propE_le (p' + l)) (propE_le (q' + l)) h3
  have a1 := decay_pos (p + l)
  have a2 := decay_pos (p' + l)
  have a3 := decay_pos (q + l)
  have a4 := decay_pos (q' + l)
  have a5 := decay_pos (r + l)
  have a6 := decay_pos (r' + l)
  have n1 := five₂_nonneg (p + l)
  have n2 := five₂_nonneg (p' + l)
  have n3 := five₂_nonneg (q + l)
  have n5 := five₂_nonneg (r + l)
  have n4 := five₂_nonneg (q' + l)
  set T := five₂ (p + l) + five₂ (p' + l) + five₂ (q + l) + five₂ (q' + l) + five₂ (r + l) with hT
  have cube (x y z : E4) : decay x * decay y * decay z ≤ five₂ x + five₂ y + five₂ z :=
    (cube_share (decay_pos x).le (decay_pos y).le (decay_pos z).le).trans
      (add_le_add (add_le_add (decay_cube x) (decay_cube y)) (decay_cube z))
  have w1 : decay (p + l) * decay (p' + l) * decay (q + l) * decay (r + l) ≤ T := by
    refine (mul_le_of_le_one_right (by positivity) (decay_le_one _)).trans ((cube _ _ _).trans ?_)
    linarith
  have w2 : decay (p' + l) * decay (q + l) * decay (r + l) * decay (q' + l) ≤ T := by
    refine (mul_le_of_le_one_right (by positivity) (decay_le_one _)).trans ((cube _ _ _).trans ?_)
    linarith
  have w3 : decay (p' + l) * decay (r + l) * decay (q' + l) * decay (r' + l) ≤ T := by
    refine (mul_le_of_le_one_right (by positivity) (decay_le_one _)).trans ((cube _ _ _).trans ?_)
    linarith
  have d1 := norm_nonneg (p - p')
  have d2 := norm_nonneg (q - q')
  have d3 := norm_nonneg (r - r')
  have u1 : 196 * ‖p - p'‖ * (decay (p + l) * decay (p' + l)) * (7 * decay (q + l)) *
      (7 * decay (r + l)) ≤ 9604 * ‖p - p'‖ * T := by
    calc _ = 9604 * ‖p - p'‖ *
          (decay (p + l) * decay (p' + l) * decay (q + l) * decay (r + l)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left w1 (by positivity)
  have u2 : 7 * decay (p' + l) * (196 * ‖q - q'‖ * (decay (q + l) * decay (q' + l))) *
      (7 * decay (r + l)) ≤ 9604 * ‖q - q'‖ * T := by
    calc _ = 9604 * ‖q - q'‖ *
          (decay (p' + l) * decay (q + l) * decay (r + l) * decay (q' + l)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left w2 (by positivity)
  have u3 : 7 * decay (p' + l) * (7 * decay (q' + l)) *
      (196 * ‖r - r'‖ * (decay (r + l) * decay (r' + l))) ≤ 9604 * ‖r - r'‖ * T := by
    calc _ = 9604 * ‖r - r'‖ *
          (decay (p' + l) * decay (r + l) * decay (q' + l) * decay (r' + l)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left w3 (by positivity)
  have := (norm_add₃_le (a := (propE (p + l) - propE (p' + l)) * gammaE μ * propE (q + l) *
    gammaE σ * propE (r + l))).trans (add_le_add_three (t1.trans u1) (t2.trans u2) (t3.trans u3))
  linarith

/-- **The difference of the inner photon around two sites.** -/
theorem pairE_sub : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ (μ σ : Fin 4) (p q r p' q' r' : E4),
    ‖pairE s μ σ p q r - pairE s μ σ p' q' r'‖ ≤
      C * radWeight s * (‖p - p'‖ + ‖q - q'‖ + ‖r - r'‖) := by
  obtain ⟨C, hC, h⟩ := gauss_five
  refine ⟨38416 * (5 * C), by positivity, fun s hs μ σ p q r p' q' r' => ?_⟩
  set d := ‖p - p'‖ + ‖q - q'‖ + ‖r - r'‖ with hd
  have hd0 : 0 ≤ d := by positivity
  have i1 := h s hs p
  have i2 := h s hs p'
  have i3 := h s hs q
  have i4 := h s hs q'
  have i5 := h s hs r
  have hi := ((((i1.1.fun_add i2.1).fun_add i3.1).fun_add i4.1).fun_add i5.1).const_mul (38416 * d)
  rw [pairE_eq, pairE_eq, innerMean_sub (tame_pairInt μ σ p q r) (tame_pairInt μ σ p' q' r') hs]
  have e (l : E4) : gaussE s l * (38416 * d *
      (five₂ (p + l) + five₂ (p' + l) + five₂ (q + l) + five₂ (q' + l) + five₂ (r + l))) =
      38416 * d * (gaussE s l * (1 + ‖p + l‖) ^ (-(5 / 2) : ℝ) +
        gaussE s l * (1 + ‖p' + l‖) ^ (-(5 / 2) : ℝ) +
        gaussE s l * (1 + ‖q + l‖) ^ (-(5 / 2) : ℝ) +
        gaussE s l * (1 + ‖q' + l‖) ^ (-(5 / 2) : ℝ) +
        gaussE s l * (1 + ‖r + l‖) ^ (-(5 / 2) : ℝ)) := by
    simp only [five₂]; ring
  refine (innerMean_le (hi.congr (.of_forall fun l => (e l).symm))
    (pairInt_sub_le μ σ p q r p' q' r')).trans ?_
  simp only [e]
  rw [integral_const_mul, integral_add (((i1.1.fun_add i2.1).fun_add i3.1).fun_add i4.1) i5.1,
    integral_add ((i1.1.fun_add i2.1).fun_add i3.1) i4.1,
    integral_add (i1.1.fun_add i2.1) i3.1, integral_add i1.1 i2.1]
  calc _ ≤ 38416 * d * (C * radWeight s + C * radWeight s + C * radWeight s + C * radWeight s +
          C * radWeight s) := by
        gcongr
        exacts [i1.2, i2.2, i3.2, i4.2, i5.2]
    _ = _ := by ring

/-- A line gives a small part of its decay to its outer momentum. -/
private theorem decay_part (p l : E4) : decay (p + l) ≤ (1 + ‖p‖) ^ (-(1 / 12) : ℝ) *
    (1 + ‖l‖) ^ (1 / 12 : ℝ) * decay (p + l) ^ (11 / 12 : ℝ) := by
  have h : 1 + ‖p‖ ≤ (1 + ‖p + l‖) * (1 + ‖l‖) := by
    have : ‖p‖ ≤ ‖p + l‖ + ‖l‖ := by simpa using norm_sub_le (p + l) l
    nlinarith [norm_nonneg (p + l), norm_nonneg l]
  have h1 := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 12)
  rw [Real.mul_rpow (by positivity) (by positivity)] at h1
  have hp : 0 < (1 + ‖p‖) ^ (1 / 12 : ℝ) := by positivity
  have hq : 0 < (1 + ‖p + l‖) ^ (1 / 12 : ℝ) := by positivity
  have hy := decay_pos (p + l)
  have e1 : decay (p + l) = decay (p + l) ^ (1 / 12 : ℝ) * decay (p + l) ^ (11 / 12 : ℝ) := by
    rw [← Real.rpow_add hy]; norm_num
  have e2 : decay (p + l) ^ (1 / 12 : ℝ) = ((1 + ‖p + l‖) ^ (1 / 12 : ℝ))⁻¹ := by
    rw [decay_rpow, Real.rpow_neg (by positivity)]
  conv_lhs => rw [e1]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [e2, Real.rpow_neg (by positivity), ← div_eq_inv_mul, inv_eq_one_div,
    div_le_div_iff₀ hq hp, one_mul]
  linarith

private theorem pairInt_le (μ σ : Fin 4) (p q r l : E4) : ‖pairInt μ σ p q r l‖ ≤
    1372 * ((1 + ‖p‖) * (1 + ‖q‖) * (1 + ‖r‖)) ^ (-(1 / 12) : ℝ) * ((1 + ‖l‖) ^ (1 / 4 : ℝ) *
      ((1 + ‖p + l‖) ^ (-(11 / 4) : ℝ) + (1 + ‖q + l‖) ^ (-(11 / 4) : ℝ) +
        (1 + ‖r + l‖) ^ (-(11 / 4) : ℝ))) := by
  rw [pairInt_eq]
  refine (sandwich_le _).trans ((mul_le_mul_of_nonneg_left (three_le μ σ (propE_le (p + l))
    (propE_le (q + l)) (propE_le (r + l))) (by norm_num)).trans ?_)
  have a1 := decay_pos (p + l)
  have a2 := decay_pos (q + l)
  have a3 := decay_pos (r + l)
  have e (x : E4) : (decay x ^ (11 / 12 : ℝ)) ^ 3 = (1 + ‖x‖) ^ (-(11 / 4) : ℝ) := by
    rw [← decay_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (decay_pos x).le]; norm_num
  have h1 := cube_share (a := decay (p + l) ^ (11 / 12 : ℝ)) (b := decay (q + l) ^ (11 / 12 : ℝ))
    (c := decay (r + l) ^ (11 / 12 : ℝ)) (by positivity) (by positivity) (by positivity)
  rw [e, e, e] at h1
  have hl : (1 + ‖l‖) ^ (1 / 4 : ℝ) =
      (1 + ‖l‖) ^ (1 / 12 : ℝ) * (1 + ‖l‖) ^ (1 / 12 : ℝ) * (1 + ‖l‖) ^ (1 / 12 : ℝ) := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; norm_num
  have h2 := mul_le_mul (mul_le_mul (decay_part p l) (decay_part q l) a2.le (by positivity))
    (decay_part r l) a3.le (by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    hl]
  calc _ = 1372 * (decay (p + l) * decay (q + l) * decay (r + l)) := by ring
    _ ≤ 1372 * _ := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 1372 * ((1 + ‖p‖) ^ (-(1 / 12) : ℝ) * (1 + ‖q‖) ^ (-(1 / 12) : ℝ) *
        (1 + ‖r‖) ^ (-(1 / 12) : ℝ)) * ((1 + ‖l‖) ^ (1 / 12 : ℝ) * (1 + ‖l‖) ^ (1 / 12 : ℝ) *
        (1 + ‖l‖) ^ (1 / 12 : ℝ) * (decay (p + l) ^ (11 / 12 : ℝ) *
          decay (q + l) ^ (11 / 12 : ℝ) * decay (r + l) ^ (11 / 12 : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
        (by positivity)

/-- **The inner photon around two sites** decays in all three outer momenta. -/
theorem pairE_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ (μ σ : Fin 4) (p q r : E4),
    ‖pairE s μ σ p q r‖ ≤
      C * radWeight s * ((1 + ‖p‖) * (1 + ‖q‖) * (1 + ‖r‖)) ^ (-(1 / 12) : ℝ) := by
  obtain ⟨C, hC, h⟩ := gauss_eleven
  refine ⟨1372 * (3 * C), by positivity, fun s hs μ σ p q r => ?_⟩
  set A := ((1 + ‖p‖) * (1 + ‖q‖) * (1 + ‖r‖)) ^ (-(1 / 12) : ℝ) with hA
  have hA0 : 0 ≤ A := by positivity
  have i1 := h s hs p
  have i2 := h s hs q
  have i3 := h s hs r
  have hi := ((i1.1.fun_add i2.1).fun_add i3.1).const_mul (1372 * A)
  have e (l : E4) : gaussE s l * (1372 * A * ((1 + ‖l‖) ^ (1 / 4 : ℝ) *
      ((1 + ‖p + l‖) ^ (-(11 / 4) : ℝ) + (1 + ‖q + l‖) ^ (-(11 / 4) : ℝ) +
        (1 + ‖r + l‖) ^ (-(11 / 4) : ℝ)))) = 1372 * A *
      (gaussE s l * ((1 + ‖l‖) ^ (1 / 4 : ℝ) * (1 + ‖p + l‖) ^ (-(11 / 4) : ℝ)) +
        gaussE s l * ((1 + ‖l‖) ^ (1 / 4 : ℝ) * (1 + ‖q + l‖) ^ (-(11 / 4) : ℝ)) +
        gaussE s l * ((1 + ‖l‖) ^ (1 / 4 : ℝ) * (1 + ‖r + l‖) ^ (-(11 / 4) : ℝ))) := by ring
  rw [pairE_eq]
  refine (innerMean_le (hi.congr (.of_forall fun l => (e l).symm)) (pairInt_le μ σ p q r)).trans ?_
  simp only [e]
  rw [integral_const_mul, integral_add (i1.1.fun_add i2.1) i3.1, integral_add i1.1 i2.1]
  calc _ ≤ 1372 * A * (C * radWeight s + C * radWeight s + C * radWeight s) := by
        gcongr
        exacts [i1.2, i2.2, i3.2]
    _ = _ := by ring

end QED.FourLoop.LoopB

end
