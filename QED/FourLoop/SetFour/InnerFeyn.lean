/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerEps
public import QED.FourLoop.SetFour.InnerRing
public import QED.FourLoop.SetFour.InnerLoopTurn
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Group IV(d): Feynman parameters and the energy integral at a positive prescription

One order of the loop with the real Minkowski line momenta `U j`, the mass `M` and the prescription
`ε > 0`, at the real loop momentum `q`.

* `wordAt`: the word of the loop with its propagators;
* `feyAt`: the same at fixed Feynman parameters, `wordAt_eq`;
* `turned`: the integrand after the rotation of the energy, in the centred loop momentum;
* `integral_wordAt`: the integral over the energy at fixed spatial loop momentum.

All denominators have the imaginary part `-ε`, so the Feynman formula holds although their real
parts have no sign, and all integrands are continuous.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.InnerLight

/-! ### Minkowski squares -/

/-- The Minkowski square of a real momentum. -/
def sqM (q : Fin 4 → ℝ) : ℝ := -q 0 ^ 2 + ∑ l : Fin 3, q l.succ ^ 2

theorem realE_eq (q : Fin 4 → ℝ) : realE q = ![-I * q 0, (q 1 : ℂ), (q 2 : ℂ), (q 3 : ℂ)] := by
  funext μ
  fin_cases μ <;> rfl

theorem realE_add (q r : Fin 4 → ℝ) : realE (q + r) = realE q + realE r := by
  rw [realE_eq, realE_eq, realE_eq]
  funext μ
  fin_cases μ <;> simp; ring

theorem sqC_realE (q : Fin 4 → ℝ) : sqC (realE q) = (sqM q : ℂ) := by
  rw [realE_eq]
  simp only [sqC, sqM, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.cons_val]
  push_cast
  rw [mul_pow, neg_sq, I_sq]
  change _ = -(q 0 : ℂ) ^ 2 + ((q 1 : ℂ) ^ 2 + (q 2 : ℂ) ^ 2 + (q 3 : ℂ) ^ 2)
  ring

section Order

variable (H : Fin 4 → Spin) (U : Fin 4 → Fin 4 → ℝ) (M ε : ℝ)

/-- The variance of the line momenta in the Minkowski square. -/
def gapM (x : Fin 3 → ℝ) : ℝ := ∑ j, weights x j * sqM (U j) - sqM (meanR U x)

/-- The constant in the combined denominator. -/
noncomputable def constAt (x : Fin 3 → ℝ) : ℂ := gapM U x + (((M ^ 2 : ℝ) : ℂ) - ε * I)

theorem constAt_eq (x : Fin 3 → ℝ) : constAt U M ε x = ((gapM U x + M ^ 2 : ℝ) : ℂ) - ε * I := by
  rw [constAt]
  push_cast
  ring

theorem constAt_im (x : Fin 3 → ℝ) : (constAt U M ε x).im = -ε := by
  rw [constAt_eq]
  simp [-ofReal_add]

/-- Completing the square. -/
theorem square_sumM (x : Fin 3 → ℝ) (q : Fin 4 → ℝ) (s : ℂ) :
    ∑ j, (weights x j : ℂ) * (sqC (realE (q + U j)) + s) =
      (sqM (q + meanR U x) : ℂ) + (gapM U x + s) := by
  have h := weights_sum x
  have h1 : ∑ j, weights x j * sqM (q + U j) = sqM (q + meanR U x) + gapM U x := by
    simp only [Fin.sum_univ_four] at h
    simp only [gapM, meanR, sqM, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_four, Fin.sum_univ_three]
    linear_combination (-q 0 ^ 2 + q (Fin.succ 0) ^ 2 + q (Fin.succ 1) ^ 2 +
      q (Fin.succ 2) ^ 2) * h
  have h2 : ∑ j, (weights x j : ℂ) = 1 := by exact_mod_cast h
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h2, sqC_realE]
  have h3 : ∑ j, (weights x j : ℂ) * (sqM (q + U j) : ℂ) =
      ((sqM (q + meanR U x) + gapM U x : ℝ) : ℂ) := by
    rw [← h1]
    push_cast
    rfl
  rw [h3]
  push_cast
  ring

theorem continuous_meanR : Continuous fun x => meanR U x := by
  have h := continuous_weights
  unfold meanR
  fun_prop

theorem continuous_sqM : Continuous sqM := by
  unfold sqM
  fun_prop

theorem continuous_gapM : Continuous fun x => gapM U x := by
  have h := continuous_weights
  have h1 := continuous_sqM.comp (continuous_meanR U)
  unfold gapM
  exact (continuous_finsetSum _ fun j _ => (h j).mul_const _).sub h1

theorem continuous_constAt : Continuous fun x => constAt U M ε x :=
  (continuous_ofReal.comp (continuous_gapM U)).add continuous_const

theorem continuous_realE : Continuous realE := by
  refine continuous_pi fun μ => ?_
  simp only [realE_eq]
  fin_cases μ <;> simp <;> fun_prop

theorem continuous_word {T : Type*} [TopologicalSpace T] {S : Fin 4 → T → Spin}
    (h : ∀ j, Continuous (S j)) : Continuous fun t => ringWord H fun j => S j t := by
  unfold ringWord
  fun_prop

theorem continuous_numE {T : Type*} [TopologicalSpace T] {v : T → Fin 4 → ℂ} (h : Continuous v) :
    Continuous fun t => numE M (v t) := by
  unfold numE slashE
  fun_prop

/-! ### The Feynman formula -/

/-- The word of the loop with its propagators. -/
noncomputable def wordAt (q : Fin 4 → ℝ) : ℂ :=
  ringWord H fun j => propAt M (((M ^ 2 : ℝ) : ℂ) - ε * I) (realE q + realE (U j))

/-- The numerator of the loop. -/
noncomputable def topAt (q : Fin 4 → ℝ) : ℂ := ringWord H fun j => numE M (realE (q + U j))

/-- The word of the loop at fixed Feynman parameters. -/
noncomputable def feyAt (x : Fin 3 → ℝ) (q : Fin 4 → ℝ) : ℂ :=
  topAt H U M q * (((sqM (q + meanR U x) : ℂ) + constAt U M ε x) ^ 4)⁻¹

/-- The Feynman formula for four denominators with a negative imaginary part. -/
theorem prod_inv_lower (a : Fin 4 → ℂ) (ha : ∀ i, (a i).im < 0) :
    ∏ i, (a i)⁻¹ = 6 * ∫ x in simplex, ((∑ j, (weights x j : ℂ) * a j) ^ 4)⁻¹ := by
  have h := prod_inv_four (fun i => I * a i) fun i => by simpa using ha i
  have e (x : Fin 3 → ℝ) : (∑ j, (weights x j : ℂ) * (I * a j)) ^ 4 =
      (∑ j, (weights x j : ℂ) * a j) ^ 4 := by
    have e1 : ∑ j, (weights x j : ℂ) * (I * a j) = I * ∑ j, (weights x j : ℂ) * a j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, mul_pow, I_pow_four, one_mul]
  simp only [e] at h
  rw [← h]
  simp only [mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [inv_pow, I_pow_four, inv_one, one_mul]

variable {ε}

theorem wordAt_eq (hε : 0 < ε) (q : Fin 4 → ℝ) :
    wordAt H U M ε q = 6 * ∫ x in simplex, feyAt H U M ε x q := by
  simp only [wordAt, propAt, ← realE_add, feyAt, topAt]
  rw [ringWord_smul, prod_inv_lower _ fun i => by simp [sqC_realE, hε, -ofReal_pow],
    integral_const_mul]
  simp only [square_sumM, constAt]
  ring

/-! ### The rotation -/

/-- The spatial part of the mean momentum. -/
def drift (x : Fin 3 → ℝ) : Fin 4 → ℝ := Fin.cons 0 fun l => meanR U x l.succ

variable (ε) in
/-- The integrand after the rotation of the energy, in the centred loop momentum `L`. -/
noncomputable def turned (x : Fin 3 → ℝ) (L : Fin 4 → ℝ) : ℂ :=
  ringWord H (fun j => numE M (realE (U j - meanR U x)) - slashE (castE L)) *
    (((sqE L : ℂ) + constAt U M ε x) ^ 4)⁻¹

/-- The energy integral at fixed parameters and fixed spatial momentum. -/
theorem turn_fey (hε : 0 < ε) (x v : Fin 3 → ℝ) :
    Integrable (fun t : ℝ => feyAt H U M ε x (Fin.cons t v)) ∧
    Integrable (fun t : ℝ => turned H U M ε x (Fin.cons t v + drift U x)) ∧
    ∫ t : ℝ, feyAt H U M ε x (Fin.cons t v) =
      I * ∫ t : ℝ, turned H U M ε x (Fin.cons t v + drift U x) := by
  set m := meanR U x with hm
  set A : Fin 4 → Spin := fun j => numE M (realE (U j - m)) -
    slashE (castE (Fin.cons 0 fun l => v l + m l.succ))
  set B : Spin := I • gammaE 0
  set w : ℂ := ((∑ l : Fin 3, (v l + m l.succ) ^ 2 : ℝ) : ℂ) + constAt U M ε x with hw
  have hw' : w.im < 0 := by
    rw [hw, add_im, constAt_im, ofReal_im, zero_add]
    linarith
  obtain ⟨i1, i2, e⟩ := turn_word H A B hw'
  have e1 : (fun t : ℝ => feyAt H U M ε x (Fin.cons t v)) = fun t : ℝ =>
      (fun t : ℝ => ringWord H (fun j => A j + (t : ℂ) • B) * ((-(t : ℂ) ^ 2 + w) ^ 4)⁻¹)
        (t + m 0) := by
    funext t
    have h1 (j : Fin 4) : numE M (realE ((Fin.cons t v : Fin 4 → ℝ) + U j)) =
        A j + ((t + m 0 : ℝ) : ℂ) • B := by
      simp only [A, B, numE, slashE, realE_eq, castE, Fin.sum_univ_four, Matrix.cons_val,
        Pi.add_apply, Pi.sub_apply]
      change _ - ((-I * ((t + U j 0 : ℝ) : ℂ)) • gammaE 0 + ((v 0 + U j 1 : ℝ) : ℂ) • gammaE 1 +
        ((v 1 + U j 2 : ℝ) : ℂ) • gammaE 2 + ((v 2 + U j 3 : ℝ) : ℂ) • gammaE 3) =
          _ - _ - (((0 : ℝ) : ℂ) • gammaE 0 + ((v 0 + m 1 : ℝ) : ℂ) • gammaE 1 +
            ((v 1 + m 2 : ℝ) : ℂ) • gammaE 2 + ((v 2 + m 3 : ℝ) : ℂ) • gammaE 3) + _
      push_cast
      module
    have h2 : (sqM ((Fin.cons t v : Fin 4 → ℝ) + m) : ℂ) + constAt U M ε x =
        -((t + m 0 : ℝ) : ℂ) ^ 2 + w := by
      simp only [sqM, hw, Pi.add_apply, Fin.cons_zero, Fin.cons_succ]
      push_cast
      ring
    simp only [feyAt, topAt, h1, ← hm, h2]
  have e2 : (fun t : ℝ => turned H U M ε x (Fin.cons t v + drift U x)) = fun t : ℝ =>
      ringWord H (fun j => A j + (I * (t : ℂ)) • B) * (((t : ℂ) ^ 2 + w) ^ 4)⁻¹ := by
    funext t
    have h1 (j : Fin 4) : numE M (realE (U j - m)) -
        slashE (castE ((Fin.cons t v : Fin 4 → ℝ) + drift U x)) = A j + (I * (t : ℂ)) • B := by
      simp only [A, B, slashE, castE, Fin.sum_univ_four, Pi.add_apply]
      change _ - (((t + 0 : ℝ) : ℂ) • gammaE 0 + ((v 0 + m 1 : ℝ) : ℂ) • gammaE 1 +
        ((v 1 + m 2 : ℝ) : ℂ) • gammaE 2 + ((v 2 + m 3 : ℝ) : ℂ) • gammaE 3) =
          _ - (((0 : ℝ) : ℂ) • gammaE 0 + ((v 0 + m 1 : ℝ) : ℂ) • gammaE 1 +
            ((v 1 + m 2 : ℝ) : ℂ) • gammaE 2 + ((v 2 + m 3 : ℝ) : ℂ) • gammaE 3) + _
      rw [smul_smul, mul_right_comm, I_mul_I]
      push_cast
      module
    have h2 : (sqE ((Fin.cons t v : Fin 4 → ℝ) + drift U x) : ℂ) + constAt U M ε x =
        (t : ℂ) ^ 2 + w := by
      simp only [sqE, hw, Fin.sum_univ_succ (n := 3), Pi.add_apply, Fin.cons_zero, Fin.cons_succ,
        drift, add_zero, ← hm]
      push_cast
      ring
    simp only [turned, ← hm, h1, h2]
  rw [e1, e2]
  refine ⟨i1.comp_add_right (m 0), i2, ?_⟩
  rw [integral_add_right_eq_self (fun t : ℝ => ringWord H (fun j => A j + (t : ℂ) • B) *
    ((-(t : ℂ) ^ 2 + w) ^ 4)⁻¹) (m 0)]
  exact e

/-! ### The energy integral and the parameters -/

/-- The lower bound of a denominator with the imaginary part `-ε`. -/
theorem low_im (hε : 0 < ε) {K r b : ℝ} (hb : |b| ≤ K) :
    1 + |r| ≤ ((1 + K) / ε + 1) * ‖(r : ℂ) + ((b : ℂ) - ε * I)‖ := by
  set z : ℂ := (r : ℂ) + ((b : ℂ) - ε * I)
  have hK : 0 ≤ K := (abs_nonneg b).trans hb
  have h1 : ε ≤ ‖z‖ := by
    have h := abs_im_le_norm z
    have h' : z.im = -ε := by simp [z]
    rwa [h', abs_neg, abs_of_pos hε] at h
  have h2 : |r + b| ≤ ‖z‖ := by
    have h := abs_re_le_norm z
    have h' : z.re = r + b := by simp [z]
    rwa [h'] at h
  have h3 : |r| ≤ |r + b| + |b| := by simpa using abs_sub (r + b) b
  have h4 : 1 + K ≤ (1 + K) / ε * ‖z‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  linarith

theorem denominator_ne (hε : 0 < ε) (x : Fin 3 → ℝ) (r : ℝ) :
    (r : ℂ) + constAt U M ε x ≠ 0 := by
  intro h
  have h1 := congrArg im h
  rw [add_im, constAt_im, ofReal_im, zero_add, zero_im] at h1
  linarith

theorem bounded_simplex {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ simplex, |f x| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_simplex.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max K 0, le_max_right _ _, fun x hx => (hK x hx).trans (le_max_left _ _)⟩

theorem continuous_feyAt (hε : 0 < ε) (v : Fin 3 → ℝ) :
    Continuous fun p : (Fin 3 → ℝ) × ℝ => feyAt H U M ε p.1 (Fin.cons p.2 v) := by
  have hc : Continuous fun p : (Fin 3 → ℝ) × ℝ => (Fin.cons p.2 v : Fin 4 → ℝ) :=
    continuous_pi fun μ => by
      refine Fin.cases ?_ (fun l => ?_) μ
      · simpa using continuous_snd
      · simpa using continuous_const
  have h1 : Continuous fun p : (Fin 3 → ℝ) × ℝ => topAt H U M (Fin.cons p.2 v) :=
    continuous_word H fun j => continuous_numE M (continuous_realE.comp (hc.add continuous_const))
  have h2 : Continuous fun p : (Fin 3 → ℝ) × ℝ =>
      (sqM ((Fin.cons p.2 v : Fin 4 → ℝ) + meanR U p.1) : ℂ) + constAt U M ε p.1 :=
    (continuous_ofReal.comp (continuous_sqM.comp
      (hc.add ((continuous_meanR U).comp continuous_fst)))).add
        ((continuous_constAt U M ε).comp continuous_fst)
  exact h1.mul ((h2.pow 4).inv₀ fun p => pow_ne_zero 4 (denominator_ne U M hε _ _))

/-- At fixed spatial momentum the integrand is integrable over the energy and the parameters. -/
theorem fey_integrable (hε : 0 < ε) (v : Fin 3 → ℝ) :
    Integrable (fun p : (Fin 3 → ℝ) × ℝ => feyAt H U M ε p.1 (Fin.cons p.2 v))
      ((volume.restrict simplex).prod volume) := by
  -- the numerator
  obtain ⟨a, ha⟩ := word_poly H (fun j => numE M (realE ((Fin.cons 0 v : Fin 4 → ℝ) + U j)))
    (I • gammaE 0)
  have htop (t : ℝ) : topAt H U M (Fin.cons t v) = ∑ i, a i * (t : ℂ) ^ (i : ℕ) := by
    rw [← ha, topAt]
    refine congrArg (ringWord H) (funext fun j => ?_)
    simp only [numE, slashE, realE_eq, Fin.sum_univ_four, Matrix.cons_val, Pi.add_apply]
    change _ - ((-I * ((t + U j 0 : ℝ) : ℂ)) • gammaE 0 + ((v 0 + U j 1 : ℝ) : ℂ) • gammaE 1 +
      ((v 1 + U j 2 : ℝ) : ℂ) • gammaE 2 + ((v 2 + U j 3 : ℝ) : ℂ) • gammaE 3) =
        _ - ((-I * ((0 + U j 0 : ℝ) : ℂ)) • gammaE 0 + ((v 0 + U j 1 : ℝ) : ℂ) • gammaE 1 +
          ((v 1 + U j 2 : ℝ) : ℂ) • gammaE 2 + ((v 2 + U j 3 : ℝ) : ℂ) • gammaE 3) + _
    push_cast
    module
  have htop' (t : ℝ) : ‖topAt H U M (Fin.cons t v)‖ ≤ (∑ i, ‖a i‖) * (1 + |t|) ^ 4 := by
    rw [htop, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (pow_le_pow_left₀ (abs_nonneg t) (by linarith : |t| ≤ 1 + |t|) _).trans ?_
    exact pow_le_pow_right₀ (by linarith [abs_nonneg t]) (by omega)
  -- the denominator
  obtain ⟨K₁, hK₁, b₁⟩ := bounded_simplex (f := fun x => meanR U x 0)
    ((continuous_apply 0).comp (continuous_meanR U))
  obtain ⟨K₂, hK₂, b₂⟩ := bounded_simplex
    (f := fun x => ∑ l : Fin 3, (v l + meanR U x l.succ) ^ 2 + (gapM U x + M ^ 2)) (by
      have h1 := continuous_meanR U
      have h2 := continuous_gapM U
      fun_prop)
  set c : ℝ := 2 * (1 + K₁) ^ 2 * ((1 + K₂) / ε + 1)
  have hc : 0 < c := by positivity
  have hden (t : ℝ) {x : Fin 3 → ℝ} (hx : x ∈ simplex) : c⁻¹ * (1 + |t|) ^ 2 ≤
      ‖(sqM ((Fin.cons t v : Fin 4 → ℝ) + meanR U x) : ℂ) + constAt U M ε x‖ := by
    have h1 := low_im hε (r := -(t + meanR U x 0) ^ 2) (b₂ x hx)
    have e : (sqM ((Fin.cons t v : Fin 4 → ℝ) + meanR U x) : ℂ) + constAt U M ε x =
        ((-(t + meanR U x 0) ^ 2 : ℝ) : ℂ) + (((∑ l : Fin 3, (v l + meanR U x l.succ) ^ 2 +
          (gapM U x + M ^ 2) : ℝ) : ℂ) - ε * I) := by
      simp only [sqM, constAt, Pi.add_apply, Fin.cons_zero, Fin.cons_succ]
      push_cast
      ring
    rw [e, inv_mul_le_iff₀ hc]
    have h2 : 1 + |t| ≤ (1 + K₁) * (1 + |t + meanR U x 0|) := by
      have h3 : |t| ≤ |t + meanR U x 0| + |meanR U x 0| := by
        simpa using abs_sub (t + meanR U x 0) (meanR U x 0)
      nlinarith [b₁ x hx, abs_nonneg (t + meanR U x 0)]
    rw [abs_neg, abs_pow, sq_abs] at h1
    calc (1 + |t|) ^ 2 ≤ ((1 + K₁) * (1 + |t + meanR U x 0|)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
      _ ≤ 2 * (1 + K₁) ^ 2 * (1 + (t + meanR U x 0) ^ 2) := by
          rw [mul_pow, ← sq_abs (t + meanR U x 0)]
          nlinarith [sq_nonneg (1 - |t + meanR U x 0|), sq_nonneg (1 + K₁),
            mul_nonneg (sq_nonneg (1 + K₁)) (sq_nonneg (1 - |t + meanR U x 0|))]
      _ ≤ _ := by
          rw [mul_assoc (2 * (1 + K₁) ^ 2)]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hfin : IsFiniteMeasure (volume.restrict simplex) :=
    isFiniteMeasure_restrict.mpr isCompact_simplex.measure_lt_top.ne
  have hi : Integrable (fun t : ℝ => (∑ i, ‖a i‖) * c ^ 4 * (1 + ‖t‖) ^ (-(4 : ℝ))) :=
    (integrable_one_add_norm (by simp)).const_mul _
  refine ((integrable_const (μ := volume.restrict simplex) (1 : ℝ)).mul_prod hi).mono'
    (continuous_feyAt H U M hε v).aestronglyMeasurable ?_
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
  refine (ae_restrict_iff' (measurableSet_simplex.prod MeasurableSet.univ)).mpr
    (.of_forall fun p hp => ?_)
  obtain ⟨x, t⟩ := p
  have hx : x ∈ simplex := hp.1
  have ht : 0 < 1 + |t| := by positivity
  have h1 : ‖(((sqM ((Fin.cons t v : Fin 4 → ℝ) + meanR U x) : ℂ) + constAt U M ε x) ^ 4)⁻¹‖ ≤
      ((c⁻¹ * (1 + |t|) ^ 2) ^ 4)⁻¹ := by
    rw [norm_inv, norm_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (hden t hx) 4)
  rw [one_mul, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.norm_eq_abs, Real.rpow_neg ht.le,
    Real.rpow_natCast]
  calc ‖feyAt H U M ε x (Fin.cons t v)‖ ≤
        (∑ i, ‖a i‖) * (1 + |t|) ^ 4 * ((c⁻¹ * (1 + |t|) ^ 2) ^ 4)⁻¹ := by
        rw [feyAt, norm_mul]
        exact mul_le_mul (htop' t) h1 (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

/-- **The energy integral of one order** at fixed spatial momentum. -/
theorem integral_wordAt (hε : 0 < ε) (v : Fin 3 → ℝ) :
    Integrable (fun t : ℝ => wordAt H U M ε (Fin.cons t v)) ∧
      IntegrableOn (fun x => ∫ t : ℝ, turned H U M ε x (Fin.cons t v + drift U x)) simplex ∧
      ∫ t : ℝ, wordAt H U M ε (Fin.cons t v) =
        6 * I * ∫ x in simplex, ∫ t : ℝ, turned H U M ε x (Fin.cons t v + drift U x) := by
  have h := fey_integrable H U M hε v
  have e (x : Fin 3 → ℝ) := (turn_fey H U M hε x v).2.2
  simp only [wordAt_eq H U M hε]
  refine ⟨h.integral_prod_right.const_mul 6, ?_, ?_⟩
  · have h1 := h.integral_prod_left.const_mul (I⁻¹)
    refine h1.congr (.of_forall fun x => ?_)
    simp only
    rw [e, ← mul_assoc, inv_mul_cancel₀ I_ne_zero, one_mul]
  · rw [integral_const_mul, ← integral_integral_swap h]
    simp only [e]
    rw [integral_const_mul]
    ring

end Order

end QED.FourLoop.InnerLight

end
