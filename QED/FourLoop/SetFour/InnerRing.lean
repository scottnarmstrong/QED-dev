/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerMoment
public import QED.FourLoop.SetFour.InnerTame
import QED.TotalProof.LblEuclidContour
import QED.Integration.FeynmanParameterGeneral
import QED.Integration.SimplexMerge
import QED.Integration.TwoLoopParametricAlgebra
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Group IV(d): one order of the loop at real momenta

`ringProp H M w q` is the word of the loop with the vertices `H`, the mass `M`, the line momenta
`w j` and the loop momentum `q`. `ring_real`: for real line momenta the difference of two masses is
integrable over `q ∈ ℝ⁴`, and its integral is `π²` times an integral over three Feynman parameters.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.InnerLight

/-- The denominator of one line of the loop. -/
def lineDen (M : ℝ) (w : Fin 4 → ℂ) (q : Fin 4 → ℝ) : ℂ := sqC (castE q + w) + (M : ℂ) ^ 2

/-- The word of the loop with its propagators. -/
noncomputable def ringProp (H : Fin 4 → Spin) (M : ℝ) (w : Fin 4 → Fin 4 → ℂ) (q : Fin 4 → ℝ) : ℂ :=
  ringWord H fun j => (lineDen M (w j) q)⁻¹ • numE M (castE q + w j)

theorem ringWord_smul (H S : Fin 4 → Spin) (a : Fin 4 → ℂ) :
    ringWord H (fun j => a j • S j) = (∏ j, a j) * ringWord H S := by
  simp only [ringWord, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul, Fin.prod_univ_four]
  ring

theorem numE_add (M : ℝ) (w : Fin 4 → ℂ) (q : Fin 4 → ℝ) :
    numE M (castE q + w) = numE M w - slashE (castE q) := by
  simp only [numE, slashE, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

theorem ringProp_eq (H : Fin 4 → Spin) (M : ℝ) (w : Fin 4 → Fin 4 → ℂ) (q : Fin 4 → ℝ) :
    ringProp H M w q = (∏ j, (lineDen M (w j) q)⁻¹) *
      ringWord H fun j => numE M (w j) - slashE (castE q) := by
  simp only [ringProp, ringWord_smul, numE_add]

theorem continuous_weights (j : Fin 4) : Continuous fun x => weights x j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [weights, Fin.cons_zero]
    fun_prop
  · simp only [weights, Fin.cons_succ]
    fun_prop

theorem simplex_eq : simplex = QED.Integration.Feynman.simplexSet 3 :=
  Set.ext fun x => (QED.Integration.SimplexMerge.mem_simplexSet_iff_le (by norm_num) x).symm

theorem isCompact_simplex : IsCompact simplex :=
  simplex_eq ▸ QED.Integration.Feynman.isCompact_simplexSet 3

theorem measurableSet_simplex : MeasurableSet simplex := isCompact_simplex.measurableSet

/-- The Feynman formula for four denominators. -/
theorem prod_inv_four (a : Fin 4 → ℂ) (ha : ∀ i, 0 < (a i).re) :
    ∏ i, (a i)⁻¹ = 6 * ∫ x in simplex, ((∑ j, (weights x j : ℂ) * a j) ^ 4)⁻¹ := by
  have h := lbl_prod_inv_eq_simplex (n := 3) ![a 1, a 2, a 3, a 0] (by
    intro i
    fin_cases i <;> simp [ha])
  have e (x : Fin 3 → ℝ) : ∑ i, (QED.Integration.Feynman.simplexPoint x i : ℂ) *
      (![a 1, a 2, a 3, a 0] : Fin 4 → ℂ) i = ∑ j, (weights x j : ℂ) * a j := by
    rw [Fin.sum_univ_castSucc, QED.Integration.TwoLoop.simplexPoint_last]
    simp only [QED.Integration.TwoLoop.simplexPoint_castSucc]
    rw [Fin.sum_univ_succ (n := 3)]
    simp only [weights, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_three]
    exact add_comm _ _
  simp only [e] at h
  rw [simplex_eq]
  refine Eq.trans ?_ (h.trans ?_)
  · simp [Fin.prod_univ_four]
    ring
  · norm_num [Nat.factorial]

section Real

variable (u : Fin 4 → Fin 4 → ℝ)

/-- The mean of the real line momenta. -/
def meanR (x : Fin 3 → ℝ) : Fin 4 → ℝ := ∑ j, weights x j • u j

/-- The variance of the real line momenta. -/
def gapR (x : Fin 3 → ℝ) : ℝ := ∑ j, weights x j * sqE (u j) - sqE (meanR u x)

private theorem sqE_nonneg (L : Fin 4 → ℝ) : 0 ≤ sqE L := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Completing the square. -/
theorem square_sum (M : ℝ) (x : Fin 3 → ℝ) (q : Fin 4 → ℝ) :
    ∑ j, weights x j * (sqE (q + u j) + M ^ 2) = sqE (q + meanR u x) + (M ^ 2 + gapR u x) := by
  have h := weights_sum x
  simp only [Fin.sum_univ_four] at h
  simp only [gapR, meanR, sqE, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_four]
  linear_combination (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 + M ^ 2) * h

theorem gapR_nonneg {x : Fin 3 → ℝ} (hx : x ∈ simplex) : 0 ≤ gapR u x := by
  have h := square_sum u 0 x (-meanR u x)
  have h0 : sqE (-meanR u x + meanR u x) = 0 := by simp [sqE]
  rw [h0] at h
  have h1 : 0 ≤ ∑ j, weights x j * (sqE (-meanR u x + u j) + 0 ^ 2) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (weights_nonneg hx j)
      (add_nonneg (sqE_nonneg _) (sq_nonneg _))
  linarith

theorem lineDen_real (M : ℝ) (w q : Fin 4 → ℝ) :
    lineDen M (castE w) q = ((sqE (q + w) + M ^ 2 : ℝ) : ℂ) := by
  simp [lineDen, sqC, sqE, castE]

theorem line_lower {M : ℝ} (hM : 0 < M) : ∃ c : ℝ, 0 < c ∧ ∀ j q,
    c * (1 + ‖q‖) ^ 2 ≤ sqE (q + u j) + M ^ 2 := by
  have hm : 0 < min (M ^ 2) 1 := lt_min (by positivity) one_pos
  refine ⟨min (M ^ 2) 1 / 2 / (1 + ‖u‖) ^ 2, by positivity, fun j q => ?_⟩
  refine le_trans ?_ (square_ge (D := M ^ 2) (sq_nonneg M) (q + u j))
  have h1 : 1 + ‖q‖ ≤ (1 + ‖u‖) * (1 + ‖q + u j‖) := by
    have h : ‖q‖ ≤ ‖q + u j‖ + ‖u j‖ := by simpa using norm_sub_le (q + u j) (u j)
    have h' : ‖u j‖ ≤ ‖u‖ := norm_le_pi_norm u j
    nlinarith [norm_nonneg u, norm_nonneg (q + u j)]
  have h2 : (1 + ‖q‖) ^ 2 ≤ (1 + ‖u‖) ^ 2 * (1 + ‖q + u j‖) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 2
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc _ ≤ min (M ^ 2) 1 / 2 * ((1 + ‖u‖) ^ 2 * (1 + ‖q + u j‖) ^ 2) := by gcongr
    _ = _ := by ring

end Real

/-- The inverse fourth powers of two numbers with a lower bound. -/
theorem inv_four_sub {a b e : ℝ} (he : 0 < e) (ha : e ≤ a) (hb : e ≤ b) :
    |(a ^ 4)⁻¹ - (b ^ 4)⁻¹| ≤ 4 * |a - b| / e ^ 5 := by
  have ha0 := he.trans_le ha
  have hb0 := he.trans_le hb
  have h1 : a⁻¹ ≤ e⁻¹ := inv_anti₀ he ha
  have h2 : b⁻¹ ≤ e⁻¹ := inv_anti₀ he hb
  have h3 : 0 < a⁻¹ := inv_pos.mpr ha0
  have h4 : 0 < b⁻¹ := inv_pos.mpr hb0
  have e1 : (a ^ 4)⁻¹ - (b ^ 4)⁻¹ = -(a - b) * (a⁻¹ * b⁻¹) *
      (a⁻¹ ^ 3 + a⁻¹ ^ 2 * b⁻¹ + a⁻¹ * b⁻¹ ^ 2 + b⁻¹ ^ 3) := by
    field_simp
    ring
  rw [e1, abs_mul, abs_mul, abs_neg, abs_of_pos (mul_pos h3 h4),
    abs_of_pos (by positivity : 0 < a⁻¹ ^ 3 + a⁻¹ ^ 2 * b⁻¹ + a⁻¹ * b⁻¹ ^ 2 + b⁻¹ ^ 3)]
  calc _ ≤ |a - b| * (e⁻¹ * e⁻¹) * (e⁻¹ ^ 3 + e⁻¹ ^ 2 * e⁻¹ + e⁻¹ * e⁻¹ ^ 2 + e⁻¹ ^ 3) := by gcongr
    _ = _ := by field_simp; norm_num

section Order

variable (H : Fin 4 → Spin) (u : Fin 4 → Fin 4 → ℝ)

/-- The numerator of one order at real line momenta. -/
noncomputable def wordR (M : ℝ) (q : Fin 4 → ℝ) : ℂ :=
  ringWord H fun j => numE M (castE (u j)) - slashE (castE q)

/-- The combined denominator of one order at real line momenta. -/
def squareR (M : ℝ) (q : Fin 4 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ j, weights x j * (sqE (q + u j) + M ^ 2)

/-- The difference of two masses at fixed momentum and fixed parameters. -/
noncomputable def pairR (M M' : ℝ) (q : Fin 4 → ℝ) (x : Fin 3 → ℝ) : ℂ :=
  wordR H u M q * (((squareR u M q x) ^ 4 : ℝ) : ℂ)⁻¹ -
    wordR H u M' q * (((squareR u M' q x) ^ 4 : ℝ) : ℂ)⁻¹

/-- The value of one order at fixed parameters. -/
noncomputable def valueR (M : ℝ) (x : Fin 3 → ℝ) : ℂ :=
  ringValue H (fun j => numE M (castE (u j - meanR u x))) (M ^ 2 + gapR u x)

private theorem continuous_squareR (M : ℝ) :
    Continuous fun p : (Fin 4 → ℝ) × (Fin 3 → ℝ) => squareR u M p.1 p.2 := by
  have h1 := continuous_weights
  have h2 := lblLoop_continuous_sqE
  simp only [squareR]
  fun_prop

private theorem squareR_lower {M : ℝ} (hM : 0 < M) : ∃ c : ℝ, 0 < c ∧ ∀ q, ∀ x ∈ simplex,
    c * (1 + ‖q‖) ^ 2 ≤ squareR u M q x := by
  obtain ⟨c, hc, l⟩ := line_lower u hM
  refine ⟨c, hc, fun q x hx => ?_⟩
  calc _ = ∑ j, weights x j * (c * (1 + ‖q‖) ^ 2) := by
        rw [← Finset.sum_mul, weights_sum, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (l j q) (weights_nonneg hx j)

private theorem pairR_integrable {M M' : ℝ} (hM : 0 < M) (hM' : 0 < M') :
    Integrable (fun p : (Fin 4 → ℝ) × (Fin 3 → ℝ) => pairR H u M M' p.1 p.2)
      (volume.prod (volume.restrict simplex)) := by
  obtain ⟨c₁, hc₁, l₁⟩ := squareR_lower u hM
  obtain ⟨c₂, hc₂, l₂⟩ := squareR_lower u hM'
  obtain ⟨g1, C₁, hC₁, b₁⟩ := growth_ring H fun j => numE M (castE (u j))
  obtain ⟨g2, C₂, hC₂, b₂⟩ := growth_ring_sub H (fun j => numE M (castE (u j)))
    fun j => numE M' (castE (u j))
  have g3 := (growth_ring H fun j => numE M' (castE (u j))).1
  set c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  have low₁ (q : Fin 4 → ℝ) {x : Fin 3 → ℝ} (hx : x ∈ simplex) :=
    (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (sq_nonneg (1 + ‖q‖))).trans (l₁ q x hx)
  have low₂ (q : Fin 4 → ℝ) {x : Fin 3 → ℝ} (hx : x ∈ simplex) :=
    (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (sq_nonneg (1 + ‖q‖))).trans (l₂ q x hx)
  have diff (q : Fin 4 → ℝ) (x : Fin 3 → ℝ) :
      squareR u M q x - squareR u M' q x = M ^ 2 - M' ^ 2 := by
    simp only [squareR, ← Finset.sum_sub_distrib, ← mul_sub, add_sub_add_left_eq_sub]
    rw [← Finset.sum_mul, weights_sum, one_mul]
  set K : ℝ := C₁ * (4 * |M ^ 2 - M' ^ 2| / c ^ 5) + C₂ / c ^ 4 with hK
  have hfin : IsFiniteMeasure (volume.restrict simplex) :=
    isFiniteMeasure_restrict.mpr isCompact_simplex.measure_lt_top.ne
  have hi : Integrable (fun q : Fin 4 → ℝ => K * (1 + ‖q‖) ^ (-(5 : ℝ))) :=
    (integrable_one_add_norm (by simp; norm_num)).const_mul _
  refine (hi.mul_prod (integrable_const (μ := volume.restrict simplex) (1 : ℝ))).mono' ?_ ?_
  · refine (((g1.measurable.comp measurable_fst).mul ?_).sub
      ((g3.measurable.comp measurable_fst).mul ?_)).aestronglyMeasurable
    · exact (continuous_ofReal.comp ((continuous_squareR u M).pow 4)).measurable.inv
    · exact (continuous_ofReal.comp ((continuous_squareR u M').pow 4)).measurable.inv
  · rw [← Measure.restrict_univ (μ := (volume : Measure (Fin 4 → ℝ))), Measure.prod_restrict]
    refine (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_simplex)).mpr
      (.of_forall fun p hp => ?_)
    obtain ⟨q, x⟩ := p
    have hx : x ∈ simplex := hp.2
    have hq : 0 < 1 + ‖q‖ := by positivity
    have he : 0 < c * (1 + ‖q‖) ^ 2 := by positivity
    have e1 : pairR H u M M' q x = wordR H u M q *
        ((((squareR u M q x) ^ 4)⁻¹ - ((squareR u M' q x) ^ 4)⁻¹ : ℝ) : ℂ) +
          (wordR H u M q - wordR H u M' q) * ((((squareR u M' q x) ^ 4)⁻¹ : ℝ) : ℂ) := by
      simp only [pairR]
      push_cast
      ring
    have h1 := inv_four_sub he (low₁ q hx) (low₂ q hx)
    rw [diff] at h1
    have h2 : ((squareR u M' q x) ^ 4)⁻¹ ≤ ((c * (1 + ‖q‖) ^ 2) ^ 4)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ he.le (low₂ q hx) 4)
    have h3 : 0 ≤ ((squareR u M' q x) ^ 4)⁻¹ := by positivity
    rw [e1, mul_one, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hq.le,
      Real.rpow_natCast]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_of_nonneg h3]
    calc _ ≤ C₁ * (1 + ‖q‖) ^ 4 * (4 * |M ^ 2 - M' ^ 2| / (c * (1 + ‖q‖) ^ 2) ^ 5) +
          C₂ * (1 + ‖q‖) ^ 3 * ((c * (1 + ‖q‖) ^ 2) ^ 4)⁻¹ :=
            add_le_add (mul_le_mul (b₁ q) h1 (abs_nonneg _) (by positivity))
              (mul_le_mul (b₂ q) h2 h3 (by positivity))
      _ ≤ C₁ * (4 * |M ^ 2 - M' ^ 2| / c ^ 5) * ((1 + ‖q‖) ^ 5)⁻¹ +
          C₂ / c ^ 4 * ((1 + ‖q‖) ^ 5)⁻¹ := by
            refine add_le_add ?_ (le_of_eq ?_)
            · have hr : ((1 + ‖q‖) ^ 6)⁻¹ ≤ ((1 + ‖q‖) ^ 5)⁻¹ :=
                inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [norm_nonneg q])
                  (by norm_num))
              calc _ = C₁ * (4 * |M ^ 2 - M' ^ 2| / c ^ 5) * ((1 + ‖q‖) ^ 6)⁻¹ := by
                    field_simp
                _ ≤ _ := by gcongr
            · field_simp
      _ = _ := by rw [hK]; ring

private theorem feynman_one {M : ℝ} (hM : 0 < M) (q : Fin 4 → ℝ) :
    IntegrableOn (fun x => wordR H u M q * (((squareR u M q x) ^ 4 : ℝ) : ℂ)⁻¹) simplex ∧
      ringProp H M (fun j => castE (u j)) q =
        6 * ∫ x in simplex, wordR H u M q * (((squareR u M q x) ^ 4 : ℝ) : ℂ)⁻¹ := by
  obtain ⟨c, hc, l⟩ := squareR_lower u hM
  constructor
  · refine ContinuousOn.integrableOn_compact isCompact_simplex ?_
    refine continuousOn_const.mul (ContinuousOn.inv₀ ?_ fun x hx => ?_)
    · exact (continuous_ofReal.comp
        (((continuous_squareR u M).comp (Continuous.prodMk_right q)).pow 4)).continuousOn
    · have h : 0 < squareR u M q x := (by positivity : 0 < c * (1 + ‖q‖) ^ 2).trans_le (l q x hx)
      exact ofReal_ne_zero.mpr (pow_pos h 4).ne'
  · rw [ringProp_eq, integral_const_mul]
    simp only [lineDen_real]
    rw [prod_inv_four _ fun j => by
      rw [ofReal_re]
      have := sqE_nonneg (q + u j)
      positivity]
    have e (x : Fin 3 → ℝ) : (∑ j, (weights x j : ℂ) * ((sqE (q + u j) + M ^ 2 : ℝ) : ℂ)) ^ 4 =
        (((squareR u M q x) ^ 4 : ℝ) : ℂ) := by
      simp only [squareR]
      push_cast
      rfl
    simp only [e, wordR]
    ring

private theorem moment_one {M M' : ℝ} (hM : 0 < M) (hM' : 0 < M') {x : Fin 3 → ℝ}
    (hx : x ∈ simplex) : 6 * ∫ q, pairR H u M M' q x =
      (Real.pi : ℂ) ^ 2 * (valueR H u M x - valueR H u M' x) := by
  have hg := gapR_nonneg u hx
  have h := (ring_moment H (fun j => numE M (castE (u j - meanR u x)))
    (fun j => numE M' (castE (u j - meanR u x))) (D := M ^ 2 + gapR u x)
    (D' := M' ^ 2 + gapR u x) (by positivity) (by positivity)).2
  have e (N : ℝ) (q : Fin 4 → ℝ) : wordR H u N (q - meanR u x) = ringWord H fun j =>
      numE N (castE (u j - meanR u x)) - slashE (castE q) := by
    unfold wordR
    refine congrArg (ringWord H) (funext fun j => ?_)
    simp only [numE, slashE, castE, Pi.sub_apply, ofReal_sub, sub_smul, Finset.sum_sub_distrib]
    abel
  have e2 (N : ℝ) (q : Fin 4 → ℝ) :
      squareR u N (q - meanR u x) x = sqE q + (N ^ 2 + gapR u x) := by
    rw [squareR, square_sum, sub_add_cancel]
  rw [← integral_sub_right_eq_self (fun q => pairR H u M M' q x) (meanR u x)]
  simp only [pairR, e, e2]
  exact h

/-- **One order of the loop at real line momenta.** -/
theorem ring_real {M M' : ℝ} (hM : 0 < M) (hM' : 0 < M') :
    Integrable (fun q => ringProp H M (fun j => castE (u j)) q -
        ringProp H M' (fun j => castE (u j)) q) ∧
      IntegrableOn (fun x => valueR H u M x - valueR H u M' x) simplex ∧
      ∫ q, (ringProp H M (fun j => castE (u j)) q - ringProp H M' (fun j => castE (u j)) q) =
        (Real.pi : ℂ) ^ 2 * ∫ x in simplex, (valueR H u M x - valueR H u M' x) := by
  have hint := pairR_integrable H u hM hM'
  have hprop (q : Fin 4 → ℝ) : ringProp H M (fun j => castE (u j)) q -
      ringProp H M' (fun j => castE (u j)) q = 6 * ∫ x in simplex, pairR H u M M' q x := by
    obtain ⟨i1, v1⟩ := feynman_one H u hM q
    obtain ⟨i2, v2⟩ := feynman_one H u hM' q
    rw [v1, v2, ← mul_sub, ← integral_sub i1 i2]
    rfl
  have hv : IntegrableOn (fun x => 6 * ∫ q, pairR H u M M' q x) simplex :=
    hint.integral_prod_right.const_mul 6
  have hpi : (Real.pi : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr Real.pi_ne_zero)
  simp only [hprop]
  refine ⟨hint.integral_prod_left.const_mul 6, ?_, ?_⟩
  · have h := (hv.congr_fun (fun x hx => moment_one H u hM hM' hx)
      measurableSet_simplex).const_mul ((Real.pi : ℂ) ^ 2)⁻¹
    refine h.congr (.of_forall fun x => ?_)
    simp only
    rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  · rw [integral_const_mul, integral_integral_swap hint, ← integral_const_mul,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_simplex fun x hx => moment_one H u hM hM' hx

end Order

end QED.FourLoop.InnerLight

end
