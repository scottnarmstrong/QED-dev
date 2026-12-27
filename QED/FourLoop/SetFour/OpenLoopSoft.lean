/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenPhoton
public import QED.FourLoop.SetFour.InnerTriangle
public import QED.FourLoop.SetOneD.ShiftSurface
public import QED.TotalProof.LblEuclidLoopSum
public import QED.TotalProof.LblLoop
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Group IV(c): the light-by-light loop vanishes with every photon momentum

`loopTensor k₁ k₃` is the closed loop with three photons and the derivative in the momentum of the
fourth one at zero. The three photons carry `k₁`, `k₃ - k₁` and `-k₃`. If one of these momenta is
zero, then the loop is zero: `loopTensor_zero_first`, `loopTensor_zero_second`,
`loopTensor_zero_third`.

The loop is a sum of twelve words of five propagators (`loop_words`). A vertex at zero momentum
between two equal propagators is the derivative of this propagator in the loop momentum. The sum
over the four places of this vertex in a word of four propagators is therefore a total derivative,
and its integral is zero (`insertion`). For each of the three momenta the twelve words are a
combination of such sums, after a translation of the loop momentum and, for one of the two
directions of the loop, its reflection.

`loopTensor_sub_swap_one`: only the part antisymmetric in the external photon and the derivative
enters the magnetic moment. For this part four words are enough, `ringFour`.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set Filter Topology
open QED.TotalProof.Lbl QED.ThreeLoopD.SetDTrace
open QED.FourLoop.InnerLight (lineR lineDen lineDen_real lineDen_ne line_ward lineR_shift turnSign
  turnSign_mul trace_turnSign turnSign_gammaE)
open scoped Matrix.Norms.Operator

namespace QED.FourLoop.OpenPhoton

/-! ### One propagator -/

private theorem lineR_eq (q w : E4) :
    lineR 1 q w = ((sqE (q + w) + 1 : ℝ) : ℂ)⁻¹ • numE 1 (castE (q + w)) := by
  have e : castE q + castE w = castE (q + w) := by
    funext μ
    simp [castE]
  rw [lineR, lineDen_real, e, one_pow]

/-- The Euclidean square is at least the square of the largest component. -/
theorem sq_norm_le_sqE (p : E4) : ‖p‖ ^ 2 ≤ sqE p := by
  have h0 : 0 ≤ sqE p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖p‖ ≤ √(sqE p) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun μ => by
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun μ => p μ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ μ))
  calc ‖p‖ ^ 2 ≤ √(sqE p) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = sqE p := Real.sq_sqrt h0

/-- The norm of a slash. -/
theorem norm_slashE_le (v : Fin 4 → ℂ) : ‖slashE v‖ ≤ ‖v‖ * ∑ μ, ‖gammaE μ‖ := by
  rw [slashE, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun μ _ => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v μ) (norm_nonneg _)

theorem norm_castE_le (p : E4) : ‖castE p‖ ≤ ‖p‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ => by
    rw [castE, norm_real]
    exact norm_le_pi_norm p μ

private theorem line_le (w : E4) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q, ‖lineR 1 q w‖ ≤ C * (1 + ‖q‖)⁻¹ := by
  set G : ℝ := ∑ μ, ‖gammaE μ‖ with hG
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨2 * (1 + G) * (1 + ‖w‖), by positivity, fun q => ?_⟩
  set p := q + w with hp
  have hs := sq_norm_le_sqE p
  have hn : ‖numE 1 (castE p)‖ ≤ (1 + G) * (1 + ‖p‖) := by
    have h1 : ‖numE 1 (castE p)‖ ≤ 1 + ‖p‖ * G := by
      rw [numE, ofReal_one, one_smul]
      refine (norm_sub_le _ _).trans (add_le_add norm_one.le ((norm_slashE_le _).trans ?_))
      exact mul_le_mul_of_nonneg_right (norm_castE_le p) hG0
    nlinarith [norm_nonneg p]
  have hd : (0 : ℝ) < sqE p + 1 := by nlinarith [sq_nonneg ‖p‖]
  have hq : 1 + ‖q‖ ≤ (1 + ‖w‖) * (1 + ‖p‖) := by
    have h : ‖q‖ ≤ ‖p‖ + ‖w‖ := by
      have := norm_sub_le p w
      rwa [hp, add_sub_cancel_right] at this
    nlinarith [norm_nonneg p, norm_nonneg w]
  rw [lineR_eq, norm_smul, norm_inv, norm_real, Real.norm_of_nonneg hd.le, ← div_eq_mul_inv,
    inv_mul_eq_div, div_le_div_iff₀ hd (by positivity)]
  have h2 : (1 + ‖p‖) ^ 2 ≤ 2 * (sqE p + 1) := by nlinarith [sq_nonneg (1 - ‖p‖)]
  calc ‖numE 1 (castE p)‖ * (1 + ‖q‖)
      ≤ ((1 + G) * (1 + ‖p‖)) * ((1 + ‖w‖) * (1 + ‖p‖)) :=
        mul_le_mul hn hq (by positivity) (by positivity)
    _ = (1 + G) * (1 + ‖w‖) * (1 + ‖p‖) ^ 2 := by ring
    _ ≤ (1 + G) * (1 + ‖w‖) * (2 * (sqE p + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * (1 + G) * (1 + ‖w‖) * (sqE p + 1) := by ring

private theorem line_cont (w : E4) : Continuous fun q => lineR 1 q w := by
  have h1 : Continuous fun q : E4 => ((sqE (q + w) + 1 : ℝ) : ℂ)⁻¹ := by
    refine Continuous.inv₀ (by unfold sqE; fun_prop) fun q => ?_
    have : 0 ≤ sqE (q + w) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact ofReal_ne_zero.mpr (by positivity)
  have h2 : Continuous fun q : E4 => numE 1 (castE (q + w)) := by
    refine continuous_const.sub ?_
    unfold slashE castE
    refine continuous_finsetSum _ fun μ _ => ?_
    have h : Continuous fun q : E4 => ((q + w) μ : ℂ) := by
      simp only [Pi.add_apply]
      fun_prop
    exact h.smul continuous_const
  simp only [lineR_eq]
  exact h1.smul h2

/-- The unit vector of an axis. -/
private def axis (μ : Fin 4) : E4 := Pi.single μ 1

private theorem line_deriv (μ : Fin 4) (w q : E4) (t : ℝ) (i j : Fin 4) :
    HasDerivAt (fun s : ℝ => lineR 1 (q + s • axis μ) w i j)
      ((-(lineR 1 (q + t • axis μ) w * gammaE μ * lineR 1 (q + t • axis μ) w) : Mat) i j) t := by
  set p := q + t • axis μ with hp
  have key (s : ℝ) : lineR 1 (q + s • axis μ) w - lineR 1 p w =
      ((s - t : ℝ) : ℂ) • -(lineR 1 p w * gammaE μ * lineR 1 (q + s • axis μ) w) := by
    have h := line_ward one_pos p w (w + (s - t) • axis μ) ((s - t) • axis μ) rfl
    have e : p + (s - t) • axis μ = q + s • axis μ := by rw [hp, sub_smul]; abel
    have hs : slashE (castE ((s - t) • axis μ)) = ((s - t : ℝ) : ℂ) • gammaE μ := by
      rw [slashE, Finset.sum_eq_single μ (fun ν _ hν => by simp [castE, axis, hν])
        (fun h => absurd (Finset.mem_univ μ) h)]
      simp [castE, axis]
    rw [lineR_shift, e, hs, mul_smul_comm, smul_mul_assoc] at h
    rw [smul_neg, h, neg_sub]
  rw [hasDerivAt_iff_tendsto_slope]
  have hc : Continuous fun s : ℝ =>
      (-(lineR 1 p w * gammaE μ * lineR 1 (q + s • axis μ) w) : Mat) i j :=
    (continuous_const.mul ((line_cont w).comp (by fun_prop))).neg.matrix_elem i j
  refine ((hc.tendsto t).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : ((s - t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_ne_zero.mpr hs)
  have h := congrFun (congrFun (key s) i) j
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [slope_def_module, h, Complex.real_smul, ofReal_inv, inv_mul_cancel_left₀ hs']

/-- The product rule for matrices, entry by entry. -/
theorem hasDerivAt_entry_mul {A B : ℝ → Mat} {A' B' : Mat} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => B s i j) (B' i j) t) (i j : Fin 4) :
    HasDerivAt (fun s => (A s * B s) i j) ((A' * B t + A t * B') i j) t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ => (hA i l).mul (hB l j)

/-! ### Words of four and five propagators -/

private noncomputable def four (A B C D : Mat) (a b c d q : E4) : ℂ :=
  trace (A * lineR 1 q a * B * lineR 1 q b * C * lineR 1 q c * D * lineR 1 q d)

private noncomputable def five (A B C D E : Mat) (a b c d e q : E4) : ℂ :=
  trace (A * lineR 1 q a * B * lineR 1 q b * C * lineR 1 q c * D * lineR 1 q d * E * lineR 1 q e)

/-- The integral of a word over the loop momentum. -/
private noncomputable def loopJ (A B C D E : Mat) (a b c d e : E4) : ℂ :=
  ∫ q, five A B C D E a b c d e q

/-- The trace is at most four times the norm. -/
theorem norm_trace_le (A : Mat) : ‖trace A‖ ≤ 4 * ‖A‖ := by
  have h (i : Fin 4) : ‖A i i‖ ≤ ‖A‖ := by
    have h1 : ‖A i i‖₊ ≤ ∑ j, ‖A i j‖₊ :=
      Finset.single_le_sum (f := fun j => ‖A i j‖₊) (fun _ _ => zero_le) (Finset.mem_univ i)
    have h2 : ∑ j, ‖A i j‖₊ ≤ ‖A‖₊ := by
      rw [Matrix.linfty_opNNNorm_def]
      exact Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i)
    exact_mod_cast h1.trans h2
  refine (norm_sum_le_of_le _ fun i _ => h i).trans_eq ?_
  simp

private theorem four_cont (A B C D : Mat) (a b c d : E4) : Continuous (four A B C D a b c d) := by
  have h := line_cont
  exact Continuous.matrix_trace (((((((continuous_const.mul (h a)).mul continuous_const).mul
    (h b)).mul continuous_const).mul (h c)).mul continuous_const).mul (h d))

private theorem five_cont (A B C D E : Mat) (a b c d e : E4) :
    Continuous (five A B C D E a b c d e) := by
  have h := line_cont
  exact Continuous.matrix_trace (((((((((continuous_const.mul (h a)).mul continuous_const).mul
    (h b)).mul continuous_const).mul (h c)).mul continuous_const).mul (h d)).mul
    continuous_const).mul (h e))

/-- One more vertex and propagator. -/
private theorem step_le {X : E4 → Mat} {C : ℝ} {n : ℕ} (hC : 0 ≤ C)
    (h : ∀ q, ‖X q‖ ≤ C * (1 + ‖q‖)⁻¹ ^ n) (A : Mat) (a : E4) :
    ∃ C', 0 ≤ C' ∧ ∀ q, ‖X q * A * lineR 1 q a‖ ≤ C' * (1 + ‖q‖)⁻¹ ^ (n + 1) := by
  obtain ⟨D, hD, h1⟩ := line_le a
  refine ⟨C * ‖A‖ * D, by positivity, fun q => ?_⟩
  calc ‖X q * A * lineR 1 q a‖ ≤ ‖X q‖ * ‖A‖ * ‖lineR 1 q a‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (C * (1 + ‖q‖)⁻¹ ^ n) * ‖A‖ * (D * (1 + ‖q‖)⁻¹) := by
        gcongr
        · exact h q
        · exact h1 q
    _ = C * ‖A‖ * D * (1 + ‖q‖)⁻¹ ^ (n + 1) := by ring

private theorem first_le (A : Mat) (a : E4) :
    ∃ C', 0 ≤ C' ∧ ∀ q, ‖A * lineR 1 q a‖ ≤ C' * (1 + ‖q‖)⁻¹ ^ 1 := by
  obtain ⟨D, hD, h1⟩ := line_le a
  refine ⟨‖A‖ * D, by positivity, fun q => (norm_mul_le _ _).trans ?_⟩
  rw [pow_one, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1 q) (norm_nonneg _)

private theorem four_le (A B C D : Mat) (a b c d : E4) :
    ∃ K, 0 ≤ K ∧ ∀ q, ‖four A B C D a b c d q‖ ≤ K * (1 + ‖q‖)⁻¹ ^ 4 := by
  obtain ⟨_, p1, h1⟩ := first_le A a
  obtain ⟨_, p2, h2⟩ := step_le p1 h1 B b
  obtain ⟨_, p3, h3⟩ := step_le p2 h2 C c
  obtain ⟨K, p4, h4⟩ := step_le p3 h3 D d
  refine ⟨4 * K, mul_nonneg (by norm_num) p4, fun q => ?_⟩
  have h := (norm_trace_le _).trans
    (mul_le_mul_of_nonneg_left (h4 q) (by norm_num : (0 : ℝ) ≤ 4))
  rw [← mul_assoc] at h
  exact h

private theorem five_le (A B C D E : Mat) (a b c d e : E4) :
    ∃ K, 0 ≤ K ∧ ∀ q, ‖five A B C D E a b c d e q‖ ≤ K * (1 + ‖q‖)⁻¹ ^ 5 := by
  obtain ⟨_, p1, h1⟩ := first_le A a
  obtain ⟨_, p2, h2⟩ := step_le p1 h1 B b
  obtain ⟨_, p3, h3⟩ := step_le p2 h2 C c
  obtain ⟨_, p4, h4⟩ := step_le p3 h3 D d
  obtain ⟨K, p5, h5⟩ := step_le p4 h4 E e
  refine ⟨4 * K, mul_nonneg (by norm_num) p5, fun q => ?_⟩
  have h := (norm_trace_le _).trans
    (mul_le_mul_of_nonneg_left (h5 q) (by norm_num : (0 : ℝ) ≤ 4))
  rw [← mul_assoc] at h
  exact h

private theorem pow_eq_rpow (q : E4) (n : ℕ) : (1 + ‖q‖)⁻¹ ^ n = (1 + ‖q‖) ^ (-(n : ℝ)) := by
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]

private theorem integrable_pow_five : Integrable fun q : E4 => (1 + ‖q‖)⁻¹ ^ 5 := by
  simp only [pow_eq_rpow]
  exact integrable_one_add_norm (by simp; norm_num)

private theorem five_integrable (A B C D E : Mat) (a b c d e : E4) :
    Integrable (five A B C D E a b c d e) := by
  obtain ⟨K, -, h⟩ := five_le A B C D E a b c d e
  exact (integrable_pow_five.const_mul K).mono' (five_cont ..).aestronglyMeasurable
    (ae_of_all _ h)

/-! ### A total derivative -/

/-- The vertex `μ` in all four places of a word. -/
private noncomputable def slots (μ : Fin 4) (A B C D : Mat) (a b c d q : E4) : ℂ :=
  five A (gammaE μ) B C D a a b c d q + five A B (gammaE μ) C D a b b c d q +
    five A B C (gammaE μ) D a b c c d q + five A B C D (gammaE μ) a b c d d q

private theorem four_deriv (μ : Fin 4) (A B C D : Mat) (a b c d q : E4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => four A B C D a b c d (q + s • axis μ))
      (-slots μ A B C D a b c d (q + t • axis μ)) t := by
  have h (w : E4) := line_deriv μ w q t
  have hA (X : Mat) (i j : Fin 4) : HasDerivAt (fun _ : ℝ => X i j) ((0 : Mat) i j) t :=
    hasDerivAt_const t (X i j)
  have m {A B : ℝ → Mat} {A' B' : Mat} := @hasDerivAt_entry_mul A B A' B' t
  have h1 := m (m (m (m (m (m (m (hA A) (h a)) (hA B)) (h b)) (hA C)) (h c)) (hA D)) (h d)
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => h1 i i).congr_deriv ?_
  change trace _ = _
  simp only [slots, five, ← trace_add, ← trace_neg]
  congr 1
  noncomm_ring

private theorem slots_integral (μ : Fin 4) (A B C D : Mat) (a b c d : E4) :
    ∫ q, slots μ A B C D a b c d q = 0 := by
  set g := slots μ A B C D a b c d with hg
  have hgc : Continuous g := (((five_cont ..).add (five_cont ..)).add (five_cont ..)).add
    (five_cont ..)
  obtain ⟨K, hK, hb⟩ : ∃ K, 0 ≤ K ∧ ∀ q, ‖g q‖ ≤ K * (1 + ‖q‖)⁻¹ ^ 5 := by
    obtain ⟨K1, p1, h1⟩ := five_le A (gammaE μ) B C D a a b c d
    obtain ⟨K2, p2, h2⟩ := five_le A B (gammaE μ) C D a b b c d
    obtain ⟨K3, p3, h3⟩ := five_le A B C (gammaE μ) D a b c c d
    obtain ⟨K4, p4, h4⟩ := five_le A B C D (gammaE μ) a b c d d
    refine ⟨K1 + K2 + K3 + K4, by positivity, fun q => ?_⟩
    simp only [add_mul]
    exact norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (h1 q) (h2 q)) (h3 q)) (h4 q)
  set e := axis μ with he
  have he1 : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun ν => by
    by_cases h : ν = μ
    · subst h; simp [he, axis]
    · simp [he, axis, h]
  -- the double integral over the loop momentum and a translation of length one
  have hI : Integrable (fun p : E4 × ℝ => g (p.1 + p.2 • e))
      (volume.prod (volume.restrict (Ioc 0 1))) := by
    have hj : Integrable (fun p : E4 × ℝ => K * 32 * (1 + ‖p.1‖)⁻¹ ^ 5 * 1)
        (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
      (integrable_pow_five.const_mul (K * 32)).mul_prod (integrable_const (1 : ℝ))
    refine hj.mono' (hgc.comp (by fun_prop)).aestronglyMeasurable ?_
    have hs : ∀ᵐ p : E4 × ℝ ∂(volume.prod (volume.restrict (Ioc (0 : ℝ) 1))), p.2 ∈ Ioc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hs] with p hp
    refine (hb _).trans ?_
    have h1 : ‖p.2 • e‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hp.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hp.2).trans he1
    have h2 : 1 + ‖p.1‖ ≤ 2 * (1 + ‖p.1 + p.2 • e‖) := by
      have h := norm_sub_le (p.1 + p.2 • e) (p.2 • e)
      rw [add_sub_cancel_right] at h
      linarith [norm_nonneg (p.1 + p.2 • e)]
    have h3 : (1 + ‖p.1 + p.2 • e‖)⁻¹ ≤ 2 * (1 + ‖p.1‖)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc K * (1 + ‖p.1 + p.2 • e‖)⁻¹ ^ 5 ≤ K * (2 * (1 + ‖p.1‖)⁻¹) ^ 5 := by gcongr
      _ = _ := by ring
  have hft (q : E4) : ∫ t in Ioc (0 : ℝ) 1, g (q + t • e) =
      four A B C D a b c d q - four A B C D a b c d (q + e) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => four_deriv μ A B C D a b c d q t)
      (((hgc.comp (by fun_prop : Continuous fun t : ℝ => q + t • e)).neg).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le zero_le_one] at h
    simp only [one_smul, zero_smul, add_zero] at h
    rw [← neg_sub, ← h, neg_neg]
  have h1 := hI.integral_prod_left
  simp only [hft] at h1
  obtain ⟨K', -, hb'⟩ := four_le A B C D a b c d
  have h2 := QED.FourLoop.QuenchedLoop.surface (four_cont A B C D a b c d).aestronglyMeasurable
    (C := K') (k := e) (fun x => by
      have h := hb' x
      rw [pow_eq_rpow] at h
      exact_mod_cast h) h1
  have h3 := integral_integral_swap (f := fun (q : E4) (t : ℝ) => g (q + t • e)) hI
  simp only [hft, h2] at h3
  have h4 (t : ℝ) : ∫ q, g (q + t • e) = ∫ q, g q := integral_add_right_eq_self g (t • e)
  simp only [h4] at h3
  simpa using h3.symm

/-- **A vertex at zero momentum in all places of a word gives a total derivative.** -/
private theorem insertion (μ : Fin 4) (A B C D : Mat) (a b c d : E4) :
    loopJ A (gammaE μ) B C D a a b c d + loopJ A B (gammaE μ) C D a b b c d +
      loopJ A B C (gammaE μ) D a b c c d + loopJ A B C D (gammaE μ) a b c d d = 0 := by
  have h := slots_integral μ A B C D a b c d
  have i := five_integrable
  simp only [slots] at h
  rw [integral_add, integral_add, integral_add] at h
  · exact h
  · exact i ..
  · exact i ..
  · exact (i ..).add (i ..)
  · exact i ..
  · exact ((i ..).add (i ..)).add (i ..)
  · exact i ..

/-! ### Changes of the loop momentum -/

private theorem loopJ_norm (A B C D E : Mat) (a b c d e : E4) :
    loopJ A B C D E a b c d e = loopJ A B C D E (a - a) (b - a) (c - a) (d - a) (e - a) := by
  have h (q w : E4) : lineR 1 q w = lineR 1 (q + a) (w - a) := by
    rw [← lineR_shift, sub_add_cancel]
  have h1 (q : E4) : five A B C D E a b c d e q =
      five A B C D E (a - a) (b - a) (c - a) (d - a) (e - a) (q + a) := by
    simp only [five, ← h]
  simp only [loopJ, h1]
  exact integral_add_right_eq_self (five A B C D E (a - a) (b - a) (c - a) (d - a) (e - a)) a

private theorem line_turn (q w : E4) : lineR 1 (-q) (-w) = turnSign (lineR 1 q w) := by
  have e : -q + -w = -(q + w) := by abel
  have h1 : sqE (-(q + w)) = sqE (q + w) := by
    simp only [sqE, Pi.neg_apply, neg_sq]
  have h2 : castE (-(q + w)) = -castE (q + w) := by
    funext μ
    simp [castE]
  have h3 : slashE (-castE (q + w)) = -slashE (castE (q + w)) := by
    simp [slashE, Finset.sum_neg_distrib]
  have h4 (c : ℂ) (A : Mat) : turnSign (c • A) = c • turnSign A := by
    simp [turnSign]
  rw [lineR_eq, lineR_eq, e, h1, h2, h4, QED.FourLoop.InnerLight.turnSign_num]
  simp only [numE, h3, ofReal_one, ofReal_neg, neg_smul, one_smul]
  congr 1
  abel

private theorem loopJ_neg (α β γ δ ε : Fin 4) (a b c d e : E4) :
    loopJ (gammaE α) (gammaE β) (gammaE γ) (gammaE δ) (gammaE ε) a b c d e =
      -loopJ (gammaE α) (gammaE β) (gammaE γ) (gammaE δ) (gammaE ε)
        (a - a) (a - b) (a - c) (a - d) (a - e) := by
  have h1 (q : E4) : five (gammaE α) (gammaE β) (gammaE γ) (gammaE δ) (gammaE ε)
      (-a) (-b) (-c) (-d) (-e) (-q) =
        -five (gammaE α) (gammaE β) (gammaE γ) (gammaE δ) (gammaE ε) a b c d e q := by
    have g (μ : Fin 4) : gammaE μ = -turnSign (gammaE μ) := by rw [turnSign_gammaE, neg_neg]
    unfold five
    rw [← trace_turnSign (_ * lineR 1 q e)]
    simp only [turnSign_mul, line_turn, turnSign_gammaE, ← trace_neg]
    congr 1
    noncomm_ring
  have h2 : loopJ (gammaE α) (gammaE β) (gammaE γ) (gammaE δ) (gammaE ε)
      (-a) (-b) (-c) (-d) (-e) =
        -loopJ (gammaE α) (gammaE β) (gammaE γ) (gammaE δ) (gammaE ε) a b c d e := by
    simp only [loopJ]
    rw [← integral_neg_eq_self, ← integral_neg]
    simp only [h1]
  rw [loopJ_norm] at h2
  simp only [neg_sub_neg] at h2
  rw [h2, neg_neg]

private theorem loopJ_rot (A B C D E : Mat) (a b c d e : E4) :
    loopJ A B C D E a b c d e = loopJ B C D E A b c d e a := by
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have h (X Y : Mat) : trace (X * Y) = trace (Y * X) := trace_mul_comm X Y
  have h1 := h (A * lineR 1 q a)
    (B * lineR 1 q b * C * lineR 1 q c * D * lineR 1 q d * E * lineR 1 q e)
  simp only [← mul_assoc] at h1
  exact h1

/-- The same with the vertex `μ` as the first one of all words. -/
private theorem insertion_first (μ : Fin 4) (A B C D : Mat) (a b c d : E4) :
    loopJ (gammaE μ) B C D A (a - a) (b - a) (c - a) (d - a) (a - a) +
      loopJ (gammaE μ) C D A B (b - b) (c - b) (d - b) (a - b) (b - b) +
      loopJ (gammaE μ) D A B C (c - c) (d - c) (a - c) (b - c) (c - c) +
      loopJ (gammaE μ) A B C D (d - d) (a - d) (b - d) (c - d) (d - d) = 0 := by
  rw [← loopJ_norm, ← loopJ_norm, ← loopJ_norm, ← loopJ_norm, ← insertion μ A B C D a b c d]
  rw [loopJ_rot A (gammaE μ), loopJ_rot A B (gammaE μ), loopJ_rot B (gammaE μ),
    loopJ_rot (gammaE μ) A B C D d a b c d]
  rw [loopJ_rot (gammaE μ) D A B C, loopJ_rot D A B C (gammaE μ), loopJ_rot A B C (gammaE μ) D,
    loopJ_rot B C (gammaE μ) D A, loopJ_rot C (gammaE μ) D A B]

/-! ### The twelve words of the loop -/

/-- A scalar factor of each propagator. -/
theorem loopWord_smul (H S : Fin 5 → Mat) (c : Fin 5 → ℂ) :
    loopWord H (fun i => c i • S i) = (∏ i, c i) * loopWord H S := by
  simp only [loopWord, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul,
    Fin.prod_univ_five]
  ring

private theorem loopRaw_eq (σ : Fin 6) (j : Fin 4) (k₁ k₃ L : E4) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) : loopRaw σ j k₁ k₃ L a u ρ =
      loopWord (loopVertex σ j a u ρ) fun i => lineR 1 L (loopBase k₁ k₃ (loopLine σ j i)) := by
  simp only [lineR_eq]
  rw [loopWord_smul, loopRaw, mul_comm, Finset.prod_inv_distrib, ofReal_prod]
  simp only [add_comm (1 : ℝ)]

section Words
variable (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4)

private theorem raw_0_1 : ∫ L, loopRaw 0 1 k₁ k₃ L a u ρ =
    loopJ (gammaE u) (gammaE (a 2)) (gammaE ρ) (gammaE (a 1)) (gammaE (a 0)) 0 k₃ k₃ k₁ 0 := by
  simp only [loopRaw_eq]
  rfl

private theorem raw_0_2 : ∫ L, loopRaw 0 2 k₁ k₃ L a u ρ =
    loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 1)) (gammaE ρ) (gammaE (a 0)) 0 k₃ k₁ k₁ 0 := by
  simp only [loopRaw_eq]
  rfl

private theorem raw_0_3 : ∫ L, loopRaw 0 3 k₁ k₃ L a u ρ =
    loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 1)) (gammaE (a 0)) (gammaE ρ) 0 k₃ k₁ 0 0 := by
  simp only [loopRaw_eq]
  rfl

private theorem raw_1_2 : ∫ L, loopRaw 1 2 k₁ k₃ L a u ρ =
    loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE ρ) (gammaE (a 0)) k₁ k₃ 0 0 k₁ := by
  simp only [loopRaw_eq]
  rfl

private theorem raw_1_3 : ∫ L, loopRaw 1 3 k₁ k₃ L a u ρ =
    loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE (a 0)) (gammaE ρ) k₁ k₃ 0 k₁ k₁ := by
  simp only [loopRaw_eq]
  rfl

private theorem raw_2_1 : ∫ L, loopRaw 2 1 k₁ k₃ L a u ρ =
    loopJ (gammaE u) (gammaE (a 2)) (gammaE ρ) (gammaE (a 0)) (gammaE (a 1)) k₃ 0 0 k₁ k₃ := by
  simp only [loopRaw_eq]
  rfl

private theorem raw_2_2 : ∫ L, loopRaw 2 2 k₁ k₃ L a u ρ =
    loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE ρ) (gammaE (a 1)) k₃ 0 k₁ k₁ k₃ := by
  simp only [loopRaw_eq]
  rfl

private theorem raw_2_3 : ∫ L, loopRaw 2 3 k₁ k₃ L a u ρ =
    loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE (a 1)) (gammaE ρ) k₃ 0 k₁ k₃ k₃ := by
  simp only [loopRaw_eq]
  rfl

private theorem raw_3_2 : ∫ L, loopRaw 3 2 k₁ k₃ L a u ρ =
    loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 2)) (gammaE ρ) (gammaE (a 1)) k₁ 0 k₃ k₃ k₁ := by
  simp only [loopRaw_eq]
  rfl

private theorem raw_3_3 : ∫ L, loopRaw 3 3 k₁ k₃ L a u ρ =
    loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 2)) (gammaE (a 1)) (gammaE ρ) k₁ 0 k₃ k₁ k₁ := by
  simp only [loopRaw_eq]
  rfl

private theorem raw_4_3 : ∫ L, loopRaw 4 3 k₁ k₃ L a u ρ =
    loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 0)) (gammaE (a 2)) (gammaE ρ) k₃ k₁ 0 k₃ k₃ := by
  simp only [loopRaw_eq]
  rfl

private theorem raw_5_3 : ∫ L, loopRaw 5 3 k₁ k₃ L a u ρ =
    loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 1)) (gammaE (a 2)) (gammaE ρ) 0 k₁ k₃ 0 0 := by
  simp only [loopRaw_eq]
  rfl

/-- The loop as a sum of twelve words. -/
private theorem loop_words : (Real.pi : ℂ) ^ 2 * loopTensor k₁ k₃ a u ρ =
      loopJ (gammaE u) (gammaE (a 2)) (gammaE ρ) (gammaE (a 1)) (gammaE (a 0)) 0 k₃ k₃ k₁ 0 +
      loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 1)) (gammaE ρ) (gammaE (a 0)) 0 k₃ k₁ k₁ 0 +
      loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 1)) (gammaE (a 0)) (gammaE ρ) 0 k₃ k₁ 0 0 -
      loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE ρ) (gammaE (a 0)) k₁ k₃ 0 0 k₁ -
      loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE (a 0)) (gammaE ρ) k₁ k₃ 0 k₁ k₁ -
      loopJ (gammaE u) (gammaE (a 2)) (gammaE ρ) (gammaE (a 0)) (gammaE (a 1)) k₃ 0 0 k₁ k₃ -
      loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE ρ) (gammaE (a 1)) k₃ 0 k₁ k₁ k₃ -
      loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE (a 1)) (gammaE ρ) k₃ 0 k₁ k₃ k₃ +
      loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 2)) (gammaE ρ) (gammaE (a 1)) k₁ 0 k₃ k₃ k₁ +
      loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 2)) (gammaE (a 1)) (gammaE ρ) k₁ 0 k₃ k₁ k₁ +
      loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 0)) (gammaE (a 2)) (gammaE ρ) k₃ k₁ 0 k₃ k₃ -
      loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 1)) (gammaE (a 2)) (gammaE ρ) 0 k₁ k₃ 0 0 := by
  have h (σ : Fin 6) (j : Fin 4) : (Real.pi : ℂ) ^ 2 * (∫ x in (0 : ℝ)..1,
      ∫ y in (0 : ℝ)..(1 - x), loopTerm σ j k₁ k₃ x y a u ρ) = ∫ L, loopRaw σ j k₁ k₃ L a u ρ :=
    (partLoop σ j k₁ k₃ a u ρ).2.symm
  rw [lbl_loopTensor_eq]
  simp only [Fin.sum_univ_six, sdTraceRouteSign, sdTraceActiveSlots, Matrix.cons_val,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mul_add, add_zero, one_mul,
    neg_one_mul, mul_neg, h,
    raw_0_1, raw_0_2, raw_0_3, raw_1_2, raw_1_3, raw_2_1, raw_2_2,
    raw_2_3, raw_3_2, raw_3_3, raw_4_3, raw_5_3]
  ring

end Words

/-! ### The three photon momenta -/

/-- **The loop vanishes with the momentum of the first photon.** -/
theorem loopTensor_zero_first (k : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    loopTensor 0 k a u ρ = 0 := by
  have h0 : loopJ (gammaE u) (gammaE (a 2)) (gammaE ρ) (gammaE (a 1)) (gammaE (a 0))
        0 k k 0 0 =
      -loopJ (gammaE u) (gammaE (a 2)) (gammaE ρ) (gammaE (a 1)) (gammaE (a 0))
        0 (-k) (-k) 0 0 := by
    simpa using loopJ_neg u (a 2) ρ (a 1) (a 0)
      0 k k 0 0
  have h1 : loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 1)) (gammaE ρ) (gammaE (a 0))
        0 k 0 0 0 =
      -loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 1)) (gammaE ρ) (gammaE (a 0))
        0 (-k) 0 0 0 := by
    simpa using loopJ_neg u (a 2) (a 1) ρ (a 0)
      0 k 0 0 0
  have h2 : loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 1)) (gammaE (a 0)) (gammaE ρ)
        0 k 0 0 0 =
      -loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 1)) (gammaE (a 0)) (gammaE ρ)
        0 (-k) 0 0 0 := by
    simpa using loopJ_neg u (a 2) (a 1) (a 0) ρ
      0 k 0 0 0
  have h3 : loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE ρ) (gammaE (a 0))
        0 k 0 0 0 =
      loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE ρ) (gammaE (a 0))
        0 k 0 0 0 := by
    simp
  have h4 : loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE (a 0)) (gammaE ρ)
        0 k 0 0 0 =
      loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE (a 0)) (gammaE ρ)
        0 k 0 0 0 := by
    simp
  have h5 : loopJ (gammaE u) (gammaE (a 2)) (gammaE ρ) (gammaE (a 0)) (gammaE (a 1))
        k 0 0 0 k =
      loopJ (gammaE u) (gammaE (a 2)) (gammaE ρ) (gammaE (a 0)) (gammaE (a 1))
        0 (-k) (-k) (-k) 0 := by
    simpa using loopJ_norm (gammaE u) (gammaE (a 2)) (gammaE ρ) (gammaE (a 0)) (gammaE (a 1))
      k 0 0 0 k
  have h6 : loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE ρ) (gammaE (a 1))
        k 0 0 0 k =
      loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE ρ) (gammaE (a 1))
        0 (-k) (-k) (-k) 0 := by
    simpa using loopJ_norm (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE ρ) (gammaE (a 1))
      k 0 0 0 k
  have h7 : loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE (a 1)) (gammaE ρ)
        k 0 0 k k =
      loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE (a 1)) (gammaE ρ)
        0 (-k) (-k) 0 0 := by
    simpa using loopJ_norm (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE (a 1)) (gammaE ρ)
      k 0 0 k k
  have h8 : loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 2)) (gammaE ρ) (gammaE (a 1))
        0 0 k k 0 =
      -loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 2)) (gammaE ρ) (gammaE (a 1))
        0 0 (-k) (-k) 0 := by
    simpa using loopJ_neg u (a 0) (a 2) ρ (a 1)
      0 0 k k 0
  have h9 : loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 2)) (gammaE (a 1)) (gammaE ρ)
        0 0 k 0 0 =
      -loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 2)) (gammaE (a 1)) (gammaE ρ)
        0 0 (-k) 0 0 := by
    simpa using loopJ_neg u (a 0) (a 2) (a 1) ρ
      0 0 k 0 0
  have h10 : loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 0)) (gammaE (a 2)) (gammaE ρ)
        k 0 0 k k =
      -loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 0)) (gammaE (a 2)) (gammaE ρ)
        0 k k 0 0 := by
    simpa using loopJ_neg u (a 1) (a 0) (a 2) ρ
      k 0 0 k k
  have h11 : loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 1)) (gammaE (a 2)) (gammaE ρ)
        0 0 k 0 0 =
      loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 1)) (gammaE (a 2)) (gammaE ρ)
        0 0 k 0 0 := by
    simp
  have g0 := insertion (a 0) (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE ρ)
    0 k 0 0
  have g1 := insertion (a 0) (gammaE u) (gammaE (a 2)) (gammaE (a 1)) (gammaE ρ)
    0 (-k) 0 0
  have g2 := insertion (a 0) (gammaE u) (gammaE (a 2)) (gammaE ρ) (gammaE (a 1))
    0 (-k) (-k) 0
  have h := loop_words 0 k a u ρ
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] at h
  have h' : (Real.pi : ℂ) ^ 2 * loopTensor 0 k a u ρ = 0 := by
    linear_combination h - g0 - g1 - g2
  exact (mul_eq_zero.1 h').resolve_left (pow_ne_zero 2 (ofReal_ne_zero.mpr Real.pi_ne_zero))

/-- **The loop vanishes with the momentum of the second photon.** -/
theorem loopTensor_zero_second (k : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    loopTensor k k a u ρ = 0 := by
  have h0 : loopJ (gammaE u) (gammaE (a 2)) (gammaE ρ) (gammaE (a 1)) (gammaE (a 0))
        0 k k k 0 =
      -loopJ (gammaE u) (gammaE (a 2)) (gammaE ρ) (gammaE (a 1)) (gammaE (a 0))
        0 (-k) (-k) (-k) 0 := by
    simpa using loopJ_neg u (a 2) ρ (a 1) (a 0)
      0 k k k 0
  have h1 : loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 1)) (gammaE ρ) (gammaE (a 0))
        0 k k k 0 =
      -loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 1)) (gammaE ρ) (gammaE (a 0))
        0 (-k) (-k) (-k) 0 := by
    simpa using loopJ_neg u (a 2) (a 1) ρ (a 0)
      0 k k k 0
  have h2 : loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 1)) (gammaE (a 0)) (gammaE ρ)
        0 k k 0 0 =
      -loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 1)) (gammaE (a 0)) (gammaE ρ)
        0 (-k) (-k) 0 0 := by
    simpa using loopJ_neg u (a 2) (a 1) (a 0) ρ
      0 k k 0 0
  have h3 : loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE ρ) (gammaE (a 0))
        k k 0 0 k =
      loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE ρ) (gammaE (a 0))
        0 0 (-k) (-k) 0 := by
    simpa using loopJ_norm (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE ρ) (gammaE (a 0))
      k k 0 0 k
  have h4 : loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE (a 0)) (gammaE ρ)
        k k 0 k k =
      loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE (a 0)) (gammaE ρ)
        0 0 (-k) 0 0 := by
    simpa using loopJ_norm (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE (a 0)) (gammaE ρ)
      k k 0 k k
  have h5 : loopJ (gammaE u) (gammaE (a 2)) (gammaE ρ) (gammaE (a 0)) (gammaE (a 1))
        k 0 0 k k =
      loopJ (gammaE u) (gammaE (a 2)) (gammaE ρ) (gammaE (a 0)) (gammaE (a 1))
        0 (-k) (-k) 0 0 := by
    simpa using loopJ_norm (gammaE u) (gammaE (a 2)) (gammaE ρ) (gammaE (a 0)) (gammaE (a 1))
      k 0 0 k k
  have h6 : loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE ρ) (gammaE (a 1))
        k 0 k k k =
      loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE ρ) (gammaE (a 1))
        0 (-k) 0 0 0 := by
    simpa using loopJ_norm (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE ρ) (gammaE (a 1))
      k 0 k k k
  have h7 : loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE (a 1)) (gammaE ρ)
        k 0 k k k =
      loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE (a 1)) (gammaE ρ)
        0 (-k) 0 0 0 := by
    simpa using loopJ_norm (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE (a 1)) (gammaE ρ)
      k 0 k k k
  have h8 : loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 2)) (gammaE ρ) (gammaE (a 1))
        k 0 k k k =
      -loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 2)) (gammaE ρ) (gammaE (a 1))
        0 k 0 0 0 := by
    simpa using loopJ_neg u (a 0) (a 2) ρ (a 1)
      k 0 k k k
  have h9 : loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 2)) (gammaE (a 1)) (gammaE ρ)
        k 0 k k k =
      -loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 2)) (gammaE (a 1)) (gammaE ρ)
        0 k 0 0 0 := by
    simpa using loopJ_neg u (a 0) (a 2) (a 1) ρ
      k 0 k k k
  have h10 : loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 0)) (gammaE (a 2)) (gammaE ρ)
        k k 0 k k =
      -loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 0)) (gammaE (a 2)) (gammaE ρ)
        0 0 k 0 0 := by
    simpa using loopJ_neg u (a 1) (a 0) (a 2) ρ
      k k 0 k k
  have h11 : loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 1)) (gammaE (a 2)) (gammaE ρ)
        0 k k 0 0 =
      loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 1)) (gammaE (a 2)) (gammaE ρ)
        0 k k 0 0 := by
    simp
  have g0 := insertion (a 1) (gammaE u) (gammaE (a 0)) (gammaE (a 2)) (gammaE ρ)
    0 k 0 0
  have g1 := insertion (a 1) (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE ρ)
    0 (-k) 0 0
  have g2 := insertion (a 1) (gammaE u) (gammaE (a 2)) (gammaE ρ) (gammaE (a 0))
    0 (-k) (-k) 0
  have h := loop_words k k a u ρ
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] at h
  have h' : (Real.pi : ℂ) ^ 2 * loopTensor k k a u ρ = 0 := by
    linear_combination h - g0 - g1 - g2
  exact (mul_eq_zero.1 h').resolve_left (pow_ne_zero 2 (ofReal_ne_zero.mpr Real.pi_ne_zero))

/-- **The loop vanishes with the momentum of the third photon.** -/
theorem loopTensor_zero_third (k : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    loopTensor k 0 a u ρ = 0 := by
  have h0 : loopJ (gammaE u) (gammaE (a 2)) (gammaE ρ) (gammaE (a 1)) (gammaE (a 0))
        0 0 0 k 0 =
      -loopJ (gammaE u) (gammaE (a 2)) (gammaE ρ) (gammaE (a 1)) (gammaE (a 0))
        0 0 0 (-k) 0 := by
    simpa using loopJ_neg u (a 2) ρ (a 1) (a 0)
      0 0 0 k 0
  have h1 : loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 1)) (gammaE ρ) (gammaE (a 0))
        0 0 k k 0 =
      -loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 1)) (gammaE ρ) (gammaE (a 0))
        0 0 (-k) (-k) 0 := by
    simpa using loopJ_neg u (a 2) (a 1) ρ (a 0)
      0 0 k k 0
  have h2 : loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 1)) (gammaE (a 0)) (gammaE ρ)
        0 0 k 0 0 =
      -loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 1)) (gammaE (a 0)) (gammaE ρ)
        0 0 (-k) 0 0 := by
    simpa using loopJ_neg u (a 2) (a 1) (a 0) ρ
      0 0 k 0 0
  have h3 : loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE ρ) (gammaE (a 0))
        k 0 0 0 k =
      loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE ρ) (gammaE (a 0))
        0 (-k) (-k) (-k) 0 := by
    simpa using loopJ_norm (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE ρ) (gammaE (a 0))
      k 0 0 0 k
  have h4 : loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE (a 0)) (gammaE ρ)
        k 0 0 k k =
      loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE (a 0)) (gammaE ρ)
        0 (-k) (-k) 0 0 := by
    simpa using loopJ_norm (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE (a 0)) (gammaE ρ)
      k 0 0 k k
  have h5 : loopJ (gammaE u) (gammaE (a 2)) (gammaE ρ) (gammaE (a 0)) (gammaE (a 1))
        0 0 0 k 0 =
      loopJ (gammaE u) (gammaE (a 2)) (gammaE ρ) (gammaE (a 0)) (gammaE (a 1))
        0 0 0 k 0 := by
    simp
  have h6 : loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE ρ) (gammaE (a 1))
        0 0 k k 0 =
      loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE ρ) (gammaE (a 1))
        0 0 k k 0 := by
    simp
  have h7 : loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE (a 1)) (gammaE ρ)
        0 0 k 0 0 =
      loopJ (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE (a 1)) (gammaE ρ)
        0 0 k 0 0 := by
    simp
  have h8 : loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 2)) (gammaE ρ) (gammaE (a 1))
        k 0 0 0 k =
      -loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 2)) (gammaE ρ) (gammaE (a 1))
        0 k k k 0 := by
    simpa using loopJ_neg u (a 0) (a 2) ρ (a 1)
      k 0 0 0 k
  have h9 : loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 2)) (gammaE (a 1)) (gammaE ρ)
        k 0 0 k k =
      -loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 2)) (gammaE (a 1)) (gammaE ρ)
        0 k k 0 0 := by
    simpa using loopJ_neg u (a 0) (a 2) (a 1) ρ
      k 0 0 k k
  have h10 : loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 0)) (gammaE (a 2)) (gammaE ρ)
        0 k 0 0 0 =
      -loopJ (gammaE u) (gammaE (a 1)) (gammaE (a 0)) (gammaE (a 2)) (gammaE ρ)
        0 (-k) 0 0 0 := by
    simpa using loopJ_neg u (a 1) (a 0) (a 2) ρ
      0 k 0 0 0
  have h11 : loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 1)) (gammaE (a 2)) (gammaE ρ)
        0 k 0 0 0 =
      loopJ (gammaE u) (gammaE (a 0)) (gammaE (a 1)) (gammaE (a 2)) (gammaE ρ)
        0 k 0 0 0 := by
    simp
  have g0 := insertion ρ (gammaE u) (gammaE (a 0)) (gammaE (a 1)) (gammaE (a 2))
    0 k 0 0
  have g1 := insertion ρ (gammaE u) (gammaE (a 2)) (gammaE (a 1)) (gammaE (a 0))
    0 0 (-k) 0
  have g2 := insertion (a 2) (gammaE u) (gammaE (a 0)) (gammaE (a 1)) (gammaE ρ)
    0 k 0 0
  have g3 := insertion (a 2) (gammaE u) (gammaE (a 0)) (gammaE ρ) (gammaE (a 1))
    0 k k 0
  have g4 := insertion (a 2) (gammaE u) (gammaE (a 1)) (gammaE (a 0)) (gammaE ρ)
    0 (-k) 0 0
  have g5 := insertion_first u (gammaE (a 2)) (gammaE (a 1)) (gammaE (a 0)) (gammaE ρ)
    0 (-k) 0 0
  have g6 := insertion_first u (gammaE (a 2)) (gammaE ρ) (gammaE (a 0)) (gammaE (a 1))
    0 0 k 0
  simp only [sub_self, sub_zero, zero_sub, sub_neg_eq_add, zero_add] at g5 g6
  have h := loop_words k 0 a u ρ
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] at h
  have h' : (Real.pi : ℂ) ^ 2 * loopTensor k 0 a u ρ = 0 := by
    linear_combination h + g0 - g1 - g2 - g3 - g4 + g5 - g6
  exact (mul_eq_zero.1 h').resolve_left (pow_ne_zero 2 (ofReal_ne_zero.mpr Real.pi_ne_zero))

/-! ### The part antisymmetric in the external photon and the derivative -/

/-- A matrix that commutes with `γ₀, γ₂` and anticommutes with `γ₁, γ₃`. -/
private noncomputable def turnP : Mat :=
  !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

private theorem turnP_mul_self : turnP * turnP = -1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [turnP, Matrix.mul_apply, Fin.sum_univ_four]

/-- Matrices that are fixed by the map which reverses products. -/
private def Fixed (X : Mat) : Prop := turnP * Xᵀ = X * turnP

private theorem fixed_gammaE (μ : Fin 4) : Fixed (gammaE μ) := by
  unfold Fixed
  ext a b
  simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases a <;> fin_cases b <;> simp [turnP, gammaE, Dirac.gamma]

private theorem fixed_lineR (q w : E4) : Fixed (lineR 1 q w) := by
  have h (μ : Fin 4) : turnP * (gammaE μ)ᵀ = gammaE μ * turnP := fixed_gammaE μ
  simp only [Fixed, lineR, numE, slashE, transpose_smul, transpose_sub, transpose_one,
    transpose_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Finset.mul_sum, Finset.sum_mul, h, Matrix.mul_one, Matrix.one_mul]

/-- The trace of a product of ten fixed matrices, read backwards. -/
private theorem five_rev {A B C D E : Mat} (hA : Fixed A) (hB : Fixed B) (hC : Fixed C)
    (hD : Fixed D) (hE : Fixed E) (a b c d e q : E4) :
    five A B C D E a b c d e q = five A E D C B e d c b a q := by
  -- the matrix moves through a reversed product
  have step {X Y Z : Mat} (h : turnP * Xᵀ = Y * turnP) (hZ : Fixed Z) :
      turnP * (X * Z)ᵀ = Z * Y * turnP := by
    rw [transpose_mul, ← Matrix.mul_assoc, hZ, Matrix.mul_assoc, h, Matrix.mul_assoc]
  have l := fixed_lineR q
  have h := step (step (step (step (step (step (step (step (step hA (l a)) hB) (l b)) hC) (l c)) hD)
    (l d)) hE) (l e)
  have t (X Y : Mat) (h : turnP * Xᵀ = Y * turnP) : trace X = trace Y := by
    have h1 : trace (turnP * Xᵀ * turnP) = trace (Y * turnP * turnP) := by rw [h]
    rw [trace_mul_comm, ← Matrix.mul_assoc, turnP_mul_self, Matrix.mul_assoc Y, turnP_mul_self,
      Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one, trace_neg, trace_neg,
      trace_transpose] at h1
    exact neg_injective h1
  rw [five, t _ _ h, five]
  have h2 := trace_mul_comm (lineR 1 q e * (E * (lineR 1 q d * (D * (lineR 1 q c * (C *
    (lineR 1 q b * (B * lineR 1 q a)))))))) A
  simpa only [Matrix.mul_assoc] using h2

private theorem loopJ_rev (α β γ δ ε : Fin 4) (a b c d e : E4) :
    loopJ (gammaE α) (gammaE β) (gammaE γ) (gammaE δ) (gammaE ε) a b c d e =
      loopJ (gammaE α) (gammaE ε) (gammaE δ) (gammaE γ) (gammaE β) e d c b a :=
  integral_congr_ae (ae_of_all _ fun q => five_rev (fixed_gammaE α) (fixed_gammaE β)
    (fixed_gammaE γ) (fixed_gammaE δ) (fixed_gammaE ε) a b c d e q)

/-- The word of five vertices and five propagators of the loop. -/
noncomputable def ringFive (i : Fin 5 → Fin 4) (w : Fin 5 → E4) (q : E4) : ℂ :=
  trace (gammaE (i 0) * lineR 1 q (w 0) * gammaE (i 1) * lineR 1 q (w 1) * gammaE (i 2) *
    lineR 1 q (w 2) * gammaE (i 3) * lineR 1 q (w 3) * gammaE (i 4) * lineR 1 q (w 4))

/-- Four words of the loop with the external photon `u` and the derivative `ρ`. -/
noncomputable def ringFour (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) (q : E4) : ℂ :=
  ringFive ![a 0, a 1, a 2, u, ρ] ![k₁, k₃, 0, 0, 0] q -
    ringFive ![a 0, ρ, u, a 1, a 2] ![k₁, k₁, k₁, k₃, 0] q -
    ringFive ![a 0, a 1, ρ, u, a 2] ![k₁, k₃, k₃, k₃, 0] q -
    ringFive ![a 0, ρ, a 1, u, a 2] ![k₁, k₁, k₃, k₃, 0] q

theorem integrable_ringFive (i : Fin 5 → Fin 4) (w : Fin 5 → E4) : Integrable (ringFive i w) :=
  five_integrable _ _ _ _ _ _ _ _ _ _

theorem integrable_ringFour (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Integrable (ringFour k₁ k₃ a u ρ) :=
  (((integrable_ringFive _ _).sub (integrable_ringFive _ _)).sub (integrable_ringFive _ _)).sub
    (integrable_ringFive _ _)

theorem ringFive_neg (i : Fin 5 → Fin 4) (w : Fin 5 → E4) (q : E4) :
    ringFive i (-w) (-q) = -ringFive i w q := by
  have g (μ : Fin 4) : gammaE μ = -turnSign (gammaE μ) := by rw [turnSign_gammaE, neg_neg]
  unfold ringFive
  rw [← trace_turnSign (_ * lineR 1 q (w 4))]
  simp only [Pi.neg_apply (f := w), turnSign_mul, line_turn, turnSign_gammaE, ← trace_neg]
  congr 1
  noncomm_ring

/-- The four words are odd in the momenta. -/
theorem ringFour_neg (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) (q : E4) :
    ringFour (-k₁) (-k₃) a u ρ (-q) = -ringFour k₁ k₃ a u ρ q := by
  have e (a b c d e : E4) : ![-a, -b, -c, -d, -e] = -![a, b, c, d, e] := by simp
  have z : (0 : E4) = -0 := neg_zero.symm
  rw [ringFour, z, e, e, e, e, ringFive_neg, ringFive_neg, ringFive_neg, ringFive_neg, ringFour]
  ring

private theorem integral_ringFour (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    ∫ q, ringFour k₁ k₃ a u ρ q =
      loopJ (gammaE (a 0)) (gammaE (a 1)) (gammaE (a 2)) (gammaE u) (gammaE ρ) k₁ k₃ 0 0 0 -
      loopJ (gammaE (a 0)) (gammaE ρ) (gammaE u) (gammaE (a 1)) (gammaE (a 2)) k₁ k₁ k₁ k₃ 0 -
      loopJ (gammaE (a 0)) (gammaE (a 1)) (gammaE ρ) (gammaE u) (gammaE (a 2)) k₁ k₃ k₃ k₃ 0 -
      loopJ (gammaE (a 0)) (gammaE ρ) (gammaE (a 1)) (gammaE u) (gammaE (a 2)) k₁ k₁ k₃ k₃ 0 := by
  have i := integrable_ringFive
  have h2 := (i ![a 0, a 1, a 2, u, ρ] ![k₁, k₃, 0, 0, 0]).sub
    (i ![a 0, ρ, u, a 1, a 2] ![k₁, k₁, k₁, k₃, 0])
  have h3 := h2.sub (i ![a 0, a 1, ρ, u, a 2] ![k₁, k₃, k₃, k₃, 0])
  simp only [Pi.sub_def] at h2 h3
  simp only [ringFour]
  rw [integral_sub h3 (i _ _), integral_sub h2 (i _ _), integral_sub (i _ _) (i _ _)]
  rfl

/-- **The part of the loop that is antisymmetric in `u, ρ`** is twice that of four words. The other
words are the same read backwards, or differ by total derivatives. -/
theorem loopTensor_sub_swap_one (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    (Real.pi : ℂ) ^ 2 * (loopTensor k₁ k₃ a u ρ - loopTensor k₁ k₃ a ρ u) =
      2 * ∫ q, (ringFour k₁ k₃ a u ρ q - ringFour k₁ k₃ a ρ u q) := by
  rw [integral_sub (integrable_ringFour ..) (integrable_ringFour ..), integral_ringFour,
    integral_ringFour, mul_sub, loop_words, loop_words]
  -- the words of the other direction
  have r (u ρ : Fin 4) := loopJ_rev u (a 2) ρ (a 1) (a 0) 0 k₃ k₃ k₁ 0
  have r' (u ρ : Fin 4) := loopJ_rev u (a 2) (a 1) ρ (a 0) 0 k₃ k₁ k₁ 0
  have r'' (u ρ : Fin 4) := loopJ_rev u (a 2) (a 1) (a 0) ρ 0 k₃ k₁ 0 0
  have s (u ρ : Fin 4) := loopJ_rev u (a 0) (a 2) ρ (a 1) k₁ 0 k₃ k₃ k₁
  have s' (u ρ : Fin 4) := loopJ_rev u (a 0) (a 2) (a 1) ρ k₁ 0 k₃ k₁ k₁
  have t (u ρ : Fin 4) := loopJ_rev u (a 1) (a 0) (a 2) ρ k₃ k₁ 0 k₃ k₃
  rw [r u ρ, r ρ u, r' u ρ, r' ρ u, r'' u ρ, r'' ρ u, s u ρ, s ρ u, s' u ρ, s' ρ u, t u ρ, t ρ u]
  -- total derivatives
  have d (u ρ : Fin 4) := insertion ρ (gammaE u) (gammaE (a 0)) (gammaE (a 1)) (gammaE (a 2))
    0 k₁ k₃ 0
  have d' (u ρ : Fin 4) := insertion ρ (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE (a 0))
    k₁ k₃ 0 k₁
  have d'' (u ρ : Fin 4) := insertion ρ (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE (a 1))
    k₃ 0 k₁ k₃
  -- the four words from other starting places
  have two {A B C D E : Mat} {a b c d e : E4} :
      loopJ A B C D E a b c d e = loopJ C D E A B c d e a b := by rw [loopJ_rot, loopJ_rot]
  have three {A B C D E : Mat} {a b c d e : E4} :
      loopJ A B C D E a b c d e = loopJ D E A B C d e a b c := by rw [two, loopJ_rot]
  have four {A B C D E : Mat} {a b c d e : E4} :
      loopJ A B C D E a b c d e = loopJ E A B C D e a b c d := by rw [three, loopJ_rot]
  have e1 (u ρ : Fin 4) : loopJ (gammaE (a 0)) (gammaE (a 1)) (gammaE (a 2)) (gammaE u) (gammaE ρ)
      k₁ k₃ 0 0 0 = loopJ (gammaE u) (gammaE ρ) (gammaE (a 0)) (gammaE (a 1)) (gammaE (a 2))
        0 0 k₁ k₃ 0 := three
  have e1' (u ρ : Fin 4) : loopJ (gammaE (a 0)) (gammaE (a 1)) (gammaE (a 2)) (gammaE u) (gammaE ρ)
      k₁ k₃ 0 0 0 = loopJ (gammaE ρ) (gammaE (a 0)) (gammaE (a 1)) (gammaE (a 2)) (gammaE u)
        0 k₁ k₃ 0 0 := four
  have e2 (u ρ : Fin 4) : loopJ (gammaE (a 0)) (gammaE ρ) (gammaE u) (gammaE (a 1)) (gammaE (a 2))
      k₁ k₁ k₁ k₃ 0 = loopJ (gammaE ρ) (gammaE u) (gammaE (a 1)) (gammaE (a 2)) (gammaE (a 0))
        k₁ k₁ k₃ 0 k₁ := loopJ_rot ..
  have e3 (u ρ : Fin 4) : loopJ (gammaE (a 0)) (gammaE (a 1)) (gammaE ρ) (gammaE u) (gammaE (a 2))
      k₁ k₃ k₃ k₃ 0 = loopJ (gammaE ρ) (gammaE u) (gammaE (a 2)) (gammaE (a 0)) (gammaE (a 1))
        k₃ k₃ 0 k₁ k₃ := two
  have e4 (u ρ : Fin 4) : loopJ (gammaE (a 0)) (gammaE ρ) (gammaE (a 1)) (gammaE u) (gammaE (a 2))
      k₁ k₁ k₃ k₃ 0 = loopJ (gammaE ρ) (gammaE (a 1)) (gammaE u) (gammaE (a 2)) (gammaE (a 0))
        k₁ k₃ k₃ 0 k₁ := loopJ_rot ..
  have x1 := (e1 u ρ).symm.trans (e1' u ρ)
  have x2 := (e1 ρ u).symm.trans (e1' ρ u)
  rw [e1 u ρ, e1 ρ u, e2, e2, e3, e3, e4, e4]
  linear_combination d u ρ - d ρ u - d' u ρ + d' ρ u - d'' u ρ + d'' ρ u - 2 * x1 + 2 * x2

end QED.FourLoop.OpenPhoton

end
