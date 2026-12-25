/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblEuclid
import QED.ChainProof.SetDModelPositiveWick
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Algebra.Order.Star.Real

/-!
# Euclidean moments of a word of five propagators

For `D > 0` and arbitrary matrices `H, c` the integral over `L ∈ ℝ⁴` of
`tr (H₀ (c₀ - L̸) ⋯ H₄ (c₄ - L̸)) / (L² + D)⁵` converges absolutely, and `24` times its value is
`π² (2 N₀ / D³ + N₂ / (2 D²) + N₄ / (4 D))` (`lblLoop_word`), with the contractions `loopNum₀`,
`loopNum₂`, `loopNum₄`. The odd part vanishes by reflection. The tensor moments of degree two and
four come from the Stein recursion for the Wick functional.

`LblGrowth n φ` says that `φ` is continuous and `O((1 + ‖L‖)ⁿ)`. It gives the absolute convergence.
-/

public section

open MeasureTheory Matrix Complex
open QED.Integration.LoopWick QED.ChainProof.SetDModel

namespace QED.TotalProof.Lbl

/-! ### Polynomial growth -/

/-- Continuous with growth of order `n`. -/
@[expose] def LblGrowth (n : ℕ) (φ : (Fin 4 → ℝ) → ℂ) : Prop :=
  Continuous φ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ L, ‖φ L‖ ≤ C * (1 + ‖L‖) ^ n

theorem LblGrowth.const (c : ℂ) : LblGrowth 0 (fun _ => c) :=
  ⟨continuous_const, ‖c‖, norm_nonneg _, fun L => by simp⟩

theorem LblGrowth.mono {n m : ℕ} {φ : (Fin 4 → ℝ) → ℂ} (h : LblGrowth n φ) (hnm : n ≤ m) :
    LblGrowth m φ := by
  obtain ⟨hc, C, hC, hb⟩ := h
  exact ⟨hc, C, hC, fun L => (hb L).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [norm_nonneg L]) hnm) hC)⟩

theorem LblGrowth.mul {n m : ℕ} {φ ψ : (Fin 4 → ℝ) → ℂ} (h : LblGrowth n φ)
    (h' : LblGrowth m ψ) : LblGrowth (n + m) (fun L => φ L * ψ L) := by
  obtain ⟨hc, C, hC, hb⟩ := h
  obtain ⟨hc', C', hC', hb'⟩ := h'
  refine ⟨hc.mul hc', C * C', mul_nonneg hC hC', fun L => ?_⟩
  rw [norm_mul, pow_add]
  calc ‖φ L‖ * ‖ψ L‖ ≤ (C * (1 + ‖L‖) ^ n) * (C' * (1 + ‖L‖) ^ m) :=
        mul_le_mul (hb L) (hb' L) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem LblGrowth.sum {ι : Type*} (s : Finset ι) {n : ℕ} {φ : ι → (Fin 4 → ℝ) → ℂ}
    (h : ∀ i, LblGrowth n (φ i)) : LblGrowth n (fun L => ∑ i ∈ s, φ i L) := by
  choose hc C hC hb using h
  refine ⟨continuous_finsetSum _ fun i _ => hc i, ∑ i ∈ s, C i,
    Finset.sum_nonneg fun i _ => hC i, fun L => ?_⟩
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb i L)

theorem LblGrowth.sub {n : ℕ} {φ ψ : (Fin 4 → ℝ) → ℂ} (h : LblGrowth n φ)
    (h' : LblGrowth n ψ) : LblGrowth n (fun L => φ L - ψ L) := by
  obtain ⟨hc, C, hC, hb⟩ := h
  obtain ⟨hc', C', hC', hb'⟩ := h'
  refine ⟨hc.sub hc', C + C', add_nonneg hC hC', fun L => ?_⟩
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb L) (hb' L))

theorem lblGrowth_coord (μ : Fin 4) : LblGrowth 1 (fun L => (L μ : ℂ)) :=
  ⟨by fun_prop, 1, zero_le_one, fun L => by
    rw [norm_real, pow_one, one_mul]
    linarith [norm_le_pi_norm L μ]⟩

private theorem growth_matrix_mul {n m : ℕ} {A B : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ}
    (hA : ∀ i j, LblGrowth n (fun L => A L i j)) (hB : ∀ i j, LblGrowth m (fun L => B L i j))
    (i j : Fin 4) : LblGrowth (n + m) (fun L => (A L * B L) i j) := by
  simp only [Matrix.mul_apply]
  exact LblGrowth.sum _ fun k => (hA i k).mul (hB k j)

private theorem growth_slash (c : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    LblGrowth 1 (fun L => (c - slashE (castE L)) i j) := by
  simp only [Matrix.sub_apply, slashE, castE, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((LblGrowth.const _).mono zero_le_one).sub
    (LblGrowth.sum _ fun μ => (lblGrowth_coord μ).mul (LblGrowth.const _))

/-- The word of five propagators grows with order five. -/
theorem lblGrowth_word (H c : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) :
    LblGrowth 5 (fun L => loopWord H (fun i => c i - slashE (castE L))) := by
  have hH (k : Fin 5) (i j : Fin 4) : LblGrowth 0 (fun _ => H k i j) := LblGrowth.const _
  have h0 := growth_matrix_mul (hH 0) (growth_slash (c 0))
  have h1 := growth_matrix_mul (growth_matrix_mul h0 (hH 1)) (growth_slash (c 1))
  have h2 := growth_matrix_mul (growth_matrix_mul h1 (hH 2)) (growth_slash (c 2))
  have h3 := growth_matrix_mul (growth_matrix_mul h2 (hH 3)) (growth_slash (c 3))
  have h4 := growth_matrix_mul (growth_matrix_mul h3 (hH 4)) (growth_slash (c 4))
  simp only [loopWord, trace, diag_apply]
  exact LblGrowth.sum Finset.univ fun i => h4 i i

/-- Growth of order five over a denominator of order ten is integrable on `ℝ⁴`. -/
theorem LblGrowth.integrable {φ : (Fin 4 → ℝ) → ℂ} (h : LblGrowth 5 φ) {g : (Fin 4 → ℝ) → ℝ}
    (hg : Continuous g) {c : ℝ} (hc : 0 < c) (hb : ∀ L, c * (1 + ‖L‖) ^ 10 ≤ g L) :
    Integrable (fun L => φ L * ((g L : ℝ) : ℂ)⁻¹) := by
  obtain ⟨hφ, C, hC, hφb⟩ := h
  have hp (L : Fin 4 → ℝ) : 0 < 1 + ‖L‖ := by positivity
  have hgp (L : Fin 4 → ℝ) : 0 < g L := (mul_pos hc (pow_pos (hp L) _)).trans_le (hb L)
  have hi : Integrable (fun L : Fin 4 → ℝ => C / c * (1 + ‖L‖) ^ (-(5 : ℝ))) :=
    (integrable_one_add_norm (by simp; norm_num)).const_mul _
  refine hi.mono' (hφ.mul ((continuous_ofReal.comp hg).inv₀ fun L => ?_)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun L => ?_)
  · exact ofReal_ne_zero.mpr (hgp L).ne'
  · rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (hgp L).le, Real.rpow_neg (hp L).le,
      show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc ‖φ L‖ * (g L)⁻¹ ≤ (C * (1 + ‖L‖) ^ 5) * (c * (1 + ‖L‖) ^ 10)⁻¹ :=
          mul_le_mul (hφb L) (inv_anti₀ (mul_pos hc (pow_pos (hp L) _)) (hb L))
            (inv_nonneg.mpr (hgp L).le) (by positivity)
      _ = _ := by
          have := (hp L).ne'
          field_simp

theorem lblLoop_continuous_sqE : Continuous sqE := by unfold sqE; fun_prop

/-- The Euclidean square dominates the square of the supremum norm. -/
theorem lblLoop_norm_sq_le (L : Fin 4 → ℝ) : ‖L‖ ^ 2 ≤ sqE L := by
  have h : ‖L‖ ≤ Real.sqrt (sqE L) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun μ => ?_
    refine Real.abs_le_sqrt ?_
    exact Finset.single_le_sum (f := fun μ => L μ ^ 2) (fun μ _ => sq_nonneg _) (Finset.mem_univ μ)
  have h0 : 0 ≤ sqE L := Finset.sum_nonneg fun μ _ => sq_nonneg _
  calc ‖L‖ ^ 2 ≤ Real.sqrt (sqE L) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt h0

/-! ### Scalar moments -/

/-- Integrable with the value `v`. -/
private def HI (f : (Fin 4 → ℝ) → ℂ) (v : ℂ) : Prop := Integrable f ∧ ∫ L, f L = v

private theorem HI.add {f g : (Fin 4 → ℝ) → ℂ} {v w : ℂ} (hf : HI f v) (hg : HI g w) :
    HI (fun L => f L + g L) (v + w) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

private theorem HI.mul_const {f : (Fin 4 → ℝ) → ℂ} {v : ℂ} (hf : HI f v) (c : ℂ) :
    HI (fun L => f L * c) (v * c) :=
  ⟨hf.1.mul_const c, by rw [integral_mul_const, hf.2]⟩

private theorem HI.sum {f : Fin 4 → (Fin 4 → ℝ) → ℂ} {v : Fin 4 → ℂ} (hf : ∀ i, HI (f i) (v i)) :
    HI (fun L => ∑ i, f i L) (∑ i, v i) :=
  ⟨integrable_finsetSum _ fun i _ => (hf i).1, by
    rw [integral_finsetSum _ fun i _ => (hf i).1]
    exact Finset.sum_congr rfl fun i _ => (hf i).2⟩

private theorem HI.congr {f g : (Fin 4 → ℝ) → ℂ} {v w : ℂ} (hf : HI f v) (h : ∀ L, g L = f L)
    (hv : w = v) : HI g w := by
  rw [funext h, hv]; exact hf

/-- The propagator power of the completed square. -/
private noncomputable def wt (D : ℝ) (L : Fin 4 → ℝ) : ℂ := (((sqE L + D) ^ 5 : ℝ) : ℂ)⁻¹

private noncomputable def ph (μ : Fin 4) : ℂ := if μ = 0 then -I else 1

private noncomputable abbrev Xv (μ : Fin 4) : MvPolynomial (Fin 1 × Fin 4) ℂ :=
  MvPolynomial.X (0, μ)

private theorem ph_wickArg (ℓ : Fin 1 → Fin 4 → ℝ) (μ : Fin 4) :
    ph μ * wickArg ℓ (0, μ) = (ℓ 0 μ : ℂ) := by
  unfold ph wickArg
  by_cases h : μ = 0
  · subst h
    simp [← mul_assoc]
  · simp [h]

private theorem HI_of_wick {D : ℝ} (hD : 0 < D) (P : MvPolynomial (Fin 1 × Fin 4) ℂ)
    (hP : P.totalDegree ≤ 5) (c : ℂ) (f : (Fin 4 → ℝ) → ℂ)
    (hf : ∀ ℓ : Fin 1 → Fin 4 → ℝ, f (ℓ 0) = c * MvPolynomial.eval (wickArg ℓ) P) :
    HI (fun L => f L * wt D L) (c * wickIntegral 1 (D : ℂ) 5 P) := by
  have he : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (Fin 4 → ℝ)) volume volume :=
    volume_preserving_funUnique (Fin 1) (Fin 4 → ℝ)
  have hw (ℓ : Fin 1 → Fin 4 → ℝ) : f (ℓ 0) * wt D (ℓ 0) = c * (MvPolynomial.eval (wickArg ℓ) P *
      ((((euclQuad (1 : Matrix (Fin 1) (Fin 1) ℝ) ℓ : ℝ) : ℂ) + (D : ℂ)) ^ 5)⁻¹) := by
    have hq : euclQuad (1 : Matrix (Fin 1) (Fin 1) ℝ) ℓ = sqE (ℓ 0) := by
      simp [euclQuad, sqE, sq]
    rw [hf, wt, hq]
    push_cast
    ring
  have hi := (sdModel_integrable_wick_of_slitPlane (L := 1) (n := 5) (A := 1) Matrix.PosDef.one
    (ofReal_mem_slitPlane.mpr hD) P (by omega)).const_mul c
  simp only [← hw] at hi
  refine ⟨(he.integrable_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) (Fin 4 → ℝ)).measurableEmbedding).mp hi, ?_⟩
  rw [← he.integral_comp' (g := fun L => f L * wt D L), wickIntegral, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall hw)

private theorem wick_scalar {D : ℝ} (hD : 0 < D) (c : ℂ) :
    wickIntegral (1 : Matrix (Fin 1) (Fin 1) ℝ) (D : ℂ) 5 (MvPolynomial.C c) =
        c * ((Real.pi : ℂ) ^ 2 / (12 * D ^ 3)) ∧
      wickIntegral (1 : Matrix (Fin 1) (Fin 1) ℝ) (D : ℂ) 4 (MvPolynomial.C c) =
        c * ((Real.pi : ℂ) ^ 2 / (6 * D ^ 2)) ∧
      wickIntegral (1 : Matrix (Fin 1) (Fin 1) ℝ) (D : ℂ) 3 (MvPolynomial.C c) =
        c * ((Real.pi : ℂ) ^ 2 / (2 * D)) := by
  have hD' : (D : ℂ) ≠ 0 := ofReal_ne_zero.mpr hD.ne'
  have g1 : Gamma (1 : ℂ) = 1 := Complex.Gamma_one
  have g2 : Gamma (2 : ℂ) = 1 := by simp
  have g3 : Gamma (3 : ℂ) = 2 := by
    rw [show (3 : ℂ) = ((2 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have g4 : Gamma (4 : ℂ) = 6 := by
    rw [show (4 : ℂ) = ((3 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have g5 : Gamma (5 : ℂ) = 24 := by
    rw [show (5 : ℂ) = ((4 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [sdModel_wickIntegral_C_of_pos Matrix.PosDef.one hD (by norm_num), sdModelWickScalar]
  · norm_num [g3, g5]
    rw [show (-3 : ℂ) = -((3 : ℕ) : ℂ) by norm_num, cpow_neg, cpow_natCast]
    field_simp; norm_num
  · norm_num [g2, g4]
    rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, cpow_neg, cpow_natCast]
    field_simp; norm_num
  · norm_num [g1, g3]
    rw [cpow_neg_one]
    field_simp; norm_num

private noncomputable def dl (a b : Fin 4) : ℂ := if a = b then 1 else 0

private noncomputable def cv (a b : Fin 4) : ℂ := ((Minkowski.metric b a : ℝ) : ℂ)

private theorem ph_cv (a b : Fin 4) : ph a * ph b * cv a b = dl a b := by
  unfold ph cv dl Minkowski.metric
  by_cases h : a = b
  · subst h
    by_cases h0 : a = 0 <;> simp [h0]
  · simp [h, Ne.symm h]

private theorem deriv_X (i b : Fin 4) :
    wickCovDeriv (wickCovContraction (1 : Matrix (Fin 1) (Fin 1) ℝ) (0, i)) (Xv b) =
      MvPolynomial.C (cv i b) := by
  rw [wickCovDeriv_X]
  simp [wickCovContraction, cv]

private theorem deriv_mul (i : Fin 4) (P Q : MvPolynomial (Fin 1 × Fin 4) ℂ) :
    wickCovDeriv (wickCovContraction (1 : Matrix (Fin 1) (Fin 1) ℝ) (0, i)) (P * Q) =
      wickCovDeriv (wickCovContraction 1 (0, i)) P * Q +
        P * wickCovDeriv (wickCovContraction 1 (0, i)) Q := by
  simp only [wickCovDeriv, MvPolynomial.pderiv_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring

private theorem deg_X (a : Fin 4) : (Xv a).totalDegree = 1 := MvPolynomial.totalDegree_X _

private theorem deg_XX (a b : Fin 4) : (Xv a * Xv b).totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_mul _ _).trans (by simp only [deg_X]; omega)

private theorem deg_XXX (a b c : Fin 4) : (Xv a * Xv b * Xv c).totalDegree ≤ 3 :=
  (MvPolynomial.totalDegree_mul _ _).trans (by have := deg_XX a b; simp only [deg_X]; omega)

private theorem deg_XXXX (a b c d : Fin 4) : (Xv a * Xv b * Xv c * Xv d).totalDegree ≤ 4 :=
  (MvPolynomial.totalDegree_mul _ _).trans (by have := deg_XXX a b c; simp only [deg_X]; omega)

private theorem wick_two {D : ℝ} (hD : 0 < D) (a b : Fin 4) :
    wickIntegral (1 : Matrix (Fin 1) (Fin 1) ℝ) (D : ℂ) 5 (Xv a * Xv b) =
        cv b a * ((Real.pi : ℂ) ^ 2 / (48 * D ^ 2)) ∧
      wickIntegral (1 : Matrix (Fin 1) (Fin 1) ℝ) (D : ℂ) 4 (Xv a * Xv b) =
        cv b a * ((Real.pi : ℂ) ^ 2 / (12 * D)) := by
  have hD' : (D : ℂ) ≠ 0 := ofReal_ne_zero.mpr hD.ne'
  constructor
  · rw [sdModel_wickIntegral_mul_X_of_pos Matrix.PosDef.one hD _ _ (by rw [deg_X]; norm_num),
      deriv_X, (wick_scalar hD _).2.1]
    push_cast; field_simp; ring
  · rw [sdModel_wickIntegral_mul_X_of_pos Matrix.PosDef.one hD _ _ (by rw [deg_X]; norm_num),
      deriv_X, (wick_scalar hD _).2.2]
    push_cast; field_simp; ring

private theorem wick_four {D : ℝ} (hD : 0 < D) (a b c d : Fin 4) :
    wickIntegral (1 : Matrix (Fin 1) (Fin 1) ℝ) (D : ℂ) 5 (Xv a * Xv b * Xv c * Xv d) =
      (cv d a * cv c b + cv d b * cv c a + cv d c * cv b a) *
        ((Real.pi : ℂ) ^ 2 / (96 * D)) := by
  have hD' : (D : ℂ) ≠ 0 := ofReal_ne_zero.mpr hD.ne'
  rw [sdModel_wickIntegral_mul_X_of_pos Matrix.PosDef.one hD _ _
    (by have := deg_XXX a b c; omega)]
  have hP : wickCovDeriv (wickCovContraction (1 : Matrix (Fin 1) (Fin 1) ℝ) (0, d))
      (Xv a * Xv b * Xv c) = ∑ k : Fin 3, (![MvPolynomial.C (cv d a) * (Xv b * Xv c),
        MvPolynomial.C (cv d b) * (Xv a * Xv c), MvPolynomial.C (cv d c) * (Xv a * Xv b)] :
          Fin 3 → MvPolynomial (Fin 1 × Fin 4) ℂ) k := by
    simp only [deriv_mul, deriv_X, Fin.sum_univ_three, Matrix.cons_val]
    ring
  have hdeg (x : ℂ) (e f : Fin 4) :
      (MvPolynomial.C x * (Xv e * Xv f)).totalDegree + 4 * 1 < 2 * (5 - 1) := by
    have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C x) (Xv e * Xv f)
    have h2 := deg_XX e f
    rw [MvPolynomial.totalDegree_C] at h1
    omega
  rw [hP, sdModel_wickIntegral_finsetSum_of_pos Matrix.PosDef.one hD _ _ fun k _ => by
    fin_cases k <;> exact hdeg _ _ _]
  simp only [Fin.sum_univ_three, Matrix.cons_val, wickIntegral_C_mul]
  norm_num only [(wick_two hD _ _).2]
  field_simp; ring

private theorem moment_zero {D : ℝ} (hD : 0 < D) (c : ℂ) :
    HI (fun L => c * wt D L) ((Real.pi : ℂ) ^ 2 / (12 * D ^ 3) * c) :=
  (HI_of_wick hD (MvPolynomial.C c) (by simp) 1 (fun _ => c) (fun ℓ => by simp)).congr
    (fun _ => rfl) (by rw [(wick_scalar hD c).1]; ring)

private theorem moment_two {D : ℝ} (hD : 0 < D) (a b : Fin 4) :
    HI (fun L => ((L a : ℂ) * L b) * wt D L) ((Real.pi : ℂ) ^ 2 / (48 * D ^ 2) * dl a b) :=
  (HI_of_wick hD (Xv a * Xv b) ((deg_XX a b).trans (by norm_num)) (ph a * ph b)
    (fun L => (L a : ℂ) * L b) (fun ℓ => by
      simp only [map_mul, MvPolynomial.eval_X, ← ph_wickArg]; ring)).congr (fun _ => rfl)
    (by
      have h := ph_cv b a
      rw [(wick_two hD a b).1, show dl a b = dl b a by simp [dl, eq_comm], ← h]; ring)

private theorem moment_four {D : ℝ} (hD : 0 < D) (a b c d : Fin 4) :
    HI (fun L => ((L a : ℂ) * L b * L c * L d) * wt D L) ((Real.pi : ℂ) ^ 2 / (96 * D) *
      (dl a b * dl c d + dl a c * dl b d + dl a d * dl b c)) :=
  (HI_of_wick hD (Xv a * Xv b * Xv c * Xv d) ((deg_XXXX a b c d).trans (by norm_num))
    (ph a * ph b * ph c * ph d) (fun L => (L a : ℂ) * L b * L c * L d) (fun ℓ => by
      simp only [map_mul, MvPolynomial.eval_X, ← ph_wickArg]; ring)).congr (fun _ => rfl)
    (by
      have hs (x y : Fin 4) : dl x y = ph y * ph x * cv y x := by
        rw [ph_cv]; simp [dl, eq_comm]
      rw [wick_four hD, hs a b, hs c d, hs a c, hs b d, hs a d, hs b c]; ring)

/-- Contraction of a tensor of degree two. -/
private theorem tensor_two {D : ℝ} (hD : 0 < D) (q : Fin 4 → Fin 4 → ℂ) :
    HI (fun L => (∑ μ, (L μ : ℂ) * ∑ ν, (L ν : ℂ) * q μ ν) * wt D L)
      ((Real.pi : ℂ) ^ 2 / (48 * D ^ 2) * ∑ ν, q ν ν) := by
  refine (HI.sum fun μ => HI.sum fun ν => (moment_two hD μ ν).mul_const (q μ ν)).congr
    (fun L => ?_) ?_
  · simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  · simp [dl, Finset.mul_sum, ite_mul]

/-- Contraction of a tensor of degree four. -/
private theorem tensor_four {D : ℝ} (hD : 0 < D) (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) :
    HI (fun L => (∑ μ, (L μ : ℂ) * ∑ ν, (L ν : ℂ) * ∑ κ, (L κ : ℂ) * ∑ τ, (L τ : ℂ) *
        q μ ν κ τ) * wt D L)
      ((Real.pi : ℂ) ^ 2 / (96 * D) * ((∑ ν, ∑ τ, q ν ν τ τ) + (∑ ν, ∑ τ, q ν τ ν τ) +
        ∑ ν, ∑ τ, q ν τ τ ν)) := by
  refine (HI.sum fun μ => HI.sum fun ν => HI.sum fun κ => HI.sum fun τ =>
    (moment_four hD μ ν κ τ).mul_const (q μ ν κ τ)).congr (fun L => ?_) ?_
  · simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
      Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun τ _ => by ring
  · simp [dl, Finset.mul_sum, add_mul, mul_add, Finset.sum_add_distrib]

/-! ### The word -/

section Word

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (F : M → M → M → M → M → ℂ) (g : Fin 4 → M)

/-- Linearity of a function of five arguments in each argument, as far as it is used. -/
private structure Lin5 : Prop where
  s0 : ∀ x y b c d e, F (x - y) b c d e = F x b c d e - F y b c d e
  s1 : ∀ x y a c d e, F a (x - y) c d e = F a x c d e - F a y c d e
  s2 : ∀ x y a b d e, F a b (x - y) d e = F a b x d e - F a b y d e
  s3 : ∀ x y a b c e, F a b c (x - y) e = F a b c x e - F a b c y e
  s4 : ∀ x y a b c d, F a b c d (x - y) = F a b c d x - F a b c d y
  n0 : ∀ x b c d e, F (-x) b c d e = -F x b c d e
  n1 : ∀ x a c d e, F a (-x) c d e = -F a x c d e
  n2 : ∀ x a b d e, F a b (-x) d e = -F a b x d e
  n3 : ∀ x a b c e, F a b c (-x) e = -F a b c x e
  n4 : ∀ x a b c d, F a b c d (-x) = -F a b c d x
  l0 : ∀ (v : Fin 4 → ℂ) b c d e, F (∑ μ, v μ • g μ) b c d e = ∑ μ, v μ * F (g μ) b c d e
  l1 : ∀ (v : Fin 4 → ℂ) a c d e, F a (∑ μ, v μ • g μ) c d e = ∑ μ, v μ * F a (g μ) c d e
  l2 : ∀ (v : Fin 4 → ℂ) a b d e, F a b (∑ μ, v μ • g μ) d e = ∑ μ, v μ * F a b (g μ) d e
  l3 : ∀ (v : Fin 4 → ℂ) a b c e, F a b c (∑ μ, v μ • g μ) e = ∑ μ, v μ * F a b c (g μ) e
  l4 : ∀ (v : Fin 4 → ℂ) a b c d, F a b c d (∑ μ, v μ • g μ) = ∑ μ, v μ * F a b c d (g μ)

variable {F g}

/-- The even part of the expansion in the common shift. -/
private theorem Lin5.even (h : Lin5 F g) (a b c d e s : M) :
    (F (a - s) (b - s) (c - s) (d - s) (e - s) +
        F (a - -s) (b - -s) (c - -s) (d - -s) (e - -s)) / 2 =
      F a b c d e +
      (F s s c d e + F s b s d e + F s b c s e + F s b c d s + F a s s d e + F a s c s e +
        F a s c d s + F a b s s e + F a b s d s + F a b c s s) +
      (F a s s s s + F s b s s s + F s s c s s + F s s s d s + F s s s s e) := by
  simp only [h.s0, h.s1, h.s2, h.s3, h.s4, h.n0, h.n1, h.n2, h.n3, h.n4]
  ring

private theorem Lin5.integral (h : Lin5 F g) {D : ℝ} (hD : 0 < D) (a b c d e : M) :
    HI (fun L => (F a b c d e +
      (F (∑ μ, (L μ : ℂ) • g μ) (∑ μ, (L μ : ℂ) • g μ) c d e +
        F (∑ μ, (L μ : ℂ) • g μ) b (∑ μ, (L μ : ℂ) • g μ) d e +
        F (∑ μ, (L μ : ℂ) • g μ) b c (∑ μ, (L μ : ℂ) • g μ) e +
        F (∑ μ, (L μ : ℂ) • g μ) b c d (∑ μ, (L μ : ℂ) • g μ) +
        F a (∑ μ, (L μ : ℂ) • g μ) (∑ μ, (L μ : ℂ) • g μ) d e +
        F a (∑ μ, (L μ : ℂ) • g μ) c (∑ μ, (L μ : ℂ) • g μ) e +
        F a (∑ μ, (L μ : ℂ) • g μ) c d (∑ μ, (L μ : ℂ) • g μ) +
        F a b (∑ μ, (L μ : ℂ) • g μ) (∑ μ, (L μ : ℂ) • g μ) e +
        F a b (∑ μ, (L μ : ℂ) • g μ) d (∑ μ, (L μ : ℂ) • g μ) +
        F a b c (∑ μ, (L μ : ℂ) • g μ) (∑ μ, (L μ : ℂ) • g μ)) +
      (F a (∑ μ, (L μ : ℂ) • g μ) (∑ μ, (L μ : ℂ) • g μ) (∑ μ, (L μ : ℂ) • g μ)
          (∑ μ, (L μ : ℂ) • g μ) +
        F (∑ μ, (L μ : ℂ) • g μ) b (∑ μ, (L μ : ℂ) • g μ) (∑ μ, (L μ : ℂ) • g μ)
          (∑ μ, (L μ : ℂ) • g μ) +
        F (∑ μ, (L μ : ℂ) • g μ) (∑ μ, (L μ : ℂ) • g μ) c (∑ μ, (L μ : ℂ) • g μ)
          (∑ μ, (L μ : ℂ) • g μ) +
        F (∑ μ, (L μ : ℂ) • g μ) (∑ μ, (L μ : ℂ) • g μ) (∑ μ, (L μ : ℂ) • g μ) d
          (∑ μ, (L μ : ℂ) • g μ) +
        F (∑ μ, (L μ : ℂ) • g μ) (∑ μ, (L μ : ℂ) • g μ) (∑ μ, (L μ : ℂ) • g μ)
          (∑ μ, (L μ : ℂ) • g μ) e)) * wt D L)
    ((Real.pi : ℂ) ^ 2 / (12 * D ^ 3) * F a b c d e +
      (Real.pi : ℂ) ^ 2 / (48 * D ^ 2) *
        ((∑ ν, F (g ν) (g ν) c d e) + (∑ ν, F (g ν) b (g ν) d e) + (∑ ν, F (g ν) b c (g ν) e) +
          (∑ ν, F (g ν) b c d (g ν)) + (∑ ν, F a (g ν) (g ν) d e) + (∑ ν, F a (g ν) c (g ν) e) +
          (∑ ν, F a (g ν) c d (g ν)) + (∑ ν, F a b (g ν) (g ν) e) + (∑ ν, F a b (g ν) d (g ν)) +
          ∑ ν, F a b c (g ν) (g ν)) +
      (Real.pi : ℂ) ^ 2 / (96 * D) *
        (((∑ ν, ∑ τ, F a (g ν) (g ν) (g τ) (g τ)) + (∑ ν, ∑ τ, F a (g ν) (g τ) (g ν) (g τ)) +
            ∑ ν, ∑ τ, F a (g ν) (g τ) (g τ) (g ν)) +
          ((∑ ν, ∑ τ, F (g ν) b (g ν) (g τ) (g τ)) + (∑ ν, ∑ τ, F (g ν) b (g τ) (g ν) (g τ)) +
            ∑ ν, ∑ τ, F (g ν) b (g τ) (g τ) (g ν)) +
          ((∑ ν, ∑ τ, F (g ν) (g ν) c (g τ) (g τ)) + (∑ ν, ∑ τ, F (g ν) (g τ) c (g ν) (g τ)) +
            ∑ ν, ∑ τ, F (g ν) (g τ) c (g τ) (g ν)) +
          ((∑ ν, ∑ τ, F (g ν) (g ν) (g τ) d (g τ)) + (∑ ν, ∑ τ, F (g ν) (g τ) (g ν) d (g τ)) +
            ∑ ν, ∑ τ, F (g ν) (g τ) (g τ) d (g ν)) +
          ((∑ ν, ∑ τ, F (g ν) (g ν) (g τ) (g τ) e) + (∑ ν, ∑ τ, F (g ν) (g τ) (g ν) (g τ) e) +
            ∑ ν, ∑ τ, F (g ν) (g τ) (g τ) (g ν) e))) := by
  have h2 := ((((((((tensor_two hD fun μ ν => F (g μ) (g ν) c d e).add
    (tensor_two hD fun μ ν => F (g μ) b (g ν) d e)).add
    (tensor_two hD fun μ ν => F (g μ) b c (g ν) e)).add
    (tensor_two hD fun μ ν => F (g μ) b c d (g ν))).add
    (tensor_two hD fun μ ν => F a (g μ) (g ν) d e)).add
    (tensor_two hD fun μ ν => F a (g μ) c (g ν) e)).add
    (tensor_two hD fun μ ν => F a (g μ) c d (g ν))).add
    (tensor_two hD fun μ ν => F a b (g μ) (g ν) e)).add
    (tensor_two hD fun μ ν => F a b (g μ) d (g ν))
  have h2' := h2.add (tensor_two hD fun μ ν => F a b c (g μ) (g ν))
  have h4 := (((tensor_four hD fun μ ν κ τ => F a (g μ) (g ν) (g κ) (g τ)).add
    (tensor_four hD fun μ ν κ τ => F (g μ) b (g ν) (g κ) (g τ))).add
    (tensor_four hD fun μ ν κ τ => F (g μ) (g ν) c (g κ) (g τ))).add
    (tensor_four hD fun μ ν κ τ => F (g μ) (g ν) (g κ) d (g τ))
  have h4' := h4.add (tensor_four hD fun μ ν κ τ => F (g μ) (g ν) (g κ) (g τ) e)
  refine (((moment_zero hD (F a b c d e)).add h2').add h4').congr (fun L => ?_) ?_
  · simp only [h.l0, h.l1, h.l2, h.l3, h.l4, add_mul]
  · ring

end Word

private noncomputable def F5 (H : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ)
    (a b c d e : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  trace (H 0 * a * H 1 * b * H 2 * c * H 3 * d * H 4 * e)

private theorem F5_lin (H : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) : Lin5 (F5 H) gammaE := by
  constructor <;> intros <;>
    simp only [F5, mul_sub, sub_mul, trace_sub, mul_neg, neg_mul, trace_neg, Finset.mul_sum,
      Finset.sum_mul, trace_sum, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]

private theorem loopWord_eq_F5 (H S : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) :
    loopWord H S = F5 H (S 0) (S 1) (S 2) (S 3) (S 4) := rfl

private theorem ioi_table : Finset.Ioi (0 : Fin 5) = {1, 2, 3, 4} ∧
    Finset.Ioi (1 : Fin 5) = {2, 3, 4} ∧ Finset.Ioi (2 : Fin 5) = {3, 4} ∧
    Finset.Ioi (3 : Fin 5) = {4} ∧ Finset.Ioi (4 : Fin 5) = ∅ := by decide

private theorem loopNum₂_eq (H S : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) :
    loopNum₂ H S = (∑ ν, F5 H (gammaE ν) (gammaE ν) (S 2) (S 3) (S 4)) +
      (∑ ν, F5 H (gammaE ν) (S 1) (gammaE ν) (S 3) (S 4)) +
      (∑ ν, F5 H (gammaE ν) (S 1) (S 2) (gammaE ν) (S 4)) +
      (∑ ν, F5 H (gammaE ν) (S 1) (S 2) (S 3) (gammaE ν)) +
      (∑ ν, F5 H (S 0) (gammaE ν) (gammaE ν) (S 3) (S 4)) +
      (∑ ν, F5 H (S 0) (gammaE ν) (S 2) (gammaE ν) (S 4)) +
      (∑ ν, F5 H (S 0) (gammaE ν) (S 2) (S 3) (gammaE ν)) +
      (∑ ν, F5 H (S 0) (S 1) (gammaE ν) (gammaE ν) (S 4)) +
      (∑ ν, F5 H (S 0) (S 1) (gammaE ν) (S 3) (gammaE ν)) +
      ∑ ν, F5 H (S 0) (S 1) (S 2) (gammaE ν) (gammaE ν) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := ioi_table
  unfold loopNum₂
  rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]
  simp only [loopWord_eq_F5]
  simp [Function.update_apply, Finset.sum_insert]
  abel

private theorem loopNum₄_eq (H S : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) :
    loopNum₄ H S =
      ((∑ ν, ∑ τ, F5 H (S 0) (gammaE ν) (gammaE ν) (gammaE τ) (gammaE τ)) +
        (∑ ν, ∑ τ, F5 H (S 0) (gammaE ν) (gammaE τ) (gammaE ν) (gammaE τ)) +
        ∑ ν, ∑ τ, F5 H (S 0) (gammaE ν) (gammaE τ) (gammaE τ) (gammaE ν)) +
      ((∑ ν, ∑ τ, F5 H (gammaE ν) (S 1) (gammaE ν) (gammaE τ) (gammaE τ)) +
        (∑ ν, ∑ τ, F5 H (gammaE ν) (S 1) (gammaE τ) (gammaE ν) (gammaE τ)) +
        ∑ ν, ∑ τ, F5 H (gammaE ν) (S 1) (gammaE τ) (gammaE τ) (gammaE ν)) +
      ((∑ ν, ∑ τ, F5 H (gammaE ν) (gammaE ν) (S 2) (gammaE τ) (gammaE τ)) +
        (∑ ν, ∑ τ, F5 H (gammaE ν) (gammaE τ) (S 2) (gammaE ν) (gammaE τ)) +
        ∑ ν, ∑ τ, F5 H (gammaE ν) (gammaE τ) (S 2) (gammaE τ) (gammaE ν)) +
      ((∑ ν, ∑ τ, F5 H (gammaE ν) (gammaE ν) (gammaE τ) (S 3) (gammaE τ)) +
        (∑ ν, ∑ τ, F5 H (gammaE ν) (gammaE τ) (gammaE ν) (S 3) (gammaE τ)) +
        ∑ ν, ∑ τ, F5 H (gammaE ν) (gammaE τ) (gammaE τ) (S 3) (gammaE ν)) +
      ((∑ ν, ∑ τ, F5 H (gammaE ν) (gammaE ν) (gammaE τ) (gammaE τ) (S 4)) +
        (∑ ν, ∑ τ, F5 H (gammaE ν) (gammaE τ) (gammaE ν) (gammaE τ) (S 4)) +
        ∑ ν, ∑ τ, F5 H (gammaE ν) (gammaE τ) (gammaE τ) (gammaE ν) (S 4)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := ioi_table
  unfold loopNum₄
  rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]
  simp only [loopWord_eq_F5]
  simp [Function.update_apply, Finset.sum_insert, h1, h2, h3, h4]
  abel

/-- **Loop integral of a word of five propagators over the fifth power of a completed square.** -/
theorem lblLoop_word (H c : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) {D : ℝ} (hD : 0 < D) :
    Integrable (fun L : Fin 4 → ℝ => loopWord H (fun i => c i - slashE (castE L)) *
        (((sqE L + D) ^ 5 : ℝ) : ℂ)⁻¹) ∧
      24 * ∫ L : Fin 4 → ℝ, loopWord H (fun i => c i - slashE (castE L)) *
          (((sqE L + D) ^ 5 : ℝ) : ℂ)⁻¹ =
        (Real.pi : ℂ) ^ 2 * (2 * loopNum₀ H c / (D : ℂ) ^ 3 + loopNum₂ H c / (2 * (D : ℂ) ^ 2) +
          loopNum₄ H c / (4 * (D : ℂ))) := by
  have hD' : (D : ℂ) ≠ 0 := ofReal_ne_zero.mpr hD.ne'
  have hint : Integrable (fun L : Fin 4 → ℝ => loopWord H (fun i => c i - slashE (castE L)) *
      (((sqE L + D) ^ 5 : ℝ) : ℂ)⁻¹) := by
    have hm : 0 < min D 1 := lt_min hD one_pos
    refine (lblGrowth_word H c).integrable (c := (min D 1 / 2) ^ 5)
      ((lblLoop_continuous_sqE.add continuous_const).pow 5) (by positivity) fun L => ?_
    have h : min D 1 / 2 * (1 + ‖L‖) ^ 2 ≤ sqE L + D := by
      nlinarith [lblLoop_norm_sq_le L, sq_nonneg (1 - ‖L‖), min_le_left D 1, min_le_right D 1,
        mul_nonneg hm.le (sq_nonneg (1 - ‖L‖)),
        mul_le_mul_of_nonneg_right (min_le_right D 1) (sq_nonneg ‖L‖)]
    calc _ = (min D 1 / 2 * (1 + ‖L‖) ^ 2) ^ 5 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h 5
  refine ⟨hint, ?_⟩
  have hF := F5_lin H
  obtain ⟨-, hv⟩ := hF.integral hD (c 0) (c 1) (c 2) (c 3) (c 4)
  let f : (Fin 4 → ℝ) → ℂ := fun L => loopWord H (fun i => c i - slashE (castE L)) *
    (((sqE L + D) ^ 5 : ℝ) : ℂ)⁻¹
  have hneg (L : Fin 4 → ℝ) : slashE (castE (-L)) = -slashE (castE L) := by
    simp [slashE, castE]
  have hs (L : Fin 4 → ℝ) : sqE (-L) = sqE L := by simp [sqE]
  have hev : ∫ L, f L = ∫ L, (f L + f (-L)) / 2 := by
    rw [integral_div, integral_add (f := f) (g := fun L => f (-L)) hint hint.comp_neg,
      integral_neg_eq_self f]
    exact (add_self_div_two _).symm
  change 24 * ∫ L, f L = _
  have he : (fun L => (f L + f (-L)) / 2) = fun L => _ := funext fun L => by
    have h := hF.even (c 0) (c 1) (c 2) (c 3) (c 4) (slashE (castE L))
    simp only [f, hs, loopWord_eq_F5, hneg]
    rw [← add_mul, mul_div_right_comm, h]
  rw [hev, he]
  refine (congrArg (24 * ·) hv).trans ?_
  rw [loopNum₂_eq, loopNum₄_eq, loopNum₀, loopWord_eq_F5]
  field_simp
  ring

end QED.TotalProof.Lbl

end
