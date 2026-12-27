/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerOrders
import QED.TotalProof.LblWordDirac
import QED.ThreeLoopD.SetDTraceCovNumerator
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Group IV(d): the triangle and the Ward identity of a propagator

* `line_ward`: a slash `k̸` between two propagators whose momenta differ by `k` is the difference of
  the propagators;
* `tri`: the word of three propagators;
* `tri_integrable`: the difference of two masses is integrable.
  The terms of odd degree in the mass vanish, because they are traces of an odd number of gamma
  matrices;
* `tri_shift`: a common real shift of the three line momenta does not change the integral of the
  difference of two masses.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.InnerLight

/-! ### The propagator -/

/-- The propagator of the loop with mass `M` and real line momentum `w`. -/
noncomputable def lineR (M : ℝ) (q w : Fin 4 → ℝ) : Spin :=
  (lineDen M (castE w) q)⁻¹ • numE M (castE q + castE w)

theorem ringProp_real (H : Fin 4 → Spin) (M : ℝ) (u : Fin 4 → Fin 4 → ℝ) (q : Fin 4 → ℝ) :
    ringProp H M (fun j => castE (u j)) q = ringWord H fun j => lineR M q (u j) := rfl

theorem lineR_shift (M : ℝ) (q w v : Fin 4 → ℝ) : lineR M q (w + v) = lineR M (q + v) w := by
  have e : castE q + castE (w + v) = castE (q + v) + castE w := by
    funext μ
    simp [castE]
    ring
  simp only [lineR, lineDen, e]

private theorem num_mul (M : ℝ) (p : Fin 4 → ℂ) :
    numE M p * ((M : ℂ) • 1 + slashE p) = (sqC p + (M : ℂ) ^ 2) • (1 : Spin) := by
  have h : numE M p * ((M : ℂ) • 1 + slashE p) =
      ((M : ℂ) ^ 2) • (1 : Spin) - slashE p * slashE p := by
    simp only [numE, sub_mul, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    module
  rw [h, Word.slashE_sq, sqC]
  module

private theorem mul_num (M : ℝ) (p : Fin 4 → ℂ) :
    ((M : ℂ) • 1 + slashE p) * numE M p = (sqC p + (M : ℂ) ^ 2) • (1 : Spin) := by
  rw [← num_mul]
  simp only [numE, sub_mul, mul_add, add_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm,
    mul_one]
  module

theorem lineDen_ne {M : ℝ} (hM : 0 < M) (w q : Fin 4 → ℝ) : lineDen M (castE w) q ≠ 0 := by
  rw [lineDen_real]
  have : 0 ≤ sqE (q + w) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ofReal_ne_zero.mpr (by positivity)

/-- **The Ward identity of the propagator.** -/
theorem line_ward {M : ℝ} (hM : 0 < M) (q a b k : Fin 4 → ℝ) (h : b = a + k) :
    lineR M q a * slashE (castE k) * lineR M q b = lineR M q a - lineR M q b := by
  have ha := lineDen_ne hM a q
  have hb := lineDen_ne hM b q
  have hk : slashE (castE k) = ((M : ℂ) • (1 : Spin) + slashE (castE q + castE b)) -
      ((M : ℂ) • 1 + slashE (castE q + castE a)) := by
    subst h
    simp only [slashE, castE, Pi.add_apply, ofReal_add, add_smul, Finset.sum_add_distrib]
    abel
  have h1 : lineR M q a * ((M : ℂ) • 1 + slashE (castE q + castE a)) = 1 := by
    rw [lineR, smul_mul_assoc, num_mul, smul_smul]
    exact (congrArg (· • (1 : Spin)) (inv_mul_cancel₀ ha)).trans (one_smul _ _)
  have h2 : ((M : ℂ) • 1 + slashE (castE q + castE b)) * lineR M q b = 1 := by
    rw [lineR, mul_smul_comm, mul_num, smul_smul]
    exact (congrArg (· • (1 : Spin)) (inv_mul_cancel₀ hb)).trans (one_smul _ _)
  rw [hk, mul_sub, sub_mul, h1, mul_assoc, h2, mul_one, one_mul]

/-! ### Parity -/

/-- The conjugation which changes the sign of every gamma matrix. -/
noncomputable def turnSign (A : Spin) : Spin :=
  Matrix.diagonal ![(-1 : ℂ), -1, 1, 1] * A * Matrix.diagonal ![(-1 : ℂ), -1, 1, 1]

private theorem diag_sq : (Matrix.diagonal ![(-1 : ℂ), -1, 1, 1] : Spin) *
    Matrix.diagonal ![(-1 : ℂ), -1, 1, 1] = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem turnSign_mul (A B : Spin) : turnSign (A * B) = turnSign A * turnSign B := by
  unfold turnSign
  have h := diag_sq
  generalize (Matrix.diagonal ![(-1 : ℂ), -1, 1, 1] : Spin) = G at h ⊢
  calc G * (A * B) * G = G * A * 1 * B * G := by simp only [mul_one, mul_assoc]
    _ = _ := by rw [← h]; simp only [mul_assoc]

theorem trace_turnSign (A : Spin) : trace (turnSign A) = trace A := by
  rw [turnSign, trace_mul_comm, ← mul_assoc, diag_sq, one_mul]

theorem turnSign_gammaE (μ : Fin 4) : turnSign (gammaE μ) = -gammaE μ := by
  ext i j
  simp only [turnSign, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply]
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    simp [gammaE, QED.Dirac.gamma]

theorem turnSign_slashE (v : Fin 4 → ℂ) : turnSign (slashE v) = -slashE v := by
  have h (μ : Fin 4) := turnSign_gammaE μ
  unfold turnSign at h ⊢
  simp only [slashE, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h, smul_neg,
    Finset.sum_neg_distrib]

theorem turnSign_num (M : ℝ) (p : Fin 4 → ℂ) : turnSign (numE M p) = -numE (-M) p := by
  have h1 : turnSign 1 = 1 := by rw [turnSign, mul_one, diag_sq]
  have h : turnSign (numE M p) = (M : ℂ) • turnSign 1 - turnSign (slashE p) := by
    simp only [turnSign, numE, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  rw [h, h1, turnSign_slashE, numE]
  push_cast
  module

/-! ### The triangle -/

/-- The word of three propagators. -/
noncomputable def tri (H : Fin 3 → Spin) (M : ℝ) (u : Fin 3 → Fin 4 → ℝ) (q : Fin 4 → ℝ) : ℂ :=
  trace (H 0 * lineR M q (u 0) * H 1 * lineR M q (u 1) * H 2 * lineR M q (u 2))

private noncomputable def triNum (H : Fin 3 → Spin) (M : ℝ) (u : Fin 3 → Fin 4 → ℝ)
    (q : Fin 4 → ℝ) : ℂ :=
  trace (H 0 * numE M (castE q + castE (u 0)) * H 1 * numE M (castE q + castE (u 1)) * H 2 *
    numE M (castE q + castE (u 2)))

private noncomputable def triRest (H : Fin 3 → Spin) (u : Fin 3 → Fin 4 → ℝ)
    (q : Fin 4 → ℝ) : ℂ :=
  trace (H 0 * (0 - slashE (castE (u 0)) - slashE (castE q)) * H 1 * 1 * H 2 * 1) +
    trace (H 0 * 1 * H 1 * (0 - slashE (castE (u 1)) - slashE (castE q)) * H 2 * 1) +
      trace (H 0 * 1 * H 1 * 1 * H 2 * (0 - slashE (castE (u 2)) - slashE (castE q)))

private theorem triNum_neg {H : Fin 3 → Spin} (hH : ∀ j, turnSign (H j) = -H j) (M : ℝ)
    (u : Fin 3 → Fin 4 → ℝ) (q : Fin 4 → ℝ) : triNum H (-M) u q = triNum H M u q := by
  unfold triNum
  rw [← trace_turnSign (H 0 * numE M (castE q + castE (u 0)) * H 1 *
    numE M (castE q + castE (u 1)) * H 2 * numE M (castE q + castE (u 2)))]
  simp only [turnSign_mul, hH, turnSign_num, neg_mul, mul_neg, neg_neg]

private theorem triNum_sub {H : Fin 3 → Spin} (hH : ∀ j, turnSign (H j) = -H j) (M M' : ℝ)
    (u : Fin 3 → Fin 4 → ℝ) (q : Fin 4 → ℝ) : triNum H M u q - triNum H M' u q =
      ((M ^ 2 - M' ^ 2 : ℝ) : ℂ) * triRest H u q := by
  have hs (j : Fin 3) : slashE (castE q + castE (u j)) =
      slashE (castE (u j)) + slashE (castE q) := by
    simp only [slashE, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  have e (N : ℝ) : ∃ a b : ℂ, ∀ N : ℝ, triNum H N u q = triNum H 0 u q + N * a +
      (N : ℂ) ^ 2 * triRest H u q + (N : ℂ) ^ 3 * b := by
    refine ⟨trace (H 0 * 1 * H 1 * slashE (castE q + castE (u 1)) * H 2 *
      slashE (castE q + castE (u 2))) + trace (H 0 * slashE (castE q + castE (u 0)) * H 1 * 1 *
        H 2 * slashE (castE q + castE (u 2))) + trace (H 0 * slashE (castE q + castE (u 0)) * H 1 *
          slashE (castE q + castE (u 1)) * H 2 * 1), trace (H 0 * 1 * H 1 * 1 * H 2 * 1),
      fun N => ?_⟩
    simp only [triNum, triRest, numE, zero_sub, ← neg_add', ← hs]
    generalize slashE (castE q + castE (u 0)) = X
    generalize slashE (castE q + castE (u 1)) = Y
    generalize slashE (castE q + castE (u 2)) = Z
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, trace_sub, trace_smul, smul_eq_mul,
      mul_neg, neg_mul, trace_neg, ofReal_zero, zero_smul, zero_sub, neg_neg, mul_one]
    ring
  obtain ⟨a, b, h⟩ := e 0
  have h1 := triNum_neg hH M u q
  have h2 := triNum_neg hH M' u q
  rw [h (-M), h M] at h1
  rw [h (-M'), h M'] at h2
  rw [h M, h M']
  push_cast at h1 h2 ⊢
  linear_combination -h1 / 2 + h2 / 2

private theorem tri_eq (H : Fin 3 → Spin) (M : ℝ) (u : Fin 3 → Fin 4 → ℝ) (q : Fin 4 → ℝ) :
    tri H M u q = ((∏ j, (sqE (q + u j) + M ^ 2)⁻¹ : ℝ) : ℂ) * triNum H M u q := by
  simp only [tri, triNum, lineR, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul,
    lineDen_real, Fin.prod_univ_three]
  push_cast
  ring

private theorem triNum_growth (H : Fin 3 → Spin) (M : ℝ) (u : Fin 3 → Fin 4 → ℝ) :
    LblGrowth 3 (triNum H M u) := by
  have hn (j : Fin 3) (q : Fin 4 → ℝ) : numE M (castE q + castE (u j)) =
      numE M (castE (u j)) - slashE (castE q) := numE_add M _ q
  have h := growth_mul (growth_mul (growth_mul (growth_mul (growth_mul (growth_const (H 0))
    (growth_slash (numE M (castE (u 0))))) (growth_const (H 1)))
    (growth_slash (numE M (castE (u 1))))) (growth_const (H 2)))
    (growth_slash (numE M (castE (u 2))))
  unfold triNum
  simp only [hn, trace, diag_apply]
  exact (LblGrowth.sum Finset.univ fun i => h i i).mono (by norm_num)

private theorem triRest_growth (H : Fin 3 → Spin) (u : Fin 3 → Fin 4 → ℝ) :
    LblGrowth 1 (triRest H u) := by
  have g (n₀ n₁ n₂ : ℕ) {A B C : (Fin 4 → ℝ) → Spin}
      (hA : ∀ i j, LblGrowth n₀ (fun L => A L i j)) (hB : ∀ i j, LblGrowth n₁ (fun L => B L i j))
      (hC : ∀ i j, LblGrowth n₂ (fun L => C L i j)) (hn : n₀ + n₁ + n₂ = 1) :
      LblGrowth 1 fun q => trace (H 0 * A q * H 1 * B q * H 2 * C q) := by
    have h := growth_mul (growth_mul (growth_mul (growth_mul (growth_mul (growth_const (H 0)) hA)
      (growth_const (H 1))) hB) (growth_const (H 2))) hC
    simp only [trace, diag_apply]
    exact (LblGrowth.sum Finset.univ fun i => h i i).mono (by omega)
  exact growth_add (growth_add (g 1 0 0 (growth_slash _) (growth_const 1) (growth_const 1) rfl)
    (g 0 1 0 (growth_const 1) (growth_slash _) (growth_const 1) rfl))
    (g 0 0 1 (growth_const 1) (growth_const 1) (growth_slash _) rfl)

private theorem inv_sub {a b e : ℝ} (he : 0 < e) (ha : e ≤ a) (hb : e ≤ b) :
    |a⁻¹ - b⁻¹| ≤ |a - b| * (e⁻¹ * e⁻¹) := by
  have ha0 := he.trans_le ha
  have hb0 := he.trans_le hb
  have e1 : a⁻¹ - b⁻¹ = -(a - b) * (a⁻¹ * b⁻¹) := by field_simp; ring
  rw [e1, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < a⁻¹ * b⁻¹)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (inv_anti₀ he ha) (inv_anti₀ he hb)
    (inv_nonneg.mpr hb0.le) (inv_nonneg.mpr he.le)) (abs_nonneg _)

private theorem prod_sub {a b : Fin 3 → ℝ} {e d : ℝ} (he : 0 < e) (ha : ∀ j, e ≤ a j)
    (hb : ∀ j, e ≤ b j) (hd : ∀ j, a j - b j = d) :
    |∏ j, (a j)⁻¹ - ∏ j, (b j)⁻¹| ≤ 3 * |d| / e ^ 4 := by
  have h (j : Fin 3) := inv_sub he (ha j) (hb j)
  simp only [hd] at h
  have ia (j : Fin 3) : |(a j)⁻¹| ≤ e⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (he.trans_le (ha j)))]
    exact inv_anti₀ he (ha j)
  have ib (j : Fin 3) : |(b j)⁻¹| ≤ e⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (he.trans_le (hb j)))]
    exact inv_anti₀ he (hb j)
  have h0 : 0 ≤ e⁻¹ := (inv_pos.mpr he).le
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have e1 : (a 0)⁻¹ * (a 1)⁻¹ * (a 2)⁻¹ - (b 0)⁻¹ * (b 1)⁻¹ * (b 2)⁻¹ =
      ((a 0)⁻¹ - (b 0)⁻¹) * (a 1)⁻¹ * (a 2)⁻¹ + (b 0)⁻¹ * ((a 1)⁻¹ - (b 1)⁻¹) * (a 2)⁻¹ +
        (b 0)⁻¹ * (b 1)⁻¹ * ((a 2)⁻¹ - (b 2)⁻¹) := by ring
  rw [e1]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul]
  calc _ ≤ |d| * (e⁻¹ * e⁻¹) * e⁻¹ * e⁻¹ + e⁻¹ * (|d| * (e⁻¹ * e⁻¹)) * e⁻¹ +
        e⁻¹ * e⁻¹ * (|d| * (e⁻¹ * e⁻¹)) := by
          gcongr <;> first | exact h _ | exact ia _ | exact ib _
    _ = _ := by field_simp; ring

/-- **The difference of two masses of the triangle is integrable.** -/
theorem tri_integrable {H : Fin 3 → Spin} (hH : ∀ j, turnSign (H j) = -H j) {M M' : ℝ}
    (hM : 0 < M) (hM' : 0 < M') (u : Fin 3 → Fin 4 → ℝ) :
    Integrable fun q => tri H M u q - tri H M' u q := by
  obtain ⟨c₁, hc₁, l₁⟩ := line_lower ![u 0, u 1, u 2, 0] hM
  obtain ⟨c₂, hc₂, l₂⟩ := line_lower ![u 0, u 1, u 2, 0] hM'
  obtain ⟨g1, C₁, hC₁, b₁⟩ := triNum_growth H M u
  obtain ⟨g2, C₂, hC₂, b₂⟩ := triRest_growth H u
  have g3 := (triNum_growth H M' u).1
  set c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  have low₁ (j : Fin 3) (q : Fin 4 → ℝ) : c * (1 + ‖q‖) ^ 2 ≤ sqE (q + u j) + M ^ 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (sq_nonneg _)).trans ?_
    have h := l₁ (Fin.castSucc j) q
    fin_cases j <;> exact h
  have low₂ (j : Fin 3) (q : Fin 4 → ℝ) : c * (1 + ‖q‖) ^ 2 ≤ sqE (q + u j) + M' ^ 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (sq_nonneg _)).trans ?_
    have h := l₂ (Fin.castSucc j) q
    fin_cases j <;> exact h
  have pos {N : ℝ} (hN : 0 < N) (j : Fin 3) (q : Fin 4 → ℝ) : 0 < sqE (q + u j) + N ^ 2 := by
    have : 0 ≤ sqE (q + u j) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have cont {N : ℝ} (hN : 0 < N) :
      Continuous fun q : Fin 4 → ℝ => ∏ j, (sqE (q + u j) + N ^ 2)⁻¹ := by
    refine continuous_finsetProd _ fun j _ => Continuous.inv₀ ?_ fun q => (pos hN j q).ne'
    exact (lblLoop_continuous_sqE.comp (by fun_prop)).add continuous_const
  set K : ℝ := C₁ * (3 * |M ^ 2 - M' ^ 2| / c ^ 4) + |M ^ 2 - M' ^ 2| * C₂ / c ^ 3 with hK
  have hi : Integrable (fun q : Fin 4 → ℝ => K * (1 + ‖q‖) ^ (-(5 : ℝ))) :=
    (integrable_one_add_norm (by simp; norm_num)).const_mul _
  refine hi.mono' ?_ (.of_forall fun q => ?_)
  · simp only [tri_eq]
    exact (((continuous_ofReal.comp (cont hM)).mul g1).sub
      ((continuous_ofReal.comp (cont hM')).mul g3)).aestronglyMeasurable
  · have hq : 0 < 1 + ‖q‖ := by positivity
    have he : 0 < c * (1 + ‖q‖) ^ 2 := by positivity
    have e1 : tri H M u q - tri H M' u q = ((∏ j, (sqE (q + u j) + M ^ 2)⁻¹ -
        ∏ j, (sqE (q + u j) + M' ^ 2)⁻¹ : ℝ) : ℂ) * triNum H M u q +
          ((∏ j, (sqE (q + u j) + M' ^ 2)⁻¹ : ℝ) : ℂ) *
            (((M ^ 2 - M' ^ 2 : ℝ) : ℂ) * triRest H u q) := by
      rw [tri_eq, tri_eq, ← triNum_sub hH]
      push_cast
      ring
    have h1 := prod_sub (d := M ^ 2 - M' ^ 2) he (fun j => low₁ j q) (fun j => low₂ j q)
      fun j => by ring
    have h2 : ∏ j, (sqE (q + u j) + M' ^ 2)⁻¹ ≤ ((c * (1 + ‖q‖) ^ 2) ^ 3)⁻¹ := by
      calc _ ≤ ∏ _j : Fin 3, (c * (1 + ‖q‖) ^ 2)⁻¹ := Finset.prod_le_prod₀
            (fun j _ => (inv_pos.mpr (pos hM' j q)).le) fun j _ => inv_anti₀ he (low₂ j q)
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
    have h3 : 0 ≤ ∏ j, (sqE (q + u j) + M' ^ 2)⁻¹ :=
      Finset.prod_nonneg fun j _ => (inv_pos.mpr (pos hM' j q)).le
    rw [e1, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hq.le, Real.rpow_natCast]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_real, norm_real, norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg h3, Real.norm_eq_abs]
    calc _ ≤ 3 * |M ^ 2 - M' ^ 2| / (c * (1 + ‖q‖) ^ 2) ^ 4 * (C₁ * (1 + ‖q‖) ^ 3) +
          ((c * (1 + ‖q‖) ^ 2) ^ 3)⁻¹ * (|M ^ 2 - M' ^ 2| * (C₂ * (1 + ‖q‖) ^ 1)) :=
            add_le_add (mul_le_mul h1 (b₁ q) (norm_nonneg _) (by positivity))
              (mul_le_mul h2 (mul_le_mul_of_nonneg_left (b₂ q) (abs_nonneg _)) (by positivity)
                (by positivity))
      _ = _ := by rw [hK]; field_simp

/-- **A common shift of the three line momenta** does not change the integral. -/
theorem tri_shift {H : Fin 3 → Spin} (hH : ∀ j, turnSign (H j) = -H j) {M M' : ℝ}
    (hM : 0 < M) (hM' : 0 < M') (u : Fin 3 → Fin 4 → ℝ) (v : Fin 4 → ℝ) :
    Integrable (fun q => (tri H M (fun j => u j + v) q - tri H M' (fun j => u j + v) q) -
        (tri H M u q - tri H M' u q)) ∧
      ∫ q, ((tri H M (fun j => u j + v) q - tri H M' (fun j => u j + v) q) -
        (tri H M u q - tri H M' u q)) = 0 := by
  have h0 := tri_integrable hH hM hM' u
  have h1 := tri_integrable hH hM hM' fun j => u j + v
  refine ⟨h1.sub h0, ?_⟩
  have e (N : ℝ) (q : Fin 4 → ℝ) : tri H N (fun j => u j + v) q = tri H N u (q + v) := by
    simp only [tri, lineR_shift]
  rw [integral_sub h1 h0, sub_eq_zero]
  simp only [e]
  exact integral_add_right_eq_self (fun q => tri H M u q - tri H M' u q) v

end QED.FourLoop.InnerLight

end
