/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerPath
public import QED.FourLoop.SetFour.InnerLineProj
public import QED.ChainProof.SetECtProjGraph
public import QED.ThreeLoopD.SetDMastersI12RFirst

/-!
# Group IV(d): the projection goes under the integral

The open line at a momentum transfer `q` near zero is integrated against the photons and the loop,
for momenta `constPath κ a` with constant shifts `κ`.

* `Weight`: a factor of the integrand which depends on the photon indices and on the real momenta
  and which is bounded as the photons and the loop at a positive photon mass;
* `electronAt_plain`, `lineVertex_plain`: the propagators and the open line for a small complex
  transfer;
* `seCovPauliValue_integral`: the projection of the integral, with its derivative in the transfer,
  is the integral of `lineProj`.
-/

public section

open Complex MeasureTheory Matrix Set Metric
open QED.TotalProof.Lbl (gammaE slashE numE castE restE)
open QED.ThreeLoopE.SetETrace (seCovPauliValue)
open QED.ChainProof.SetECtNumLink (axis)
open QED.ChainProof.SetECtProj (seLin seLin_integral ProjIx)

namespace QED.FourLoop.InnerLight

/-! ### The line at a small transfer -/

/-- The transfer along the spatial axis `b` with a complex length `t`. -/
@[expose] noncomputable def transfer (b : Fin 3) (t : ℂ) : Fin 4 → ℂ := t • castE (axis b)

theorem transfer_real (b : Fin 3) (t : ℝ) : transfer b t = castE (t • axis b) := by
  funext μ; simp [transfer, castE]

theorem transfer_norm (b : Fin 3) (t : ℂ) : ‖transfer b t‖ ≤ ‖t‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ => ?_
  by_cases h : μ = b.succ
  · subst h; simp [transfer, castE, axis]
  · simp [transfer, castE, axis, h]

/-- The denominator of the propagator with the extra momentum `q`. -/
private noncomputable def denAt (z q : Fin 4 → ℂ) : ℂ := sqC (restE 1 - z + q) + 1

private theorem denAt_eq (z q : Fin 4 → ℂ) : denAt z q =
    sqC z + 2 * I * z 0 + (2 * ∑ μ, q μ * (restE 1 - z) μ + sqC q) := by
  simp only [denAt, sqC, Fin.sum_univ_four, Pi.sub_apply, Pi.add_apply, restE]
  simp
  linear_combination I_sq

private theorem rest_norm {κ : Fin 3 → ℝ} (a : Fin 3 → Fin 4 → ℝ) {j : Fin 3} (h0 : 0 ≤ κ j)
    (h1 : κ j ≤ 1 / 2) : ‖restE 1 - constPath κ a j‖ ≤ 3 / 2 + ‖a j‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => ?_
  refine Fin.cases ?_ (fun l => ?_) μ
  · have e : (restE 1 - constPath κ a j) 0 = -((a j 0 : ℝ) : ℂ) + ((κ j - 1 : ℝ) : ℂ) * I := by
      simp [constPath, restE]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_real, norm_mul, norm_I, norm_real, mul_one, Real.norm_eq_abs (κ j - 1),
      abs_of_nonpos (by linarith)]
    have := norm_le_pi_norm (a j) 0
    linarith
  · have e : (restE 1 - constPath κ a j) l.succ = -((a j l.succ : ℝ) : ℂ) := by
      simp only [Pi.sub_apply, constPath, Fin.cons_succ]
      fin_cases l <;> simp [restE]
    rw [e, norm_neg, norm_real]
    have := norm_le_pi_norm (a j) l.succ
    linarith

private theorem denAt_low {κ : Fin 3 → ℝ} (a : Fin 3 → Fin 4 → ℝ) {j : Fin 3} {m : ℝ} (hm : 0 < m)
    (h0 : m ≤ κ j) (h1 : κ j ≤ 1 / 2) {q : Fin 4 → ℂ} (hq : ‖q‖ ≤ m / 64) :
    m / 4 * (1 + ‖a j‖) ^ 2 ≤ ‖denAt (constPath κ a j) q‖ := by
  have hx := norm_nonneg (a j)
  have hq0 := norm_nonneg q
  have hm1 : m ≤ 1 / 2 := h0.trans h1
  have low : m / 2 * (1 + ‖a j‖) ^ 2 ≤
      ‖sqC (constPath κ a j) + 2 * I * constPath κ a j 0‖ := by
    have h := (electronDen_shift κ a j).1
    have h2 := re_le_norm (sqC (constPath κ a j) + 2 * I * constPath κ a j 0)
    have h3 := sum_sq_ge (a j)
    have h4 : ‖a j‖ ^ 2 + m ≤ ‖sqC (constPath κ a j) + 2 * I * constPath κ a j 0‖ := by nlinarith
    nlinarith [mul_nonneg hm.le (sq_nonneg (1 - ‖a j‖)),
      mul_nonneg (by linarith : 0 ≤ 1 - m) (sq_nonneg ‖a j‖)]
  have e1 : ‖2 * ∑ μ, q μ * (restE 1 - constPath κ a j) μ‖ ≤ 8 * (‖q‖ * (3 / 2 + ‖a j‖)) := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]
    have : ‖∑ μ, q μ * (restE 1 - constPath κ a j) μ‖ ≤ 4 * (‖q‖ * (3 / 2 + ‖a j‖)) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
        (g := fun _ => ‖q‖ * (3 / 2 + ‖a j‖)) fun μ _ => ?_).trans_eq (by simp))
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm q μ) ((norm_le_pi_norm _ μ).trans
        (rest_norm a (hm.le.trans h0) h1)) (norm_nonneg _) hq0
    linarith
  have e2 : ‖sqC q‖ ≤ 4 * ‖q‖ ^ 2 := by
    rw [sqC]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖q‖ ^ 2)
      fun μ _ => ?_).trans (by simp))
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm q μ) 2
  have e3 : ‖sqC (constPath κ a j) + 2 * I * constPath κ a j 0‖ -
      (8 * (‖q‖ * (3 / 2 + ‖a j‖)) + 4 * ‖q‖ ^ 2) ≤ ‖denAt (constPath κ a j) q‖ := by
    rw [denAt_eq]
    have := norm_sub_le (sqC (constPath κ a j) + 2 * I * constPath κ a j 0 +
      (2 * ∑ μ, q μ * (restE 1 - constPath κ a j) μ + sqC q))
      (2 * ∑ μ, q μ * (restE 1 - constPath κ a j) μ + sqC q)
    rw [add_sub_cancel_right] at this
    linarith [norm_add_le (2 * ∑ μ, q μ * (restE 1 - constPath κ a j) μ) (sqC q)]
  have e4 : ‖q‖ * (3 / 2 + ‖a j‖) ≤ m / 64 * (3 / 2 * (1 + ‖a j‖) ^ 2) :=
    mul_le_mul hq (by nlinarith) (by positivity) (by positivity)
  have e5 : ‖q‖ ^ 2 ≤ m / 64 * (1 + ‖a j‖) ^ 2 := by
    have : ‖q‖ ^ 2 ≤ m / 64 * 1 := by
      rw [sq]; exact mul_le_mul hq (by linarith) hq0 (by positivity)
    nlinarith [mul_nonneg hm.le (by nlinarith : 0 ≤ (1 + ‖a j‖) ^ 2 - 1)]
  linarith

section Norms

open scoped Matrix.Norms.Operator

/-- The bound of a propagator at a small transfer. -/
theorem electronAt_plain {κ : Fin 3 → ℝ} (a : Fin 3 → Fin 4 → ℝ) {j : Fin 3} {m : ℝ} (hm : 0 < m)
    (h0 : m ≤ κ j) (h1 : κ j ≤ 1 / 2) {q : Fin 4 → ℂ} (hq : ‖q‖ ≤ m / 64) :
    ‖electronAt (constPath κ a j) q‖ ≤ 44 / m * (1 + ‖a j‖)⁻¹ := by
  have hp : 0 < 1 + ‖a j‖ := by positivity
  have low := denAt_low a hm h0 h1 hq
  have hm1 : m ≤ 1 / 2 := h0.trans h1
  have num : ‖numE 1 (restE 1 - constPath κ a j + q)‖ ≤ 11 * (1 + ‖a j‖) := by
    have h2 := (norm_add_le (restE 1 - constPath κ a j) q).trans
      (add_le_add (rest_norm a (hm.le.trans h0) h1) hq)
    linarith [numE_norm_le (restE 1 - constPath κ a j + q), norm_nonneg (a j)]
  rw [electronAt, norm_smul, norm_inv]
  refine (mul_le_mul (inv_anti₀ (by positivity) low) num (norm_nonneg _)
    (by positivity)).trans_eq ?_
  field_simp
  norm_num

theorem gamma_norm_le (μ : Fin 4) : ‖Dirac.gamma μ‖ ≤ 1 := by
  refine spin_norm_le zero_le_one fun i => ?_
  fin_cases μ <;> fin_cases i <;> simp [QED.Dirac.gamma, Fin.sum_univ_four]

private theorem word_norm (ν : Fin 4 → Fin 4) {X : Fin 3 → Spin} {b : Fin 3 → ℝ}
    (h : ∀ j, ‖X j‖ ≤ b j) : ‖lineWord ν X‖ ≤ b 0 * b 1 * b 2 := by
  have g := gammaE_norm_le
  have b0 (j) : 0 ≤ b j := (norm_nonneg _).trans (h j)
  have step {A B : Spin} {c d : ℝ} (hc : 0 ≤ c) (hA : ‖A‖ ≤ c) (hB : ‖B‖ ≤ d) :
      ‖A * B‖ ≤ c * d := (norm_mul_le _ _).trans (mul_le_mul hA hB (norm_nonneg _) hc)
  have h1 := step zero_le_one (g (ν 0)) (h 0)
  have h2 := step (by simpa using b0 0) (step (by simpa using b0 0) h1 (g (ν 1))) (h 1)
  have h3 := step (by have := b0 0; have := b0 1; positivity)
    (step (by have := b0 0; have := b0 1; positivity) h2 (g (ν 2))) (h 2)
  have h4 := step (by have := b0 0; have := b0 1; have := b0 2; positivity) h3 (g (ν 3))
  exact h4.trans_eq (by ring)

/-- The bound of the open line at a small transfer. -/
theorem lineVertex_plain {κ : Fin 3 → ℝ} (a : Fin 3 → Fin 4 → ℝ) {m : ℝ} (hm : 0 < m)
    (h0 : ∀ j, m ≤ κ j) (h1 : ∀ j, κ j ≤ 1 / 2) (ν : Fin 4 → Fin 4) {q : Fin 4 → ℂ}
    (hq : ‖q‖ ≤ m / 64) (μ α β : Fin 4) : ‖lineVertex (constPath κ a) ν q μ α β‖ ≤
      3 * (44 / m) ^ 6 * ∏ j, (1 + ‖a j‖)⁻¹ := by
  refine (spin_entry_le _ _ _).trans ?_
  set C := 44 / m with hC
  have hC1 : 1 ≤ C := by
    rw [hC, le_div_iff₀ hm]; linarith [(h0 0).trans (h1 0)]
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have half (c : ℂ) (hc : ‖c‖ ≤ 1) : ‖c • q‖ ≤ m / 64 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hq
  have H (i : Fin 3) (c : ℂ) (hc : ‖c‖ ≤ 1) :=
    electronAt_plain a hm (h0 i) (h1 i) (half c hc)
  have c1 : ‖(1 / 2 : ℂ)‖ ≤ 1 := by simp; norm_num
  have c2 : ‖(-(1 / 2) : ℂ)‖ ≤ 1 := by simp; norm_num
  have y0 (i : Fin 3) : 0 ≤ (1 + ‖a i‖)⁻¹ := by positivity
  have y1 (i : Fin 3) : (1 + ‖a i‖)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [norm_nonneg (a i)])
  have up (i : Fin 3) : C * (1 + ‖a i‖)⁻¹ ≤ C ^ 2 * (1 + ‖a i‖)⁻¹ :=
    mul_le_mul_of_nonneg_right (by nlinarith) (y0 i)
  rw [lineVertex]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ => C ^ 6 * ∏ j, (1 + ‖a j‖)⁻¹) fun j _ => ?_).trans_eq (by simp; ring))
  refine (word_norm ν (b := fun i => C ^ 2 * (1 + ‖a i‖)⁻¹) fun i => ?_).trans_eq
    (by rw [Fin.prod_univ_three]; ring)
  split_ifs with h h'
  · exact (H i _ c1).trans (up i)
  · exact (H i _ c2).trans (up i)
  · obtain rfl : i = j := le_antisymm (not_lt.1 h') (not_lt.1 h)
    have s1 := (norm_mul_le (electronAt (constPath κ a i) ((1 / 2 : ℂ) • q))
      (Dirac.gamma μ)).trans (mul_le_mul (H i _ c1) (gamma_norm_le μ) (norm_nonneg _)
        (mul_nonneg hC0 (y0 i)))
    refine (norm_mul_le _ _).trans ((mul_le_mul s1 (H i _ c2) (norm_nonneg _)
      (by have := y0 i; positivity)).trans ?_)
    have := mul_le_mul_of_nonneg_left (y1 i) (mul_nonneg (sq_nonneg C) (y0 i))
    calc _ = C ^ 2 * (1 + ‖a i‖)⁻¹ * (1 + ‖a i‖)⁻¹ := by ring
      _ ≤ _ := by rwa [mul_one] at this

end Norms

/-! ### Holomorphy in the transfer -/

private theorem diff_mulEntry {A B : ℂ → Spin} {t : ℂ}
    (hA : ∀ i j, DifferentiableAt ℂ (fun s => A s i j) t)
    (hB : ∀ i j, DifferentiableAt ℂ (fun s => B s i j) t) (i j : Fin 4) :
    DifferentiableAt ℂ (fun s => (A s * B s) i j) t := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun l _ => (hA i l).fun_mul (hB l j)

private theorem differentiableAt_electronAt {z : Fin 4 → ℂ} (b : Fin 3) (c : ℂ) {t : ℂ}
    (h : denAt z (c • transfer b t) ≠ 0) (α β : Fin 4) :
    DifferentiableAt ℂ (fun t => electronAt z (c • transfer b t) α β) t := by
  have hc (μ : Fin 4) : Differentiable ℂ fun t : ℂ => (restE 1 - z + c • transfer b t) μ := by
    simp only [transfer, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (differentiable_const _).fun_add
      ((differentiable_id.fun_mul (differentiable_const _)).const_mul _)
  have h1 : Differentiable ℂ fun t : ℂ => denAt z (c • transfer b t) := by
    unfold denAt sqC
    exact (Differentiable.fun_sum fun μ _ => (hc μ).fun_pow 2).add_const _
  have h2 : Differentiable ℂ fun t : ℂ => numE 1 (restE 1 - z + c • transfer b t) α β := by
    simp only [numE, slashE, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply]
    refine (differentiable_const _).fun_sub (Differentiable.fun_sum fun μ _ => ?_)
    exact (hc μ).smul_const _
  exact ((h1 t).fun_inv h).fun_mul (h2 t)

private theorem differentiableAt_lineVertex {z : Fin 3 → Fin 4 → ℂ} (ν : Fin 4 → Fin 4) (b : Fin 3)
    {t : ℂ} (h1 : ∀ j, denAt (z j) ((1 / 2 : ℂ) • transfer b t) ≠ 0)
    (h2 : ∀ j, denAt (z j) (-(1 / 2 : ℂ) • transfer b t) ≠ 0) (μ α β : Fin 4) :
    DifferentiableAt ℂ (fun t => lineVertex z ν (transfer b t) μ α β) t := by
  have d1 (j) := differentiableAt_electronAt b _ (h1 j)
  have d2 (j) := differentiableAt_electronAt b _ (h2 j)
  have c (A : Spin) (i j : Fin 4) : DifferentiableAt ℂ (fun _ : ℂ => A i j) t :=
    differentiableAt_const _
  simp only [lineVertex, Matrix.sum_apply]
  refine DifferentiableAt.fun_sum fun j _ => ?_
  have hX (i : Fin 3) (α β : Fin 4) : DifferentiableAt ℂ (fun t =>
      (if i < j then electronAt (z i) ((1 / 2 : ℂ) • transfer b t)
        else if j < i then electronAt (z i) (-(1 / 2 : ℂ) • transfer b t)
        else electronAt (z j) ((1 / 2 : ℂ) • transfer b t) * Dirac.gamma μ *
          electronAt (z j) (-(1 / 2 : ℂ) • transfer b t)) α β) t := by
    split_ifs
    · exact d1 i α β
    · exact d2 i α β
    · exact diff_mulEntry (diff_mulEntry (d1 j) (c _)) (d2 j) α β
  exact diff_mulEntry (diff_mulEntry (diff_mulEntry (diff_mulEntry (diff_mulEntry (diff_mulEntry
    (c _) (hX 0)) (c _)) (hX 1)) (c _)) (hX 2)) (c _) α β

/-! ### Measurability -/

private theorem measurable_mulEntry {X : Type*} [MeasurableSpace X] {A B : X → Spin}
    (hA : ∀ i j, Measurable fun x => A x i j) (hB : ∀ i j, Measurable fun x => B x i j)
    (i j : Fin 4) : Measurable fun x => (A x * B x) i j := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun l _ => (hA i l).mul (hB l j)

private theorem measurable_electronAt (κ : Fin 3 → ℝ) (j : Fin 3) (q : Fin 4 → ℂ) (α β : Fin 4) :
    Measurable fun a => electronAt (constPath κ a j) q α β := by
  have h (μ : Fin 4) : Measurable fun a => constPath κ a j μ :=
    (measurable_pi_apply μ).comp ((measurable_pi_apply j).comp (measurable_constPath κ))
  simp only [electronAt, numE, slashE, sqC, Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply,
    Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  fun_prop

theorem measurable_lineVertex (κ : Fin 3 → ℝ) (ν : Fin 4 → Fin 4) (q : Fin 4 → ℂ)
    (μ α β : Fin 4) : Measurable fun a => lineVertex (constPath κ a) ν q μ α β := by
  have c (A : Spin) (i j : Fin 4) : Measurable fun _ : Fin 3 → Fin 4 → ℝ => A i j :=
    measurable_const
  simp only [lineVertex, Matrix.sum_apply]
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  have hX (i : Fin 3) (α β : Fin 4) : Measurable fun a =>
      (if i < j then electronAt (constPath κ a i) ((1 / 2 : ℂ) • q)
        else if j < i then electronAt (constPath κ a i) (-(1 / 2 : ℂ) • q)
        else electronAt (constPath κ a j) ((1 / 2 : ℂ) • q) * Dirac.gamma μ *
          electronAt (constPath κ a j) (-(1 / 2 : ℂ) • q)) α β := by
    split_ifs
    · exact measurable_electronAt κ i _ α β
    · exact measurable_electronAt κ i _ α β
    · exact measurable_mulEntry (measurable_mulEntry (measurable_electronAt κ j _) (c _))
        (measurable_electronAt κ j _) α β
  exact measurable_mulEntry (measurable_mulEntry (measurable_mulEntry (measurable_mulEntry
    (measurable_mulEntry (measurable_mulEntry (c _) (hX 0)) (c _)) (hX 1)) (c _)) (hX 2))
    (c _) α β

/-! ### The projection under the integral -/

/-- A factor of the integrand with the bound of the four photons and the loop. -/
structure Weight (w : (Fin 4 → Fin 4) → (Fin 3 → Fin 4 → ℝ) → ℂ) : Prop where
  measurable : ∀ ν, Measurable (w ν)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ ν a,
    ‖w ν a‖ ≤ C * ((∏ j, ((1 + ‖realPhoton a j‖) ^ 4)⁻¹) * (1 + ‖realPhoton a‖) ^ 4)

/-- The integrand with the open line at the transfer `q`. -/
@[expose] noncomputable def vertexKer (w : (Fin 4 → Fin 4) → (Fin 3 → Fin 4 → ℝ) → ℂ)
    (κ : Fin 3 → ℝ) (q : Fin 4 → ℂ) (μ : Fin 4) (a : Fin 3 → Fin 4 → ℝ) : Spin :=
  ∑ ν, w ν a • lineVertex (constPath κ a) ν q μ

private theorem vertexKer_apply (w : (Fin 4 → Fin 4) → (Fin 3 → Fin 4 → ℝ) → ℂ) (κ : Fin 3 → ℝ)
    (q : Fin 4 → ℂ) (μ α β : Fin 4) (a : Fin 3 → Fin 4 → ℝ) : vertexKer w κ q μ a α β =
      ∑ ν, w ν a * lineVertex (constPath κ a) ν q μ α β := by
  simp [vertexKer, Matrix.sum_apply]

private theorem vertexKer_bound {w : (Fin 4 → Fin 4) → (Fin 3 → Fin 4 → ℝ) → ℂ} (hw : Weight w)
    {κ : Fin 3 → ℝ} {m : ℝ} (hm : 0 < m) (h0 : ∀ j, m ≤ κ j) (h1 : ∀ j, κ j ≤ 1 / 2) :
    ∃ C : ℝ, ∀ q : Fin 4 → ℂ, ‖q‖ ≤ m / 64 → ∀ μ α β a,
      ‖vertexKer w κ q μ a α β‖ ≤ C * plain a := by
  obtain ⟨C, hC, h⟩ := hw.bound
  refine ⟨256 * (C * (3 * (44 / m) ^ 6)), fun q hq μ α β a => ?_⟩
  rw [vertexKer_apply]
  have p0 : 0 ≤ (∏ j, ((1 + ‖realPhoton a j‖) ^ 4)⁻¹) * (1 + ‖realPhoton a‖) ^ 4 :=
    mul_nonneg (Finset.prod_nonneg fun j _ => by positivity) (by positivity)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ν _ => (norm_mul_le _ _).trans
    (mul_le_mul (h ν a) (lineVertex_plain a hm h0 h1 ν hq μ α β) (norm_nonneg _)
      (mul_nonneg hC p0))).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, plain]
  norm_num
  ring

private theorem measurable_vertexKer {w : (Fin 4 → Fin 4) → (Fin 3 → Fin 4 → ℝ) → ℂ}
    (hw : Weight w) (κ : Fin 3 → ℝ) (q : Fin 4 → ℂ) (μ α β : Fin 4) :
    Measurable fun a => vertexKer w κ q μ a α β := by
  simp only [vertexKer_apply]
  exact Finset.measurable_fun_sum _ fun ν _ =>
    (hw.measurable ν).mul (measurable_lineVertex κ ν q μ α β)

/-- **The projection goes under the integral.** The integral of the open line against a weight,
with its derivative in the momentum transfer, has the projection `∫ ∑ w lineProj`. -/
theorem seCovPauliValue_integral {w : (Fin 4 → Fin 4) → (Fin 3 → Fin 4 → ℝ) → ℂ} (hw : Weight w)
    {κ : Fin 3 → ℝ} (h0 : ∀ j, 0 < κ j) (h1 : ∀ j, κ j ≤ 1 / 2) :
    (∀ (b : Fin 3) (μ α β : Fin 4), DifferentiableAt ℝ (fun t : ℝ =>
      ∫ a, vertexKer w κ (castE (t • axis b)) μ a α β) 0) ∧
    seCovPauliValue (fun μ => Matrix.of fun α β => ∫ a, vertexKer w κ 0 μ a α β)
      (fun b μ => Matrix.of fun α β =>
        deriv (fun t : ℝ => ∫ a, vertexKer w κ (castE (t • axis b)) μ a α β) 0) =
      ∫ a, ∑ ν, w ν a * lineProj (constPath κ a) ν := by
  obtain ⟨m, hm, hmκ⟩ : ∃ m > 0, ∀ j, m ≤ κ j := by
    obtain ⟨i, hi⟩ := Finite.exists_min κ
    exact ⟨κ i, h0 i, hi⟩
  obtain ⟨C, bound⟩ := vertexKer_bound hw hm hmκ h1
  have small (c : ℂ) (hc : ‖c‖ ≤ 1) (b : Fin 3) {t : ℂ} (ht : t ∈ ball (0 : ℂ) (m / 64)) :
      ‖c • transfer b t‖ ≤ m / 64 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans
      ((transfer_norm b t).trans (mem_ball_zero_iff.1 ht).le)
  have dne (a : Fin 3 → Fin 4 → ℝ) (j : Fin 3) (c : ℂ) (hc : ‖c‖ ≤ 1) (b : Fin 3) {t : ℂ}
      (ht : t ∈ ball (0 : ℂ) (m / 64)) : denAt (constPath κ a j) (c • transfer b t) ≠ 0 := by
    have := denAt_low a hm (hmκ j) (h1 j) (small c hc b ht)
    refine norm_pos_iff.1 (lt_of_lt_of_le ?_ this)
    have : 0 < 1 + ‖a j‖ := by positivity
    positivity
  have c1 : ‖(1 / 2 : ℂ)‖ ≤ 1 := by simp; norm_num
  have c2 : ‖(-(1 / 2) : ℂ)‖ ≤ 1 := by simp; norm_num
  have dline (a : Fin 3 → Fin 4 → ℝ) (ν : Fin 4 → Fin 4) (b : Fin 3) (μ α β : Fin 4) {t : ℂ}
      (ht : t ∈ ball (0 : ℂ) (m / 64)) :
      DifferentiableAt ℂ (fun t => lineVertex (constPath κ a) ν (transfer b t) μ α β) t :=
    differentiableAt_lineVertex ν b (fun j => dne a j _ c1 b ht) (fun j => dne a j _ c2 b ht) μ α β
  have zero_mem : (0 : ℂ) ∈ ball (0 : ℂ) (m / 64) := mem_ball_self (by positivity)
  -- the derivative of the integral
  have key (b : Fin 3) (μ α β : Fin 4) := ThreeLoopD.i12_hasDerivAt_integral_of_holomorphic
    (F := fun t a => vertexKer w κ (transfer b t) μ a α β) (z₁ := 0) (R := m / 64) (by positivity)
    (b := fun a => C * plain a) (integrable_plain.const_mul C)
    (fun t _ => (measurable_vertexKer hw κ _ μ α β).aestronglyMeasurable)
    (.of_forall fun a t ht => bound _ (by simpa using small 1 (by simp) b ht) μ α β a)
    (.of_forall fun a t ht => by
      simp only [vertexKer_apply]
      exact (DifferentiableAt.fun_sum fun ν _ =>
        (dline a ν b μ α β ht).const_mul _).differentiableWithinAt)
  -- the pointwise derivative
  have point (b : Fin 3) (μ α β : Fin 4) (a : Fin 3 → Fin 4 → ℝ) :
      deriv (fun t : ℂ => vertexKer w κ (transfer b t) μ a α β) 0 = ∑ ν, w ν a *
        deriv (fun t : ℝ => lineVertex (constPath κ a) ν (castE (t • axis b)) μ α β) 0 := by
    have e (ν : Fin 4 → Fin 4) :
        deriv (fun t : ℝ => lineVertex (constPath κ a) ν (castE (t • axis b)) μ α β) 0 =
          deriv (fun t : ℂ => lineVertex (constPath κ a) ν (transfer b t) μ α β) 0 := by
      have h : HasDerivAt (fun t : ℂ => lineVertex (constPath κ a) ν (transfer b t) μ α β)
          (deriv (fun t : ℂ => lineVertex (constPath κ a) ν (transfer b t) μ α β) 0)
          ((0 : ℝ) : ℂ) := by
        rw [ofReal_zero]; exact (dline a ν b μ α β zero_mem).hasDerivAt
      have h' := h.comp_ofReal
      simp only [transfer_real] at h'
      exact h'.deriv
    simp only [vertexKer_apply, e]
    rw [deriv_fun_sum fun ν _ => (dline a ν b μ α β zero_mem).const_mul _]
    exact Finset.sum_congr rfl fun ν _ => deriv_const_mul _ (dline a ν b μ α β zero_mem)
  have real (b : Fin 3) (μ α β : Fin 4) : HasDerivAt (fun t : ℝ =>
      ∫ a, vertexKer w κ (castE (t • axis b)) μ a α β)
      (∫ a, deriv (fun t : ℂ => vertexKer w κ (transfer b t) μ a α β) 0) 0 := by
    have h := (key b μ α β).2
    rw [← ofReal_zero] at h
    have h' := h.comp_ofReal
    simp only [transfer_real, ofReal_zero] at h'
    exact h'
  refine ⟨fun b μ α β => (real b μ α β).differentiableAt, ?_⟩
  -- the projection is a linear form in the entries
  set G : (Fin 3 → Fin 4 → ℝ) → ProjIx → ℂ := fun a => Sum.elim
    (fun k => vertexKer w κ 0 k.1 a k.2.1 k.2.2)
    (fun k => deriv (fun t : ℂ => vertexKer w κ (transfer k.1 t) k.2.1 a k.2.2.1 k.2.2.2) 0)
    with hG
  have hGi (k : ProjIx) : Integrable fun a => G a k := by
    rcases k with ⟨μ, α, β⟩ | ⟨b, μ, α, β⟩
    · refine (integrable_plain.const_mul C).mono'
        (measurable_vertexKer hw κ 0 μ α β).aestronglyMeasurable (.of_forall fun a => ?_)
      exact bound 0 (by rw [norm_zero]; positivity) μ α β a
    · exact (key b μ α β).1
  have pt (a : Fin 3 → Fin 4 → ℝ) : seLin (G a) = ∑ ν, w ν a * lineProj (constPath κ a) ν := by
    have hz (j : Fin 3) := electronDen_ne a (h0 j) (h1 j)
    set g : (Fin 4 → Fin 4) → ProjIx → ℂ := fun ν => Sum.elim
      (fun k => lineVertex (constPath κ a) ν 0 k.1 k.2.1 k.2.2)
      (fun k => deriv (fun t : ℝ =>
        lineVertex (constPath κ a) ν (castE (t • axis k.1)) k.2.1 k.2.2.1 k.2.2.2) 0) with hg
    have e : G a = ∑ ν, w ν a • g ν := by
      funext k
      rw [Finset.sum_apply]
      rcases k with ⟨μ, α, β⟩ | ⟨b, μ, α, β⟩
      · exact vertexKer_apply w κ 0 μ α β a
      · exact point b μ α β a
    rw [e, map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_smul, smul_eq_mul]
    exact congrArg _ (seCovPauliValue_line hz ν)
  have fin := seLin_integral hGi
  simp only [pt] at fin
  rw [← fin]
  simp only [(real _ _ _ _).deriv]
  rfl

end QED.FourLoop.InnerLight

end
