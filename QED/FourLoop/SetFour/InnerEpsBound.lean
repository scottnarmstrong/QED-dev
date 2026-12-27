/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerEps
public import QED.FourLoop.SetFour.InnerTame
public import QED.Integration.SymanzikIntegrability

/-!
# Group IV(d): a majorant for the closed loop on the simplex

The integrand of the closed loop over the Feynman parameters is bounded by a multiple of
`edge x = ∏_j x_j ^ (-1/2)`, which is integrable over the simplex. The multiple does not depend on
the size of the photon momenta: if `A = ∑ x_j |w_j|²` for the line momenta `w_j` relative to their
mean, then `|w_j| ≤ (A / x_j) ^ (1/2)`, and the denominator is at least a multiple of `1 + A`. The
logarithms are bounded after the sum over the masses, whose coefficients have the sum zero.

* `integrableOn_edge`: the majorant is integrable;
* `norm_log_sub_le`: the difference of two logarithms;
* `exists_ringTermAt_le`: the bound for the sum over the masses.
-/

@[expose] public section

open Complex MeasureTheory Matrix
open QED.TotalProof.Lbl (gammaE numE slashE)
open QED.Integration.Feynman QED.Integration.TwoLoop

namespace QED.FourLoop.InnerLight

/-! ### The majorant -/

/-- The product of the inverse square roots of the four Feynman parameters. -/
noncomputable def edge (x : Fin 3 → ℝ) : ℝ := ∏ j, (√(weights x j))⁻¹

theorem edge_nonneg (x : Fin 3 → ℝ) : 0 ≤ edge x :=
  Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Real.sqrt_nonneg _)

private theorem point_eq (x : Fin 3 → ℝ) :
    simplexPoint x 3 = weights x 0 ∧ ∀ i : Fin 3, simplexPoint x i.castSucc = weights x i.succ := by
  refine ⟨?_, fun i => ?_⟩
  · rw [show (3 : Fin 4) = Fin.last 3 from rfl, simplexPoint_last]
    simp [weights]
  · rw [simplexPoint_castSucc]
    simp [weights]

private theorem simplex_eq : simplex = simplexSet 3 := by
  ext x
  rw [mem_simplexSet_iff (by norm_num), Fin.forall_fin_succ', and_comm]
  change _ ↔ 0 ≤ simplexPoint x 3 ∧ _
  simp only [(point_eq x).1, (point_eq x).2]
  simp [simplex, weights, and_comm]

theorem simplex_measurableSet : MeasurableSet simplex :=
  simplex_eq ▸ measurableSet_simplexSet 3

theorem integrableOn_edge : IntegrableOn edge simplex := by
  have h := integrableOn_prod_simplexPoint_rpow (m := 3) Finset.univ (s := 1 / 2) (by norm_num)
    (by norm_num)
  rw [← simplex_eq] at h
  refine IntegrableOn.congr_fun h (fun x hx => ?_) simplex_measurableSet
  have hw := weights_nonneg (x := x) hx
  have e (y : ℝ) (hy : 0 ≤ y) : y ^ (-(1 / 2) : ℝ) = (√y)⁻¹ := by
    rw [Real.rpow_neg hy, Real.sqrt_eq_rpow]
  have h3 := (point_eq x).1
  have h2 := (point_eq x).2
  rw [edge, Fin.prod_univ_castSucc, Fin.prod_univ_succ (fun j => (√(weights x j))⁻¹)]
  change (∏ i : Fin 3, simplexPoint x i.castSucc ^ (-(1 / 2) : ℝ)) *
    simplexPoint x 3 ^ (-(1 / 2) : ℝ) = _
  simp only [h3, h2, e _ (hw _)]
  ring

/-- Almost every point of the simplex has positive Feynman parameters. -/
theorem ae_weights_pos : ∀ᵐ x ∂(volume.restrict simplex), ∀ j, 0 < weights x j := by
  have h := ae_simplexPoint_ne_zero (m := 3) (by norm_num)
  filter_upwards [ae_restrict_mem simplex_measurableSet, ae_restrict_of_ae h] with x hx h j
  refine lt_of_le_of_ne (weights_nonneg (x := x) hx j) (Ne.symm ?_)
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [← (point_eq x).1]; exact h 3
  · rw [← (point_eq x).2]; exact h _

section Point

variable {x : Fin 3 → ℝ} (hx : ∀ j, 0 < weights x j)
include hx

theorem one_le_side (j : Fin 4) : 1 ≤ (√(weights x j))⁻¹ := by
  refine (one_le_inv₀ (Real.sqrt_pos.2 (hx j))).2 (Real.sqrt_le_one.2 ?_)
  rw [← weights_sum x]
  exact Finset.single_le_sum (fun i _ => (hx i).le) (Finset.mem_univ j)

theorem one_le_edge : 1 ≤ edge x := by
  rw [edge]
  exact Finset.prod_induction _ (fun y : ℝ => 1 ≤ y) (fun _ _ => one_le_mul_of_one_le_of_one_le)
    le_rfl fun j _ => one_le_side hx j

end Point

/-! ### Words -/

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing

private theorem spin_le {A : Spin} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ∑ j, ‖A i j‖ ≤ c) : ‖A‖ ≤ c := by
  lift c to NNReal using hc
  rw [Matrix.linfty_opNorm_def]
  refine NNReal.coe_le_coe.2 (Finset.sup_le fun i _ => ?_)
  have := h i
  rw [← NNReal.coe_le_coe]
  simpa using this

private theorem spin_trace (A : Spin) : ‖trace A‖ ≤ 4 * ‖A‖ := by
  have h (i : Fin 4) : ‖A i i‖ ≤ ‖A‖ := by
    have h : ∑ j, ‖A i j‖₊ ≤ ‖A‖₊ := by
      rw [Matrix.linfty_opNNNorm_def]
      exact Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i)
    have h1 := (Finset.single_le_sum (f := fun j => ‖A i j‖₊) (fun _ _ => zero_le)
      (Finset.mem_univ i)).trans h
    exact_mod_cast h1
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  simp

private theorem gamma_le (μ : Fin 4) : ‖gammaE μ‖ ≤ 1 := by
  refine spin_le zero_le_one fun i => ?_
  fin_cases μ <;> fin_cases i <;> simp [gammaE, QED.Dirac.gamma, Fin.sum_univ_four]

private theorem num_le (M : ℝ) (v : Fin 4 → ℂ) : ‖numE M v‖ ≤ |M| + 4 * ‖v‖ := by
  rw [numE]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine spin_le (abs_nonneg M) fun i => ?_
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp [apply_ite]
  · rw [slashE]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖v‖) fun μ _ => ?_).trans ?_)
    · rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (gamma_le μ)).trans (norm_le_pi_norm v μ)
    · simp

private theorem word_le {H S : Fin 4 → Spin} {p : Fin 4 → ℝ} (hH : ∀ j, ‖H j‖ ≤ 1)
    (hS : ∀ j, ‖S j‖ ≤ p j) : ‖ringWord H S‖ ≤ 4 * ∏ j, p j := by
  have hp (j : Fin 4) : 0 ≤ p j := (norm_nonneg _).trans (hS j)
  refine (spin_trace _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have step {A : Spin} {c : ℝ} (hc : 0 ≤ c) (hA : ‖A‖ ≤ c) (j : Fin 4) :
      ‖A * H j * S j‖ ≤ c * p j := by
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ (hS j) (norm_nonneg _) hc)
    refine (norm_mul_le _ _).trans ?_
    exact (mul_le_mul hA (hH j) (norm_nonneg _) hc).trans_eq (mul_one c)
  have h0 : ‖H 0 * S 0‖ ≤ p 0 := (norm_mul_le _ _).trans
    ((mul_le_mul (hH 0) (hS 0) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have h1 := step (hp 0) h0 1
  have h2 := step (mul_nonneg (hp 0) (hp 1)) h1 2
  have h3 := step (mul_nonneg (mul_nonneg (hp 0) (hp 1)) (hp 2)) h2 3
  rw [Fin.prod_univ_four]
  exact h3

private theorem word₂_le {H S : Fin 4 → Spin} {p : Fin 4 → ℝ} {q : ℝ} (_ : 1 ≤ q)
    (hp : ∀ j, 1 ≤ p j) (hH : ∀ j, ‖H j‖ ≤ 1) (hS : ∀ j, ‖S j‖ ≤ p j * q) :
    ‖ringWord₂ H S‖ ≤ 96 * (q ^ 2 * ∏ j, p j) := by
  have hP : 0 ≤ ∏ j, p j := Finset.prod_nonneg fun j _ => zero_le_one.trans (hp j)
  have key (i j : Fin 4) (hij : j ∈ Finset.Ioi i) (ν : Fin 4) :
      ‖ringWord H (Function.update (Function.update S i (gammaE ν)) j (gammaE ν))‖ ≤
        4 * (q ^ 2 * ∏ j, p j) := by
    refine (word_le (p := fun l => p l * if l = i ∨ l = j then 1 else q) hH fun l => ?_).trans_eq ?_
    · simp only [Function.update_apply]
      by_cases h1 : l = j
      · simpa [h1] using (gamma_le ν).trans (hp j)
      · by_cases h2 : l = i
        · simpa [h1, h2] using (gamma_le ν).trans (hp i)
        · simpa [h1, h2] using hS l
    · rw [Finset.prod_mul_distrib, mul_comm (q ^ 2)]
      congr 2
      rw [Finset.mem_Ioi] at hij
      fin_cases i <;> fin_cases j <;> simp_all [Fin.prod_univ_four] <;> ring
  rw [ringWord₂]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j hj => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun ν _ => key i j hj ν))).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fin.sum_univ_four]
  have h0 : (Finset.Ioi (0 : Fin 4)).card = 3 := by decide
  have h1 : (Finset.Ioi (1 : Fin 4)).card = 2 := by decide
  have h2 : (Finset.Ioi (2 : Fin 4)).card = 1 := by decide
  have h3 : (Finset.Ioi (3 : Fin 4)).card = 0 := by decide
  rw [h0, h1, h2, h3]
  push_cast
  ring

private theorem word₄_le {H : Fin 4 → Spin} (hH : ∀ j, ‖H j‖ ≤ 1) : ‖ringWord₄ H‖ ≤ 192 := by
  have key (μ ν ρ τ : Fin 4) :
      ‖ringWord H ![gammaE μ, gammaE ν, gammaE ρ, gammaE τ]‖ ≤ 4 := by
    refine (word_le (p := fun _ => 1) hH fun j => ?_).trans_eq (by simp)
    fin_cases j <;> exact gamma_le _
  rw [ringWord₄]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ν _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum (g := fun _ => (12 : ℝ)) fun τ _ => ?_)).trans_eq ?_)
  · have h1 := key ν ν τ τ
    have h2 := key ν τ ν τ
    have h3 := key ν τ τ ν
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    linarith
  · simp
    norm_num

/-! ### Logarithms -/

theorem norm_log_sub_le {a b : ℂ} {κ Δ : ℝ} (hκ : 0 < κ) (ha : κ ≤ ‖a‖) (hb : κ ≤ ‖b‖)
    (h : ‖a - b‖ ≤ Δ) : ‖log a - log b‖ ≤ Δ / κ + 2 * Real.pi := by
  have key {a b : ℂ} (ha : κ ≤ ‖a‖) (hb : κ ≤ ‖b‖) (h : ‖a - b‖ ≤ Δ) :
      Real.log ‖a‖ - Real.log ‖b‖ ≤ Δ / κ := by
    have ha0 := hκ.trans_le ha
    have hb0 := hκ.trans_le hb
    have hΔ := (norm_nonneg _).trans h
    rw [← Real.log_div ha0.ne' hb0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha0 hb0)).trans ?_
    have h1 := (norm_sub_norm_le a b).trans h
    rw [div_sub_one hb0.ne']
    exact div_le_div₀ hΔ h1 hκ hb
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · rw [sub_re, log_re, log_re, abs_le]
    exact ⟨by linarith [key hb ha (norm_sub_rev a b ▸ h)], key ha hb h⟩
  · rw [sub_im, log_im, log_im]
    refine (abs_sub _ _).trans ?_
    linarith [abs_arg_le_pi a, abs_arg_le_pi b]

/-! ### The bound -/

/-- The Feynman denominator of the mass `M` with the constant `s`. -/
noncomputable def denAt (s : ℂ) (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  s - 1 + ringDen o k x

/-- The part of the integrand without the logarithm. -/
private theorem rational_le {M B A κ : ℝ} {D : ℂ} {o : Fin 4 → Fin 4} {k : Fin 4 → Fin 4 → ℂ}
    {ν : Fin 4 → Fin 4} {x : Fin 3 → ℝ} (hx : ∀ j, 0 < weights x j) (hA : 0 ≤ A) (hκ : 0 < κ)
    (hB : 0 ≤ B) (hD : κ * (1 + A) ≤ ‖D‖)
    (hP : ∀ j, ‖ringMom o k j - ringMean o k (weights x)‖ ≤
      B * (1 + √A) * (√(weights x j))⁻¹) :
    let H := fun j => gammaE (ν (o j))
    let S := fun j => numE M (ringMom o k j - ringMean o k (weights x))
    ‖ringWord H S / D ^ 2 + ringWord₂ H S / (2 * D)‖ ≤
      (16 * (1 + |M| + 4 * B) ^ 4 / κ ^ 2 + 96 * (1 + |M| + 4 * B) ^ 4 / κ) * edge x := by
  intro H S
  set N := 1 + |M| + 4 * B with hN
  have hN1 : 1 ≤ N := by have := abs_nonneg M; simp only [hN]; linarith
  set q := 1 + √A with hq
  have hs := Real.sqrt_nonneg A
  have hq1 : 1 ≤ q := by simp only [hq]; linarith
  have hq2 : q ^ 2 ≤ 2 * (1 + A) := by
    have := Real.sq_sqrt hA
    nlinarith [sq_nonneg (1 - √A)]
  have hE := edge_nonneg x
  have hH (j : Fin 4) : ‖H j‖ ≤ 1 := gamma_le _
  have hl (j : Fin 4) := one_le_side hx j
  have hS (j : Fin 4) : ‖S j‖ ≤ N * (√(weights x j))⁻¹ * q := by
    refine (num_le _ _).trans ?_
    have h1 := hP j
    have h2 : 1 ≤ q * (√(weights x j))⁻¹ := one_le_mul_of_one_le_of_one_le hq1 (hl j)
    have h3 := mul_le_mul_of_nonneg_left h2 (add_nonneg zero_le_one (abs_nonneg M))
    calc |M| + 4 * ‖ringMom o k j - ringMean o k (weights x)‖
        ≤ (1 + |M|) * (q * (√(weights x j))⁻¹) + 4 * (B * q * (√(weights x j))⁻¹) := by linarith
      _ = _ := by rw [hN]; ring
  have e1 : ∏ j, (N * (√(weights x j))⁻¹) = N ^ 4 * edge x := by
    rw [Finset.prod_mul_distrib, edge]; simp
  have e2 : ∏ j, (N * (√(weights x j))⁻¹ * q) = q ^ 4 * (N ^ 4 * edge x) := by
    rw [Finset.prod_mul_distrib, e1]; simp [mul_comm]
  have w0 := word_le hH hS
  have w2 := word₂_le hq1 (fun j => one_le_mul_of_one_le_of_one_le hN1 (hl j)) hH hS
  rw [e2] at w0
  rw [e1] at w2
  have hA1 : 0 < 1 + A := by linarith
  have hD0 : 0 < κ * (1 + A) := by positivity
  have hD1 := hD0.trans_le hD
  have hF : 0 ≤ N ^ 4 * edge x := by positivity
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_div, norm_pow, norm_mul, Complex.norm_ofNat, add_mul]
  refine add_le_add ?_ ?_
  · rw [div_le_iff₀ (by positivity)]
    have h4 : q ^ 4 ≤ 4 * (1 + A) ^ 2 := by
      calc q ^ 4 = (q ^ 2) ^ 2 := by ring
        _ ≤ (2 * (1 + A)) ^ 2 := pow_le_pow_left₀ (by positivity) hq2 2
        _ = _ := by ring
    have h5 := pow_le_pow_left₀ hD0.le hD 2
    calc _ ≤ 4 * (4 * (1 + A) ^ 2 * (N ^ 4 * edge x)) := w0.trans (by gcongr)
      _ = 16 * N ^ 4 / κ ^ 2 * edge x * (κ * (1 + A)) ^ 2 := by field_simp; ring
      _ ≤ _ := by gcongr
  · rw [div_le_iff₀ (by positivity)]
    calc _ ≤ 96 * (2 * (1 + A) * (N ^ 4 * edge x)) := w2.trans (by gcongr)
      _ = 96 * N ^ 4 / κ * edge x * (2 * (κ * (1 + A))) := by field_simp
      _ ≤ _ := by gcongr

/-- **The bound of the integrand of the closed loop** after the sum over the masses. The bound does
not depend on the momenta. -/
theorem exists_ringTermAt_le {ι : Type*} [Fintype ι] (c M : ι → ℝ) (hc : ∑ f, c f = 0) {B κ : ℝ}
    (hB : 0 ≤ B) (hκ : 0 < κ) : ∃ K, 0 ≤ K ∧ ∀ (r : ℂ) (o : Fin 4 → Fin 4)
      (k : Fin 4 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4) (x : Fin 3 → ℝ) (A : ℝ),
      (∀ j, 0 < weights x j) → 0 ≤ A →
      (∀ f, κ * (1 + A) ≤ ‖denAt ((M f ^ 2 : ℝ) - r) o k (weights x)‖) →
      (∀ j, ‖ringMom o k j - ringMean o k (weights x)‖ ≤ B * (1 + √A) * (√(weights x j))⁻¹) →
      ‖∑ f, (c f : ℂ) * ringTermAt (M f) ((M f ^ 2 : ℝ) - r) o k ν (weights x)‖ ≤ K * edge x := by
  set T := fun f => 16 * (1 + |M f| + 4 * B) ^ 4 / κ ^ 2 + 96 * (1 + |M f| + 4 * B) ^ 4 / κ
  set L := (∑ f, M f ^ 2) / κ + 2 * Real.pi
  have hT (f : ι) : 0 ≤ T f := by positivity
  have hL : 0 ≤ L := by positivity
  refine ⟨∑ f, |c f| * (T f + L * 48), Finset.sum_nonneg fun f _ => by have := hT f; positivity, ?_⟩
  intro r o k ν x A hx hA hD hP
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨g⟩⟩
  · simp
  set D := fun f => denAt ((M f ^ 2 : ℝ) - r) o k (weights x) with hDdef
  set H := fun j => gammaE (ν (o j))
  set S := fun f j => numE (M f) (ringMom o k j - ringMean o k (weights x))
  have hD' (f : ι) : κ ≤ ‖D f‖ := le_trans (by nlinarith) (hD f)
  have hlog (f : ι) : ‖log (D f) - log (D g)‖ ≤ L := by
    refine norm_log_sub_le hκ (hD' f) (hD' g) ?_
    have e : D f - D g = ((M f ^ 2 - M g ^ 2 : ℝ) : ℂ) := by
      simp only [hDdef, denAt]; push_cast; ring
    have h1 (f : ι) : M f ^ 2 ≤ ∑ f, M f ^ 2 :=
      Finset.single_le_sum (f := fun f => M f ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ f)
    rw [e, norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h1 f, h1 g, sq_nonneg (M f), sq_nonneg (M g)]
  have hc' : ∑ f, (c f : ℂ) = 0 := by exact_mod_cast hc
  have e : ∑ f, (c f : ℂ) * ringTermAt (M f) ((M f ^ 2 : ℝ) - r) o k ν (weights x) =
      ∑ f, (c f : ℂ) * ((ringWord H (S f) / D f ^ 2 + ringWord₂ H (S f) / (2 * D f)) -
        (log (D f) - log (D g)) / 4 * ringWord₄ H) := by
    have h0 : ∑ f, (c f : ℂ) * (log (D g) / 4 * ringWord₄ H) = 0 := by
      rw [← Finset.sum_mul, hc', zero_mul]
    rw [← add_zero (∑ f, (c f : ℂ) * ringTermAt _ _ _ _ _ _), ← h0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [ringTermAt, D, H, S, denAt]
    ring
  rw [e, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  rw [norm_mul, norm_real, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
  rw [add_mul]
  refine add_le_add (rational_le hx hA hκ hB (hD f) hP) ?_
  have h4 : ‖ringWord₄ H‖ ≤ 192 := word₄_le fun j => gamma_le _
  rw [norm_mul, norm_div, Complex.norm_ofNat]
  calc _ ≤ L / 4 * 192 := by have := hlog f; gcongr
    _ = L * 48 * 1 := by ring
    _ ≤ _ := by have := one_le_edge hx; gcongr

end QED.FourLoop.InnerLight

end
