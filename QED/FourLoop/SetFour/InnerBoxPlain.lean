/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerTame
public import QED.FourLoop.SetFourA.Num.BoundHolo

/-!
# Group IV(d): the light-by-light tensor as a function of the momenta

* `measurable_box`: the tensor is a measurable function of the four momenta, for all complex
  momenta;
* `box_plain`: on the set `Wide` it is at most a constant times `(1 + ‖k‖) ^ 4`;
* `differentiableAt_box`: it is holomorphic near every point of `Wide`.

The bound counts the powers of the numerators only. It does not show that the tensor vanishes with
a photon momentum, and it is not the best power. It is enough at a positive photon mass.
-/

public section

open Complex MeasureTheory Matrix Set Topology
open QED.TotalProof.Lbl (gammaE slashE numE)

namespace QED.FourLoop.InnerLight

/-! ### Norms of spin matrices -/

section Norms

open scoped Matrix.Norms.Operator

theorem spin_norm_le {A : Spin} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ∑ j, ‖A i j‖ ≤ c) : ‖A‖ ≤ c := by
  lift c to NNReal using hc
  rw [Matrix.linfty_opNorm_def]
  refine NNReal.coe_le_coe.2 (Finset.sup_le fun i _ => ?_)
  have := h i
  rw [← NNReal.coe_le_coe]
  simpa using this

theorem spin_entry_le (A : Spin) (i j : Fin 4) : ‖A i j‖ ≤ ‖A‖ := by
  have h : ∑ j, ‖A i j‖₊ ≤ ‖A‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i)
  have h1 := (Finset.single_le_sum (f := fun j => ‖A i j‖₊) (fun _ _ => zero_le)
    (Finset.mem_univ j)).trans h
  exact_mod_cast h1

theorem spin_trace_le (A : Spin) : ‖trace A‖ ≤ 4 * ‖A‖ := by
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => spin_entry_le A i i).trans ?_)
  simp

theorem gammaE_norm_le (μ : Fin 4) : ‖gammaE μ‖ ≤ 1 := by
  refine spin_norm_le zero_le_one fun i => ?_
  fin_cases μ <;> fin_cases i <;> simp [gammaE, QED.Dirac.gamma, Fin.sum_univ_four]

theorem slashE_norm_le (v : Fin 4 → ℂ) : ‖slashE v‖ ≤ 4 * ‖v‖ := by
  rw [slashE]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖v‖) fun μ _ => ?_).trans ?_)
  · rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (gammaE_norm_le μ)).trans (norm_le_pi_norm v μ)
  · simp

theorem numE_norm_le (v : Fin 4 → ℂ) : ‖numE 1 v‖ ≤ 1 + 4 * ‖v‖ := by
  rw [numE]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (slashE_norm_le v))
  simp

theorem ringWord_norm_le {H S : Fin 4 → Spin} {P : ℝ} (hP : 0 ≤ P) (hH : ∀ j, ‖H j‖ ≤ 1)
    (hS : ∀ j, ‖S j‖ ≤ P) : ‖ringWord H S‖ ≤ 4 * P ^ 4 := by
  refine (spin_trace_le _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have step {A : Spin} {c : ℝ} (hc : 0 ≤ c) (hA : ‖A‖ ≤ c) (j : Fin 4) :
      ‖A * H j * S j‖ ≤ c * P := by
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ (hS j) (norm_nonneg _) hc)
    refine (norm_mul_le _ _).trans ?_
    nlinarith [norm_nonneg A, norm_nonneg (H j), hH j]
  have h0 : ‖H 0 * S 0‖ ≤ P := by
    refine (norm_mul_le _ _).trans ?_
    nlinarith [norm_nonneg (S 0), norm_nonneg (H 0), hH 0, hS 0]
  have := step (by positivity) (step (by positivity) (step hP h0 1) 2) 3
  refine this.trans_eq (by ring)

end Norms

/-! ### The integrand -/

/-- The integrand of the tensor over the Feynman parameters. -/
private noncomputable def boxTerm (k : Fin 4 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4) (x : Fin 3 → ℝ) :
    ℂ :=
  ∑ σ : Equiv.Perm (Fin 3),
    (ringTerm (order σ) k ν (weights x) - ringTerm (order σ) 0 ν (weights x))

private noncomputable def lineNum (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (x : Fin 4 → ℝ)
    (j : Fin 4) : Spin := numE 1 (ringMom o k j - ringMean o k x)

private theorem continuous_weights : Continuous weights := by
  refine continuous_pi fun j => Fin.cases ?_ (fun i => ?_) j
  · simp only [weights, Fin.cons_zero]; fun_prop
  · simp only [weights, Fin.cons_succ]; fun_prop

private theorem continuous_ringMom (o : Fin 4 → Fin 4) (j : Fin 4) :
    Continuous fun p : (Fin 4 → Fin 4 → ℂ) × (Fin 4 → ℝ) => ringMom o p.1 j := by
  unfold ringMom; fun_prop

private theorem continuous_ringMean (o : Fin 4 → Fin 4) :
    Continuous fun p : (Fin 4 → Fin 4 → ℂ) × (Fin 4 → ℝ) => ringMean o p.1 p.2 := by
  unfold ringMean ringMom; fun_prop

private theorem continuous_lineNum (o : Fin 4 → Fin 4) (j : Fin 4) :
    Continuous fun p : (Fin 4 → Fin 4 → ℂ) × (Fin 4 → ℝ) => lineNum o p.1 p.2 j := by
  have h := (continuous_ringMom o j).sub (continuous_ringMean o)
  simp only [lineNum, numE, slashE]
  exact continuous_const.sub (continuous_finsetSum _ fun μ _ =>
    ((continuous_apply μ).comp h).smul continuous_const)

private theorem continuous_ringDen (o : Fin 4 → Fin 4) :
    Continuous fun p : (Fin 4 → Fin 4 → ℂ) × (Fin 4 → ℝ) => ringDen o p.1 p.2 := by
  unfold ringDen sqC ringMean ringMom; fun_prop

private theorem continuous_ringWord {X : Type*} [TopologicalSpace X] (H : Fin 4 → Spin)
    {S : X → Fin 4 → Spin} (h : ∀ j, Continuous fun p => S p j) :
    Continuous fun p => ringWord H (S p) := by
  unfold ringWord; fun_prop

private theorem continuous_ringWord₂ {X : Type*} [TopologicalSpace X] (H : Fin 4 → Spin)
    {S : X → Fin 4 → Spin} (h : ∀ j, Continuous fun p => S p j) :
    Continuous fun p => ringWord₂ H (S p) := by
  unfold ringWord₂
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun ν _ => continuous_ringWord H fun l => ?_
  simp only [Function.update_apply]
  split_ifs
  · exact continuous_const
  · exact continuous_const
  · exact h l

private theorem ringTerm_eq (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4)
    (x : Fin 4 → ℝ) : ringTerm o k ν x =
      ringWord (fun j => gammaE (ν (o j))) (lineNum o k x) / ringDen o k x ^ 2 +
        ringWord₂ (fun j => gammaE (ν (o j))) (lineNum o k x) / (2 * ringDen o k x) -
          Complex.log (ringDen o k x) / 4 * ringWord₄ fun j => gammaE (ν (o j)) := rfl

private theorem measurable_ringTerm (o : Fin 4 → Fin 4) (ν : Fin 4 → Fin 4) :
    Measurable fun p : (Fin 4 → Fin 4 → ℂ) × (Fin 4 → ℝ) => ringTerm o p.1 ν p.2 := by
  have hD := (continuous_ringDen o).measurable
  have h0 := (continuous_ringWord (fun j => gammaE (ν (o j)))
    (S := fun p : (Fin 4 → Fin 4 → ℂ) × (Fin 4 → ℝ) => lineNum o p.1 p.2)
    (continuous_lineNum o)).measurable
  have h2 := (continuous_ringWord₂ (fun j => gammaE (ν (o j)))
    (S := fun p : (Fin 4 → Fin 4 → ℂ) × (Fin 4 → ℝ) => lineNum o p.1 p.2)
    (continuous_lineNum o)).measurable
  simp only [ringTerm_eq]
  exact ((h0.div (hD.pow_const 2)).add (h2.div (hD.const_mul 2))).sub
    ((hD.clog.div_const 4).mul_const _)

private theorem measurable_boxTerm (ν : Fin 4 → Fin 4) :
    Measurable fun p : (Fin 4 → Fin 4 → ℂ) × (Fin 3 → ℝ) => boxTerm p.1 ν p.2 := by
  have hw := continuous_weights.measurable
  have h1 (σ : Equiv.Perm (Fin 3)) : Measurable fun p : (Fin 4 → Fin 4 → ℂ) × (Fin 3 → ℝ) =>
      ringTerm (order σ) p.1 ν (weights p.2) :=
    (measurable_ringTerm (order σ) ν).comp
      (f := fun p : (Fin 4 → Fin 4 → ℂ) × (Fin 3 → ℝ) => (p.1, weights p.2))
      (measurable_fst.prodMk (hw.comp measurable_snd))
  have h2 (σ : Equiv.Perm (Fin 3)) : Measurable fun p : (Fin 4 → Fin 4 → ℂ) × (Fin 3 → ℝ) =>
      ringTerm (order σ) 0 ν (weights p.2) :=
    (measurable_ringTerm (order σ) ν).comp
      (f := fun p : (Fin 4 → Fin 4 → ℂ) × (Fin 3 → ℝ) => (0, weights p.2))
      (measurable_const.prodMk (hw.comp measurable_snd))
  simp only [boxTerm]
  exact Finset.measurable_fun_sum _ fun σ _ => (h1 σ).sub (h2 σ)

/-- The tensor is a measurable function of all complex momenta. -/
theorem measurable_box (ν : Fin 4 → Fin 4) : Measurable fun k => box k ν :=
  ((measurable_boxTerm ν).stronglyMeasurable.integral_prod_right
    (ν := volume.restrict simplex)).measurable

theorem measurable_path : Measurable path := by
  refine measurable_pi_iff.2 fun μ => Fin.cases ?_ (fun l => ?_) μ
  · simp only [path, Fin.cons_zero, spaceNorm]; fun_prop
  · simp only [path, Fin.cons_succ]; fun_prop

theorem measurable_photon : Measurable photon := by
  refine measurable_pi_iff.2 fun j => ?_
  fin_cases j <;> simp only [photon] <;> dsimp <;> fun_prop

/-- The tensor on the shifted path is a measurable function of the momenta. -/
theorem box_measurable (ν : Fin 4 → Fin 4) :
    Measurable fun a : Fin 3 → Fin 4 → ℝ => box (photon fun j => path (a j)) ν :=
  (measurable_box ν).comp (measurable_photon.comp
    (measurable_pi_iff.2 fun j => measurable_path.comp (measurable_pi_apply j)))

/-! ### The bound -/

private theorem weights_le_one {x : Fin 3 → ℝ} (hx : x ∈ simplex) (j : Fin 4) :
    weights x j ≤ 1 := by
  rw [← weights_sum x]
  exact Finset.single_le_sum (fun i _ => weights_nonneg hx i) (Finset.mem_univ j)

private theorem ringMom_norm_le (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (j : Fin 4) :
    ‖ringMom o k j‖ ≤ 4 * ‖k‖ := by
  rw [ringMom, norm_neg]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => norm_le_pi_norm k (o s)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)

private theorem ringMean_norm_le (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) {x : Fin 3 → ℝ}
    (hx : x ∈ simplex) : ‖ringMean o k (weights x)‖ ≤ 16 * ‖k‖ := by
  rw [ringMean]
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (g := fun _ => 4 * ‖k‖) fun j _ => ?_).trans_eq ?_)
  · rw [norm_smul, norm_real, Real.norm_of_nonneg (weights_nonneg hx j)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (weights_le_one hx j)).trans
      (ringMom_norm_le o k j)
  · simp; ring

private theorem sqC_norm_le (v : Fin 4 → ℂ) : ‖sqC v‖ ≤ 4 * ‖v‖ ^ 2 := by
  rw [sqC]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖v‖ ^ 2) fun μ _ => ?_).trans
    (by simp))
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v μ) 2

private theorem ringDen_norm_le (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) {x : Fin 3 → ℝ}
    (hx : x ∈ simplex) : ‖ringDen o k (weights x)‖ ≤ 1280 * (1 + ‖k‖) ^ 4 := by
  have h1 : ‖∑ j, (weights x j : ℂ) * sqC (ringMom o k j)‖ ≤ 256 * ‖k‖ ^ 2 := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ => 64 * ‖k‖ ^ 2) fun j _ => ?_).trans_eq (by simp; ring))
    rw [norm_mul, norm_real, Real.norm_of_nonneg (weights_nonneg hx j)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (weights_le_one hx j)).trans
      ((sqC_norm_le _).trans ?_)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (ringMom_norm_le o k j) 2]
  have h2 : ‖sqC (ringMean o k (weights x))‖ ≤ 1024 * ‖k‖ ^ 2 := by
    refine (sqC_norm_le _).trans ?_
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (ringMean_norm_le o k hx) 2]
  have h3 : ‖ringDen o k (weights x)‖ ≤ 1 + 256 * ‖k‖ ^ 2 + 1024 * ‖k‖ ^ 2 := by
    rw [ringDen]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) h2)
    exact add_le_add norm_one.le h1
  have h0 := norm_nonneg k
  nlinarith [pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 2]

private theorem log_norm_le {D : ℂ} (h : 5 / 32 ≤ D.re) : ‖Complex.log D‖ ≤ ‖D‖ + 11 := by
  have hD : 5 / 32 ≤ ‖D‖ := h.trans (re_le_norm D)
  have hp : 0 < ‖D‖ := by linarith
  have h1 : |Real.log ‖D‖| ≤ ‖D‖ + 32 / 5 := by
    rw [abs_le]
    constructor
    · have a := Real.one_sub_inv_le_log_of_pos hp
      have b : ‖D‖⁻¹ ≤ 32 / 5 := by
        rw [inv_le_comm₀ hp (by norm_num)]; norm_num; linarith
      linarith
    · have := Real.log_le_sub_one_of_pos hp
      linarith
  have h2 := (norm_le_abs_re_add_abs_im (Complex.log D))
  rw [log_re, log_im] at h2
  have h3 := abs_arg_le_pi D
  have h4 := Real.pi_le_four
  linarith

open scoped Matrix.Norms.Operator in
private theorem ringTerm_norm_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (o ν : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (x : Fin 3 → ℝ),
      x ∈ simplex → 5 / 32 ≤ (ringDen o k (weights x)).re →
      ‖ringTerm o k ν (weights x)‖ ≤ C * (1 + ‖k‖) ^ 4 := by
  refine ⟨4 * 80 ^ 4 * (32 / 5) ^ 2 + 256 * 80 ^ 4 * (32 / 5) + 1291 * 192, by norm_num,
    fun o ν k x hx hD => ?_⟩
  set H : Fin 4 → Spin := fun j => gammaE (ν (o j)) with hH
  set P : ℝ := 80 * (1 + ‖k‖) with hP
  have hk := norm_nonneg k
  have hP1 : 1 ≤ P := by rw [hP]; linarith
  have hP0 : 0 ≤ P := zero_le_one.trans hP1
  have h1 (j : Fin 4) : ‖H j‖ ≤ 1 := gammaE_norm_le _
  have hS (j : Fin 4) : ‖lineNum o k (weights x) j‖ ≤ P := by
    refine (numE_norm_le _).trans ?_
    have := (norm_sub_le _ _).trans (add_le_add (ringMom_norm_le o k j) (ringMean_norm_le o k hx))
    rw [hP]
    linarith
  have n0 := ringWord_norm_le hP0 h1 hS
  have n2 : ‖ringWord₂ H (lineNum o k (weights x))‖ ≤ 256 * P ^ 4 := by
    have b (i j ν' : Fin 4) : ‖ringWord H (Function.update (Function.update
        (lineNum o k (weights x)) i (gammaE ν')) j (gammaE ν'))‖ ≤ 4 * P ^ 4 := by
      refine ringWord_norm_le hP0 h1 fun l => ?_
      simp only [Function.update_apply]
      split_ifs
      · exact (gammaE_norm_le _).trans hP1
      · exact (gammaE_norm_le _).trans hP1
      · exact hS l
    have b' (i j : Fin 4) := (norm_sum_le Finset.univ fun ν' => ringWord H (Function.update
      (Function.update (lineNum o k (weights x)) i (gammaE ν')) j (gammaE ν'))).trans
      (Finset.sum_le_sum fun ν' _ => b i j ν')
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => 64 * P ^ 4)
      fun i _ => ?_).trans_eq (by simp; ring))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => b' i j).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hc : ((Finset.Ioi i).card : ℝ) ≤ 4 := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
    have := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ ((4 : ℕ) : ℝ) * (4 * P ^ 4))
    refine this.trans_eq (by push_cast; ring)
  have n4 : ‖ringWord₄ H‖ ≤ 192 := by
    have b (A : Fin 4 → Spin) (hA : ∀ j, ‖A j‖ ≤ 1) : ‖ringWord H A‖ ≤ 4 := by
      simpa using ringWord_norm_le zero_le_one h1 hA
    have g := gammaE_norm_le
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (48 : ℝ))
      fun ν' _ => ?_).trans_eq (by simp; norm_num))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (12 : ℝ))
      fun τ _ => ?_).trans_eq (by simp; norm_num))
    have b1 := b ![gammaE ν', gammaE ν', gammaE τ, gammaE τ]
      (by intro j; fin_cases j <;> exact g _)
    have b2 := b ![gammaE ν', gammaE τ, gammaE ν', gammaE τ]
      (by intro j; fin_cases j <;> exact g _)
    have b3 := b ![gammaE ν', gammaE τ, gammaE τ, gammaE ν']
      (by intro j; fin_cases j <;> exact g _)
    exact (norm_add₃_le).trans (by linarith)
  have hD0 : 5 / 32 ≤ ‖ringDen o k (weights x)‖ := hD.trans (re_le_norm _)
  have hDi : ‖ringDen o k (weights x)‖⁻¹ ≤ 32 / 5 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  have hDi0 : 0 ≤ ‖ringDen o k (weights x)‖⁻¹ := by positivity
  have hPk : P ^ 4 = 80 ^ 4 * (1 + ‖k‖) ^ 4 := by rw [hP, mul_pow]
  have hk4 : 1 ≤ (1 + ‖k‖) ^ 4 := one_le_pow₀ (by linarith)
  have t0 : ‖ringWord H (lineNum o k (weights x)) / ringDen o k (weights x) ^ 2‖ ≤
      4 * 80 ^ 4 * (32 / 5) ^ 2 * (1 + ‖k‖) ^ 4 := by
    rw [div_eq_mul_inv, norm_mul, norm_inv, norm_pow, ← inv_pow]
    refine (mul_le_mul n0 (pow_le_pow_left₀ hDi0 hDi 2) (by positivity)
      (by positivity)).trans_eq ?_
    rw [hPk]; ring
  have t2 : ‖ringWord₂ H (lineNum o k (weights x)) / (2 * ringDen o k (weights x))‖ ≤
      256 * 80 ^ 4 * (32 / 5) * (1 + ‖k‖) ^ 4 := by
    rw [div_eq_mul_inv, norm_mul, norm_inv, norm_mul, mul_inv]
    have : ‖(2 : ℂ)‖⁻¹ * ‖ringDen o k (weights x)‖⁻¹ ≤ 32 / 5 := by
      rw [show ‖(2 : ℂ)‖ = 2 by simp]; linarith
    refine (mul_le_mul n2 this (by positivity) (by positivity)).trans_eq ?_
    rw [hPk]; ring
  have t4 : ‖Complex.log (ringDen o k (weights x)) / 4 * ringWord₄ H‖ ≤
      1291 * 192 * (1 + ‖k‖) ^ 4 := by
    have hl : ‖Complex.log (ringDen o k (weights x)) / 4‖ ≤ 1291 * (1 + ‖k‖) ^ 4 := by
      rw [norm_div, show ‖(4 : ℂ)‖ = 4 by simp]
      have a := log_norm_le hD
      have b := ringDen_norm_le o k hx
      have c := norm_nonneg (Complex.log (ringDen o k (weights x)))
      linarith
    rw [norm_mul]
    refine (mul_le_mul hl n4 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [ringTerm_eq]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add t0 t2))
    t4).trans_eq (by ring))

private theorem isCompact_simplex : IsCompact simplex := by
  refine (isCompact_univ_pi (s := fun _ : Fin 3 => Icc (0 : ℝ) 1)
    fun _ => isCompact_Icc).of_isClosed_subset ?_ fun x hx i _ => ⟨hx.1 i, ?_⟩
  · have h1 : IsClosed {x : Fin 3 → ℝ | ∀ i, 0 ≤ x i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : Fin 3 → ℝ | ∑ i, x i ≤ 1} :=
      isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  · exact (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2

/-- **The plain bound of the tensor.** -/
theorem box_plain : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, Wide k → ∀ ν, ‖box k ν‖ ≤ C * (1 + ‖k‖) ^ 4 := by
  obtain ⟨C, hC, h⟩ := ringTerm_norm_le
  have hpos {k : Fin 4 → Fin 4 → ℂ} (hk : Wide k) (σ : Equiv.Perm (Fin 3)) {x : Fin 3 → ℝ}
      (hx : x ∈ simplex) : 5 / 32 ≤ (ringDen (order σ) k (weights x)).re := by
    refine le_trans ?_ (hk.ringDen_re σ hx)
    have : 0 ≤ ∑ i, ∑ j, weights x i * weights x j *
        ∑ μ, (ringMom (order σ) k i μ - ringMom (order σ) k j μ).re ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg
        (mul_nonneg (weights_nonneg hx i) (weights_nonneg hx j))
        (Finset.sum_nonneg fun μ _ => sq_nonneg _)
    linarith
  refine ⟨12 * C * volume.real simplex, by positivity, fun k hk ν => ?_⟩
  have hk4 : 1 ≤ (1 + ‖k‖) ^ 4 := one_le_pow₀ (by linarith [norm_nonneg k])
  have hb : ∀ x ∈ simplex, ‖boxTerm k ν x‖ ≤ 12 * C * (1 + ‖k‖) ^ 4 := by
    intro x hx
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => 2 * C * (1 + ‖k‖) ^ 4)
      fun σ _ => ?_).trans_eq ?_)
    · have h1 := h (order σ) ν k x hx (hpos hk σ hx)
      have h2 := h (order σ) ν 0 x hx (hpos wide_zero σ hx)
      rw [norm_zero, add_zero, one_pow] at h2
      refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
      nlinarith
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      norm_num [Nat.factorial]
      ring
  refine (norm_setIntegral_le_of_norm_le_const isCompact_simplex.measure_lt_top hb).trans_eq ?_
  ring

/-! ### Holomorphy -/

private theorem differentiable_ringWord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H : Fin 4 → Spin) {S : E → Fin 4 → Spin} (h : ∀ j a b, Differentiable ℂ fun e => S e j a b) :
    Differentiable ℂ fun e => ringWord H (S e) := by
  simp only [ringWord, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  fun_prop

private theorem differentiable_ringWord₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H : Fin 4 → Spin) {S : E → Fin 4 → Spin} (h : ∀ j a b, Differentiable ℂ fun e => S e j a b) :
    Differentiable ℂ fun e => ringWord₂ H (S e) := by
  unfold ringWord₂
  refine Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ =>
    Differentiable.fun_sum fun ν _ => differentiable_ringWord H fun l a b => ?_
  simp only [Function.update_apply]
  split_ifs
  · exact differentiable_const _
  · exact differentiable_const _
  · exact h l a b

private theorem differentiable_lineNum (o : Fin 4 → Fin 4) (x : Fin 4 → ℝ) (j a b : Fin 4) :
    Differentiable ℂ fun k : Fin 4 → Fin 4 → ℂ => lineNum o k x j a b := by
  simp only [lineNum, numE, slashE, ringMom, ringMean, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  fun_prop

private theorem differentiable_ringDen (o : Fin 4 → Fin 4) (x : Fin 4 → ℝ) :
    Differentiable ℂ fun k : Fin 4 → Fin 4 → ℂ => ringDen o k x := by
  simp only [ringDen, sqC, ringMom, ringMean, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  fun_prop

private theorem differentiableAt_ringTerm (o ν : Fin 4 → Fin 4) (x : Fin 4 → ℝ)
    {k : Fin 4 → Fin 4 → ℂ} (h : 0 < (ringDen o k x).re) :
    DifferentiableAt ℂ (fun k => ringTerm o k ν x) k := by
  have hD := (differentiable_ringDen o x) k
  have h0 : ringDen o k x ≠ 0 := fun e => by simp [e] at h
  have a := (differentiable_ringWord (fun j => gammaE (ν (o j))) (S := fun k => lineNum o k x)
    (differentiable_lineNum o x)) k
  have b := (differentiable_ringWord₂ (fun j => gammaE (ν (o j))) (S := fun k => lineNum o k x)
    (differentiable_lineNum o x)) k
  simp only [ringTerm_eq, div_eq_mul_inv]
  have d2 : DifferentiableAt ℂ (fun k => ringDen o k x ^ 2) k := hD.pow 2
  have d3 : DifferentiableAt ℂ (fun k => 2 * ringDen o k x) k := hD.const_mul 2
  have a' := a.mul (DifferentiableAt.inv d2 (pow_ne_zero 2 h0))
  have b' := b.mul (DifferentiableAt.inv d3 (mul_ne_zero two_ne_zero h0))
  exact (a'.add b').sub (((hD.clog (Or.inl h)).mul_const (4 : ℂ)⁻¹).mul_const _)

private theorem continuousAt_ringTerm (o ν : Fin 4 → Fin 4)
    {p : (Fin 4 → Fin 4 → ℂ) × (Fin 4 → ℝ)} (h : 0 < (ringDen o p.1 p.2).re) :
    ContinuousAt (fun p : (Fin 4 → Fin 4 → ℂ) × (Fin 4 → ℝ) => ringTerm o p.1 ν p.2) p := by
  have hD := (continuous_ringDen o).continuousAt (x := p)
  have h0 : ringDen o p.1 p.2 ≠ 0 := fun e => by simp [e] at h
  have a := (continuous_ringWord (fun j => gammaE (ν (o j)))
    (S := fun p : (Fin 4 → Fin 4 → ℂ) × (Fin 4 → ℝ) => lineNum o p.1 p.2)
    (continuous_lineNum o)).continuousAt (x := p)
  have b := (continuous_ringWord₂ (fun j => gammaE (ν (o j)))
    (S := fun p : (Fin 4 → Fin 4 → ℂ) × (Fin 4 → ℝ) => lineNum o p.1 p.2)
    (continuous_lineNum o)).continuousAt (x := p)
  simp only [ringTerm_eq]
  exact ((a.div (hD.pow 2) (pow_ne_zero 2 h0)).add
    (b.div (continuousAt_const.mul hD) (mul_ne_zero two_ne_zero h0))).sub
    (((hD.clog (Or.inl h)).div_const 4).mul continuousAt_const)

/-- **The tensor is holomorphic** near every point of `Wide`. -/
theorem differentiableAt_box {k : Fin 4 → Fin 4 → ℂ} (h : Wide k) (ν : Fin 4 → Fin 4) :
    DifferentiableAt ℂ (fun k => box k ν) k := by
  have cont (σ : Equiv.Perm (Fin 3)) : Continuous fun p : (Fin 4 → Fin 4 → ℂ) × (Fin 3 → ℝ) =>
      (ringDen (order σ) p.1 (weights p.2)).re :=
    continuous_re.comp ((continuous_ringDen (order σ)).comp
      (continuous_fst.prodMk (continuous_weights.comp continuous_snd)))
  have ev : ∀ᶠ k' in 𝓝 k, ∀ x ∈ simplex, ∀ σ, 0 < (ringDen (order σ) k' (weights x)).re := by
    refine isCompact_simplex.eventually_forall_of_forall_eventually fun x hx => ?_
    refine Filter.eventually_all.2 fun σ => ?_
    exact (cont σ).continuousAt.eventually (lt_mem_nhds (h.ringDen_pos σ hx))
  have zero (σ : Equiv.Perm (Fin 3)) {x : Fin 3 → ℝ} (hx : x ∈ simplex) :
      0 < (ringDen (order σ) 0 (weights x)).re := wide_zero.ringDen_pos σ hx
  have ca {k' : Fin 4 → Fin 4 → ℂ} {x : Fin 3 → ℝ} (hx : x ∈ simplex)
      (h' : ∀ σ, 0 < (ringDen (order σ) k' (weights x)).re) :
      ContinuousAt (fun p : (Fin 4 → Fin 4 → ℂ) × (Fin 3 → ℝ) => boxTerm p.1 ν p.2) (k', x) := by
    simp only [boxTerm]
    refine tendsto_finsetSum _ fun σ _ => Filter.Tendsto.sub ?_ ?_
    · exact ContinuousAt.comp
        (g := fun p : (Fin 4 → Fin 4 → ℂ) × (Fin 4 → ℝ) => ringTerm (order σ) p.1 ν p.2)
        (f := fun p : (Fin 4 → Fin 4 → ℂ) × (Fin 3 → ℝ) => (p.1, weights p.2))
        (continuousAt_ringTerm (order σ) ν (h' σ))
        (continuous_fst.prodMk (continuous_weights.comp continuous_snd)).continuousAt
    · exact ContinuousAt.comp
        (g := fun p : (Fin 4 → Fin 4 → ℂ) × (Fin 4 → ℝ) => ringTerm (order σ) p.1 ν p.2)
        (f := fun p : (Fin 4 → Fin 4 → ℂ) × (Fin 3 → ℝ) =>
          ((0 : Fin 4 → Fin 4 → ℂ), weights p.2))
        (continuousAt_ringTerm (order σ) ν (zero σ hx))
        (continuous_const.prodMk (continuous_weights.comp continuous_snd)).continuousAt
  refine FourLoop.SetFourA.Num.Bound.differentiableAt_integral_compact
    (F := fun k x => boxTerm k ν x)
    isCompact_simplex subset_rfl isCompact_simplex.measurableSet
    isCompact_simplex.measure_lt_top.ne
    (fun x hx => ca hx (ev.self_of_nhds x hx)) (ev.mono fun k' h' x hx => ?_)
    (ev.mono fun k' h' x hx => ?_)
  · simp only [boxTerm]
    exact DifferentiableAt.fun_sum fun σ _ =>
      (differentiableAt_ringTerm (order σ) ν (weights x) (h' x hx σ)).sub_const _
  · exact ((ca hx (h' x hx)).comp (f := fun x => (k', x))
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

end QED.FourLoop.InnerLight

end
