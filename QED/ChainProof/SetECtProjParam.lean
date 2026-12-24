/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtProjLines
public import QED.ChainProof.SetECtNumLinkJet
public import QED.Integration.LoopParamLimit
import QED.Integration.LoopWickGrowth
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic.LinearCombination

/-!
# From the shifted contour to the parametric value `pvL`

`integral_eq_pvL`: for lines with `Gap b` and a polynomial numerator `P`, if `P / ∏ᵢ Dᵢ` is
integrable over the contour `ℓ⁰ = b + i ℓ⁴`, then `I ^ L` times its integral is the Euclidean
parametric value `pvL` of the lines and of `P`. The Feynman parameters are introduced on the
contour, where every denominator has a positive real part comparable with its modulus. At fixed
parameters the shift of the energies is moved to the one that completes the square
(`integral_shift_quad`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set Matrix
open QED.Integration.Feynman (simplexSet simplexPoint simplexComb
  simplexComb_eq_sum_simplexPoint simplexPoint_mem_stdSimplex
  prod_inv_eq_factorial_mul_integral_simplex)
open QED.Integration.LoopParam (symanzikMatrix symanzikV loopParamShift energyShift spatialShift
  loopMomenta pvL euclNumeratorKernelLoopParam lineDenom lineMomentum paramDenomLoopParam
  paramDenom_eq_minkQuad_loopParam ae_posDef_loopParam quadratic_nonneg_loopParam)
open QED.Integration.LoopWick (euclQuad minkQuad wickArg loopWick_quadratic_coercive
  norm_eval_le_loopWick)
open QED.Integration.Spatial (quadForm)

namespace QED.ChainProof.SetECtProj

/-! ### The shift at fixed parameters -/

section Quad

variable {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) (V : ℝ) (e : Fin L → ℝ) (σ : Fin L → Fin 4 → ℝ)
  (P : MvPolynomial (Fin L × Fin 4) ℂ) (n : ℕ)

/-- The quadratic form with complex energies `u`. -/
noncomputable def quadC (u : Fin L → ℂ) (v : Fin L → Fin 3 → ℝ) : ℂ :=
  -(∑ s, ∑ t, (A s t : ℂ) * (u s * u t)) + (quadForm A v : ℝ)

/-- The integrand at fixed parameters with the energies `i ℓ⁰ + ζ e`. -/
noncomputable def quadK (ζ : ℂ) (ℓ : Fin L → Fin 4 → ℝ) : ℂ :=
  MvPolynomial.eval (fun j => (Fin.cons (I * ℓ j.1 0 + ζ * e j.1)
      (fun c => (ℓ j.1 c.succ : ℂ)) : Fin 4 → ℂ) j.2 - (σ j.1 j.2 : ℂ)) P *
    ((quadC A (fun s => I * ℓ s 0 + ζ * e s) (fun s c => ℓ s c.succ) + V) ^ n)⁻¹

theorem dot_mulVec_eq (x y : Fin L → ℝ) : x ⬝ᵥ A *ᵥ y = ∑ s, ∑ t, A s t * (x s * y t) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

theorem quadForm_eq (v : Fin L → Fin 3 → ℝ) :
    quadForm A v = ∑ c : Fin 3, (fun s => v s c) ⬝ᵥ A *ᵥ fun s => v s c := by
  simp only [QED.Integration.Spatial.quadForm_eq_sum, dot_mulVec_eq, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_comm

theorem quadC_re (ξ : ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
    (quadC A (fun s => I * ℓ s 0 + ξ * e s) fun s c => ℓ s c.succ).re =
      (fun s => ℓ s 0) ⬝ᵥ A *ᵥ (fun s => ℓ s 0) + quadForm A (fun s c => ℓ s c.succ) -
        ξ ^ 2 * (e ⬝ᵥ A *ᵥ e) := by
  have h : ∀ s t, ((A s t : ℂ) * ((I * ℓ s 0 + ξ * e s) * (I * ℓ t 0 + ξ * e t))).re =
      ξ ^ 2 * (A s t * (e s * e t)) - A s t * (ℓ s 0 * ℓ t 0) := fun s t => by
    simp [mul_re, mul_im]
    ring
  simp only [quadC, add_re, neg_re, ofReal_re, re_sum, h, Finset.sum_sub_distrib,
    dot_mulVec_eq, Finset.mul_sum]
  ring

variable {A V e σ P n}

theorem quad_coercive (hA : A.PosDef) : ∃ c, 0 < c ∧ ∀ ℓ : Fin L → Fin 4 → ℝ, c * ‖ℓ‖ ^ 2 ≤
    (fun s => ℓ s 0) ⬝ᵥ A *ᵥ (fun s => ℓ s 0) + quadForm A (fun s c => ℓ s c.succ) := by
  obtain ⟨c, hc, h⟩ := loopWick_quadratic_coercive hA
  refine ⟨c, hc, fun ℓ => ?_⟩
  have h0 : ∀ c' : Fin 3, 0 ≤ (fun s => ℓ s c'.succ) ⬝ᵥ A *ᵥ (fun s => ℓ s c'.succ) := fun c' =>
    quadratic_nonneg_loopParam hA _
  have hq := fun v => quadForm_eq A v
  have hj : ∀ j : Fin 4, (fun s => ℓ s j) ⬝ᵥ A *ᵥ (fun s => ℓ s j) ≤
      (fun s => ℓ s 0) ⬝ᵥ A *ᵥ (fun s => ℓ s 0) + quadForm A (fun s c => ℓ s c.succ) := by
    intro j
    refine Fin.cases ?_ (fun c' => ?_) j
    · exact le_add_of_nonneg_right (hq _ ▸ Finset.sum_nonneg fun c' _ => h0 c')
    · exact (Finset.single_le_sum (f := fun c' : Fin 3 => (fun s => ℓ s c'.succ) ⬝ᵥ A *ᵥ
        (fun s => ℓ s c'.succ)) (fun c' _ => h0 c') (Finset.mem_univ c')).trans
          ((hq _).symm.le.trans (le_add_of_nonneg_left (quadratic_nonneg_loopParam hA _)))
  set T := (fun s => ℓ s 0) ⬝ᵥ A *ᵥ (fun s => ℓ s 0) + quadForm A (fun s c => ℓ s c.succ)
  have hT : 0 ≤ T := (quadratic_nonneg_loopParam hA _).trans (hj 0)
  have hn : ‖ℓ‖ ≤ Real.sqrt (T / c) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun s =>
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hc, mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_pi_norm (fun s => ℓ s j) s) 2) hc.le).trans ((h _).trans (hj j))
  have := pow_le_pow_left₀ (norm_nonneg ℓ) hn 2
  rwa [Real.sq_sqrt (by positivity), le_div_iff₀ hc, mul_comm] at this

/-- **The shift of the energies** from `e` to `0`, under `eᵀ A e < V`. -/
theorem integral_shift_quad (hA : A.PosDef) (hV : e ⬝ᵥ A *ᵥ e < V)
    (hn : P.totalDegree + 4 * L < 2 * n) :
    ∫ ℓ, quadK A V e σ P n 1 ℓ = ∫ ℓ, quadK A V e σ P n 0 ℓ := by
  obtain ⟨c, hc, hco⟩ := quad_coercive hA
  have he0 : 0 ≤ e ⬝ᵥ A *ᵥ e := quadratic_nonneg_loopParam hA e
  -- a radius `r > 1` with `r² eᵀ A e < V`
  obtain ⟨r, hr1, hr⟩ : ∃ r : ℝ, 1 < r ∧ r ^ 2 * (e ⬝ᵥ A *ᵥ e) < V := by
    have h : ∀ᶠ r : ℝ in 𝓝 1, r ^ 2 * (e ⬝ᵥ A *ᵥ e) < V := by
      have : Continuous fun r : ℝ => r ^ 2 * (e ⬝ᵥ A *ᵥ e) := by fun_prop
      exact (this.tendsto 1).eventually_lt_const (by simpa using hV)
    obtain ⟨r, h1, h2⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (1 : ℝ) ∈ 𝓝[>] 1)).exists
    exact ⟨r, h2, h1⟩
  set g := V - r ^ 2 * (e ⬝ᵥ A *ᵥ e) with hg
  have hg0 : 0 < g := by linarith
  set c₁ := min c g / 2 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hre : ∀ ξ : ℝ, |ξ| ≤ r → ∀ ℓ : Fin L → Fin 4 → ℝ, c₁ * (1 + ‖ℓ‖) ^ 2 ≤
      (quadC A (fun s => I * ℓ s 0 + ξ * e s) (fun s c => ℓ s c.succ) + V).re := by
    intro ξ hξ ℓ
    rw [add_re, quadC_re, ofReal_re]
    have h1 := hco ℓ
    have h2 : ξ ^ 2 * (e ⬝ᵥ A *ᵥ e) ≤ r ^ 2 * (e ⬝ᵥ A *ᵥ e) :=
      mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [neg_abs_le ξ])
        ((le_abs_self ξ).trans hξ)) he0
    have h3 : (1 + ‖ℓ‖) ^ 2 ≤ 2 * (1 + ‖ℓ‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖ℓ‖)]
    have h4 : c₁ * (2 * (1 + ‖ℓ‖ ^ 2)) ≤ g + c * ‖ℓ‖ ^ 2 := by
      have h5 : min c g ≤ c := min_le_left _ _
      have h6 : min c g ≤ g := min_le_right _ _
      rw [hc₁]
      nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖ℓ‖)]
    linarith [mul_le_mul_of_nonneg_left h3 hc₁0.le]
  -- the growth of the numerator
  set K := (1 + r) * (1 + ‖e‖) + ‖σ‖ with hK
  have hK1 : 1 ≤ K := by nlinarith [norm_nonneg e, norm_nonneg σ]
  set CP := ∑ m ∈ P.support, ‖P.coeff m‖
  have hCP : 0 ≤ CP := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set p := P.totalDegree
  set B := CP * K ^ p * (c₁ ^ n)⁻¹ with hB
  have hB0 : 0 ≤ B := by positivity
  set N := 2 * n - p with hN
  have hNp : p + N = 2 * n := by omega
  have hb0 : ∀ ξ : ℝ, |ξ| ≤ r → ∀ ℓ : Fin L → Fin 4 → ℝ,
      ‖quadK A V e σ P n ξ ℓ‖ ≤ B * ((1 + ‖ℓ‖) ^ N)⁻¹ := by
    intro ξ hξ ℓ
    have hpos : 0 < 1 + ‖ℓ‖ := by positivity
    have hP := norm_eval_le_loopWick P (R := K * (1 + ‖ℓ‖))
      (f := fun j => (Fin.cons (I * ℓ j.1 0 + ξ * e j.1)
        (fun c => (ℓ j.1 c.succ : ℂ)) : Fin 4 → ℂ) j.2 - (σ j.1 j.2 : ℂ))
      (by nlinarith [norm_nonneg ℓ]) (by
        rintro ⟨s, μ⟩
        have hℓ : ∀ μ, |ℓ s μ| ≤ ‖ℓ‖ := fun μ =>
          (norm_le_pi_norm (ℓ s) μ).trans (norm_le_pi_norm ℓ s)
        have hσ : |σ s μ| ≤ ‖σ‖ := (norm_le_pi_norm (σ s) μ).trans (norm_le_pi_norm σ s)
        have hes : |e s| ≤ ‖e‖ := norm_le_pi_norm e s
        refine (norm_sub_le _ _).trans ?_
        simp only [norm_real, Real.norm_eq_abs]
        have h1 : ‖(Fin.cons (I * ℓ s 0 + ξ * e s) (fun c => (ℓ s c.succ : ℂ)) : Fin 4 → ℂ) μ‖ ≤
            ‖ℓ‖ + r * ‖e‖ := by
          refine Fin.cases ?_ (fun j => ?_) μ
          · simp only [Fin.cons_zero]
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · simpa using hℓ 0
            · rw [norm_mul, norm_real, norm_real]
              exact mul_le_mul hξ hes (norm_nonneg _) (by linarith)
          · simp only [Fin.cons_succ, norm_real, Real.norm_eq_abs]
            exact (hℓ _).trans (le_add_of_nonneg_right (by positivity))
        have h2 := norm_nonneg ℓ
        have h3 := norm_nonneg e
        have h4 := norm_nonneg σ
        nlinarith [mul_nonneg h2 h3, mul_nonneg h2 h4, mul_nonneg (by linarith : 0 ≤ r) h2,
          mul_nonneg (mul_nonneg (by linarith : 0 ≤ r) h3) h2])
    have hD : c₁ * (1 + ‖ℓ‖) ^ 2 ≤
        ‖quadC A (fun s => I * ℓ s 0 + ξ * e s) (fun s c => ℓ s c.succ) + V‖ :=
      (hre ξ hξ ℓ).trans (re_le_norm _)
    rw [quadK, norm_mul, norm_inv, norm_pow]
    calc _ ≤ CP * (K * (1 + ‖ℓ‖)) ^ p * ((c₁ * (1 + ‖ℓ‖) ^ 2) ^ n)⁻¹ :=
          mul_le_mul hP (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hD n))
            (by positivity) (by positivity)
      _ = _ := by
          rw [hB, mul_pow, mul_pow, ← pow_mul, ← hNp, pow_add]
          field_simp
  -- imaginary parts of `ζ` are translations
  let ê : Fin L → Fin 4 → ℝ := fun s => Pi.single 0 (e s)
  have htr : ∀ (ζ : ℂ) (η : ℝ) ℓ, quadK A V e σ P n (ζ + η * I) ℓ =
      quadK A V e σ P n ζ (ℓ + η • ê) := by
    intro ζ η ℓ
    have h1 : ∀ s, I * (ℓ s 0 : ℂ) + (ζ + η * I) * e s =
        I * (((ℓ + η • ê) s 0 : ℝ) : ℂ) + ζ * e s := fun s => by
      simp only [ê, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
      push_cast
      ring
    have h2 : ∀ s (c : Fin 3), ℓ s c.succ = (ℓ + η • ê) s c.succ := fun s c => by simp [ê]
    simp only [quadK, h1, ← h2]
  set Ce := (1 + ‖ê‖) ^ N
  have hb : ∀ ζ : ℂ, |ζ.re| ≤ r → |ζ.im| ≤ 1 → ∀ ℓ : Fin L → Fin 4 → ℝ,
      ‖quadK A V e σ P n ζ ℓ‖ ≤ B * Ce * ((1 + ‖ℓ‖) ^ N)⁻¹ := by
    intro ζ h1 h2 ℓ
    have h3 := htr ζ.re ζ.im ℓ
    rw [re_add_im] at h3
    rw [h3, mul_assoc]
    refine (hb0 _ h1 _).trans (mul_le_mul_of_nonneg_left ?_ hB0)
    have h4 : 1 + ‖ℓ‖ ≤ (1 + ‖ê‖) * (1 + ‖ℓ + ζ.im • ê‖) := by
      have h5 : ‖ℓ‖ ≤ ‖ℓ + ζ.im • ê‖ + ‖ê‖ := by
        have h6 := norm_sub_le (ℓ + ζ.im • ê) (ζ.im • ê)
        rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs] at h6
        nlinarith [norm_nonneg ê]
      nlinarith [norm_nonneg ê, mul_nonneg (norm_nonneg ê) (norm_nonneg (ℓ + ζ.im • ê))]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), mul_comm,
      ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h4 N
  have hint : Integrable fun ℓ : Fin L → Fin 4 → ℝ => B * Ce * ((1 + ‖ℓ‖) ^ N)⁻¹ := by
    refine Integrable.const_mul ?_ _
    have hfr : (Module.finrank ℝ (Fin L → Fin 4 → ℝ) : ℝ) < N := by
      rw [Module.finrank_pi_fintype]
      simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      exact_mod_cast (by omega : L * 4 < N)
    refine (integrable_one_add_norm (μ := volume) hfr).congr (.of_forall fun ℓ => ?_)
    simp only
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  -- holomorphy
  have hne : ∀ ζ : ℂ, |ζ.re| ≤ r → ∀ ℓ : Fin L → Fin 4 → ℝ,
      quadC A (fun s => I * ℓ s 0 + ζ * e s) (fun s c => ℓ s c.succ) + V ≠ 0 := by
    intro ζ h1 ℓ h0
    have h2 : ∀ s, I * (ℓ s 0 : ℂ) + ζ * e s =
        I * (((ℓ + ζ.im • ê) s 0 : ℝ) : ℂ) + ζ.re * e s := fun s => by
      simp only [ê, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
      conv_lhs => rw [← re_add_im ζ]
      push_cast
      ring
    have h3 : ∀ s (c : Fin 3), ℓ s c.succ = (ℓ + ζ.im • ê) s c.succ := fun s c => by simp [ê]
    have h4 := hre ζ.re h1 (ℓ + ζ.im • ê)
    simp only [← h2, ← h3, h0, zero_re] at h4
    have : 0 < c₁ * (1 + ‖ℓ + ζ.im • ê‖) ^ 2 := by positivity
    linarith
  have hcons : ∀ s (μ : Fin 4), Continuous fun x : ℂ × (Fin L → Fin 4 → ℝ) =>
      (Fin.cons (I * x.2 s 0 + x.1 * e s) (fun c => (x.2 s c.succ : ℂ)) : Fin 4 → ℂ) μ := by
    intro s μ
    refine Fin.cases ?_ (fun j => ?_) μ <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> fun_prop
  have hquad : Continuous fun x : ℂ × (Fin L → Fin 4 → ℝ) =>
      quadC A (fun s => I * x.2 s 0 + x.1 * e s) (fun s c => x.2 s c.succ) + V := by
    simp only [quadC, quadForm_eq, dot_mulVec_eq]
    fun_prop
  have hcont : ∀ ζ : ℂ, |ζ.re| ≤ r → Continuous (quadK A V e σ P n ζ) := by
    intro ζ h1
    refine Continuous.mul ?_ (Continuous.inv₀ ((hquad.comp (Continuous.prodMk_right ζ)).pow n)
      fun ℓ => pow_ne_zero _ (hne ζ h1 ℓ))
    exact (MvPolynomial.continuous_eval P).comp (continuous_pi fun j =>
      ((hcons j.1 j.2).comp (Continuous.prodMk_right ζ)).sub continuous_const)
  have hdiff : ∀ ζ : ℂ, |ζ.re| ≤ r → ∀ ℓ,
      DifferentiableAt ℂ (fun ζ => quadK A V e σ P n ζ ℓ) ζ := by
    intro ζ h1 ℓ
    have hq : DifferentiableAt ℂ (fun ζ : ℂ =>
        quadC A (fun s => I * ℓ s 0 + ζ * e s) (fun s c => ℓ s c.succ) + V) ζ := by
      unfold quadC
      fun_prop
    refine DifferentiableAt.mul ?_ ((hq.pow n).inv (pow_ne_zero _ (hne ζ h1 ℓ)))
    have h : ∀ j : Fin L × Fin 4, AnalyticAt ℂ (fun ζ : ℂ => (Fin.cons (I * ℓ j.1 0 + ζ * e j.1)
        (fun c => (ℓ j.1 c.succ : ℂ)) : Fin 4 → ℂ) j.2 - (σ j.1 j.2 : ℂ)) ζ := by
      rintro ⟨s, μ⟩
      refine AnalyticAt.sub ?_ analyticAt_const
      refine Fin.cases ?_ (fun j => ?_) μ
      · simp only [Fin.cons_zero]
        exact analyticAt_const.add (analyticAt_id.mul analyticAt_const)
      · simp only [Fin.cons_succ]
        exact analyticAt_const
    exact (AnalyticAt.aeval_mvPolynomial (fun j => h j) P).differentiableAt
  -- the derivative of the integral vanishes
  set Φ : ℂ → ℂ := fun ζ => ∫ ℓ, quadK A V e σ P n ζ ℓ
  have hder : ∀ ξ : ℝ, |ξ| < r → HasDerivAt Φ 0 ξ := by
    intro ξ hξ
    set δ := min 1 (r - |ξ|) with hδ
    have hδ0 : 0 < δ := lt_min one_pos (by linarith)
    have hball : ∀ x : ℂ, ‖x - ξ‖ ≤ δ → |x.re| ≤ r ∧ |x.im| ≤ 1 := by
      intro x hx
      have h1 := (abs_re_le_norm (x - ξ)).trans hx
      have h2 := (abs_im_le_norm (x - ξ)).trans hx
      rw [sub_re, ofReal_re] at h1
      rw [sub_im, ofReal_im, sub_zero] at h2
      have h3 := abs_add_le (x.re - ξ) ξ
      rw [sub_add_cancel] at h3
      exact ⟨by linarith [min_le_right 1 (r - |ξ|)], h2.trans (min_le_left _ _)⟩
    have h0 := hball ξ (by simpa using hδ0.le)
    have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume)
      (s := Metric.ball (ξ : ℂ) (δ / 2)) (x₀ := (ξ : ℂ)) (F := quadK A V e σ P n)
      (F' := fun x ℓ => deriv (fun ζ => quadK A V e σ P n ζ ℓ) x)
      (bound := fun ℓ => B * Ce * ((1 + ‖ℓ‖) ^ N)⁻¹ / (δ / 2))
      (Metric.ball_mem_nhds _ (half_pos hδ0))
      (Filter.mem_of_superset (Metric.ball_mem_nhds _ hδ0) fun x hx =>
        (hcont x (hball x (mem_ball_iff_norm.1 hx).le).1).aestronglyMeasurable)
      (hint.mono' (hcont _ h0.1).aestronglyMeasurable (.of_forall (hb _ h0.1 h0.2)))
      ?_ ?_ (hint.div_const _) ?_).2
    · set D := ∫ ℓ, deriv (fun ζ => quadK A V e σ P n ζ ℓ) (ξ : ℂ)
      have hI : HasDerivAt (fun η : ℝ => Φ (ξ + η * I)) (D * I) 0 := by
        have h1 : HasDerivAt (fun η : ℂ => (ξ : ℂ) + η * I) I (((0 : ℝ) : ℂ)) := by
          simpa using ((hasDerivAt_id (((0 : ℝ) : ℂ))).mul_const I).const_add (ξ : ℂ)
        have h2 : HasDerivAt Φ D ((ξ : ℂ) + ((0 : ℝ) : ℂ) * I) := by
          simpa using key
        exact (h2.comp (((0 : ℝ) : ℂ)) h1).comp_ofReal
      have hc : (fun η : ℝ => Φ (ξ + η * I)) = fun _ => Φ ξ := by
        funext η
        simp only [Φ, htr]
        exact integral_add_right_eq_self (quadK A V e σ P n ξ) (η • ê)
      rw [hc] at hI
      have h3 := hI.unique (hasDerivAt_const _ _)
      rw [mul_eq_zero, or_iff_left I_ne_zero] at h3
      rwa [h3] at key
    · -- measurability of the derivative
      set q : ℕ → ℂ := fun k => ((δ / 2 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) with hq
      have hq0 : ∀ k : ℕ, 0 < δ / 2 / ((k + 1 : ℕ) : ℝ) := fun k => by positivity
      have hqt : Tendsto q atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k => ofReal_ne_zero.2 (hq0 k).ne'⟩
        have h4 := (continuous_ofReal.tendsto 0).comp
          ((tendsto_const_div_atTop_nhds_zero_nat (δ / 2)).comp (tendsto_add_atTop_nat 1))
        rw [ofReal_zero] at h4
        exact h4
      have hqb : ∀ k, |((ξ : ℂ) + q k).re| ≤ r := fun k => (hball _ (by
        rw [add_sub_cancel_left, norm_real, Real.norm_eq_abs, abs_of_pos (hq0 k)]
        have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 k
        exact (div_le_self (half_pos hδ0).le this).trans (half_le_self hδ0.le))).1
      exact aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun k ℓ => (q k)⁻¹ • (quadK A V e σ P n (ξ + q k) ℓ - quadK A V e σ P n ξ ℓ))
        (fun k => (((hcont _ (hqb k)).sub (hcont _ h0.1)).const_smul
          (q k)⁻¹).aestronglyMeasurable)
        (.of_forall fun ℓ => (hdiff ξ h0.1 ℓ).hasDerivAt.tendsto_slope_zero.comp hqt)
    · refine .of_forall fun ℓ x hx => ?_
      have hsub : ∀ y ∈ Metric.closedBall x (δ / 2), ‖y - ξ‖ ≤ δ := fun y hy => by
        rw [mem_ball_iff_norm] at hx
        rw [mem_closedBall_iff_norm] at hy
        have := norm_add_le (y - x) (x - ξ)
        rw [sub_add_sub_cancel] at this
        linarith
      refine norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hδ0)
        (DifferentiableOn.diffContOnCl_ball (U := Metric.closedBall x (δ / 2)) (fun y hy =>
          (hdiff y (hball y (hsub y hy)).1 ℓ).differentiableWithinAt) subset_rfl) fun y hy => ?_
      have h := hball y (hsub y (Metric.sphere_subset_closedBall hy))
      exact hb y h.1 h.2 ℓ
    · refine .of_forall fun ℓ x hx => (hdiff x (hball x ?_).1 ℓ).hasDerivAt
      rw [mem_ball_iff_norm] at hx
      linarith
  have hreal : ∀ ξ ∈ Ioo (-r) r, HasDerivAt (fun ξ : ℝ => Φ ξ) 0 ξ := fun ξ hξ =>
    (hder ξ (abs_lt.2 hξ)).comp_ofReal
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (isPreconnected_Ioo (a := -r) (b := r))
    (fun ξ hξ => (hreal ξ hξ).differentiableAt.differentiableWithinAt)
    (fun ξ hξ => (hreal ξ hξ).deriv) (x := 1) (y := 0) ⟨by linarith, hr1⟩ ⟨by linarith, by linarith⟩
  simpa using hconst

end Quad

/-! ### The Feynman parameters on the contour -/

theorem prod_inv_of_re_pos {m : ℕ} {d : Fin (m + 1) → ℂ} (hd : ∀ i, 0 < (d i).re) :
    ∏ i, (d i)⁻¹ = (m.factorial : ℂ) * ∫ x in simplexSet m, (simplexComb d x ^ (m + 1))⁻¹ := by
  have h := prod_inv_eq_factorial_mul_integral_simplex (a := fun i => -I * d i)
    fun i => by simpa using hd i
  have h1 : ∀ x : Fin m → ℝ, simplexComb (fun i => -I * d i) x = -I * simplexComb d x := fun x => by
    simp only [simplexComb_eq_sum_simplexPoint, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hz : ((-I) ^ (m + 1))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (neg_ne_zero.2 I_ne_zero))
  simp only [h1, mul_inv, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, integral_const_mul, inv_pow] at h
  refine mul_left_cancel₀ hz ?_
  rw [h]
  ring

theorem re_simplexComb {m : ℕ} (d : Fin (m + 1) → ℂ) (x : Fin m → ℝ) :
    (simplexComb d x).re = ∑ i, simplexPoint x i * (d i).re := by
  rw [simplexComb_eq_sum_simplexPoint, re_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [re_ofReal_mul]

theorem continuous_simplexComb {X : Type*} [TopologicalSpace X] {m : ℕ}
    {d : X → Fin (m + 1) → ℂ} (hd : Continuous d) :
    Continuous fun q : X × (Fin m → ℝ) => simplexComb (d q.1) q.2 := by
  simp only [simplexComb_eq_sum_simplexPoint]
  have h : ∀ i, Continuous fun q : X × (Fin m → ℝ) => simplexPoint q.2 i := fun i =>
    (QED.Integration.TwoLoop.continuous_simplexPoint i).comp continuous_snd
  fun_prop

/-- Exchange of the parameters with an integral, for denominators comparable with their real
parts. -/
theorem integral_prod_inv_swap {X : Type*} [TopologicalSpace X] [MeasureSpace X] [BorelSpace X]
    [SecondCountableTopology X] [SFinite (volume : Measure X)] {m : ℕ} {f : X → ℂ}
    {d : X → Fin (m + 1) → ℂ} (hf : Continuous f) (hd : Continuous d) {K : ℝ}
    (hpos : ∀ y i, 0 < (d y i).re) (hK : ∀ y i, ‖d y i‖ ≤ K * (d y i).re)
    (hint : Integrable fun y => f y * ∏ i, (d y i)⁻¹) :
    ∫ y, f y * ∏ i, (d y i)⁻¹ = (m.factorial : ℂ) * ∫ x in simplexSet m,
      ∫ y, f y * (simplexComb (d y) x ^ (m + 1))⁻¹ := by
  have hK0 : ∀ y : X, 0 ≤ K := fun y => by
    by_contra h
    nlinarith [hK y 0, hpos y 0, norm_nonneg (d y 0)]
  have hfin : volume (simplexSet m) < ⊤ :=
    (QED.Integration.Feynman.isCompact_simplexSet m).measure_lt_top
  have : IsFiniteMeasure (volume.restrict (simplexSet m)) := ⟨by simpa using hfin⟩
  have hmem : ∀ᵐ x ∂(volume.restrict (simplexSet m)), x ∈ simplexSet m :=
    ae_restrict_mem (QED.Integration.Feynman.measurableSet_simplexSet m)
  have hcm := continuous_simplexComb hd
  -- the real majorant
  let h : X → (Fin m → ℝ) → ℝ := fun y x => ((∑ i, simplexPoint x i * ‖d y i‖) ^ (m + 1))⁻¹
  have hle : ∀ y, ∀ x ∈ simplexSet m, 0 < ∑ i, simplexPoint x i * ‖d y i‖ ∧
      ∑ i, simplexPoint x i * ‖d y i‖ ≤ K * ‖simplexComb (d y) x‖ := by
    intro y x hx
    obtain ⟨h0, h1⟩ := simplexPoint_mem_stdSimplex hx
    constructor
    · obtain ⟨i, hi⟩ : ∃ i, 0 < simplexPoint x i := by
        by_contra hne
        push Not at hne
        linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hne i]
      refine Finset.sum_pos' (fun i _ => mul_nonneg (h0 i) (norm_nonneg _))
        ⟨i, Finset.mem_univ i, mul_pos hi ?_⟩
      exact (hpos y i).trans_le (re_le_norm _)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (re_le_norm _) (hK0 y))
      rw [re_simplexComb, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by nlinarith [mul_le_mul_of_nonneg_left (hK y i) (h0 i)]
  have hker : ∀ y, ∀ x ∈ simplexSet m,
      ‖(simplexComb (d y) x ^ (m + 1))⁻¹‖ ≤ K ^ (m + 1) * h y x := by
    intro y x hx
    obtain ⟨h1, h2⟩ := hle y x hx
    have h3 : 0 < ‖simplexComb (d y) x‖ := by
      by_contra h4
      have h5 := le_antisymm (not_lt.1 h4) (norm_nonneg _)
      rw [h5, mul_zero] at h2
      linarith
    rw [norm_inv, norm_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ (by positivity), ← mul_pow, mul_comm]
    exact pow_le_pow_left₀ h1.le h2 _
  have hhi : ∀ y, Integrable (h y) (volume.restrict (simplexSet m)) ∧
      ∫ x in simplexSet m, h y x = (m.factorial : ℝ)⁻¹ * ∏ i, ‖(d y i)⁻¹‖ := by
    intro y
    have hp : ∀ i, 0 < ‖d y i‖ := fun i => (hpos y i).trans_le (re_le_norm _)
    have hx : ∀ x, ((h y x : ℝ) : ℂ) = (simplexComb (fun i => (‖d y i‖ : ℂ)) x ^ (m + 1))⁻¹ :=
      fun x => by simp [h, simplexComb_eq_sum_simplexPoint]
    constructor
    · obtain ⟨c, hc, hcle⟩ := ProjLines.exists_pos_le hp
      refine Integrable.of_bound (C := (c ^ (m + 1))⁻¹) ?_ ?_
      · have : Continuous fun x : Fin m → ℝ => ∑ i, simplexPoint x i * ‖d y i‖ := by
          have h1 := (continuous_simplexComb (X := Unit)
            (d := fun _ i => (‖d y i‖ : ℂ)) continuous_const).comp (Continuous.prodMk_right ())
          have h2 := continuous_re.comp h1
          simpa [Function.comp_def, re_simplexComb] using h2
        exact (this.measurable.pow_const _).inv.aestronglyMeasurable
      · filter_upwards [hmem] with x hx
        obtain ⟨h0, h1⟩ := simplexPoint_mem_stdSimplex hx
        have h2 : c ≤ ∑ i, simplexPoint x i * ‖d y i‖ := by
          calc c = ∑ i, simplexPoint x i * c := by rw [← Finset.sum_mul, h1, one_mul]
            _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcle i) (h0 i)
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (pow_nonneg (hc.le.trans h2) _))]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hc.le h2 _)
    · have h1 := prod_inv_of_re_pos (d := fun i => (‖d y i‖ : ℂ)) fun i => by simpa using hp i
      simp only [← hx, integral_complex_ofReal] at h1
      have h2 : ∏ i, ‖(d y i)⁻¹‖ = m.factorial * ∫ x in simplexSet m, h y x := by
        have h3 : ∏ i, ((‖d y i‖ : ℂ))⁻¹ = ((∏ i, ‖(d y i)⁻¹‖ : ℝ) : ℂ) := by
          push_cast
          simp only [norm_inv, ofReal_inv]
        rw [h3] at h1
        exact_mod_cast h1
      rw [h2, inv_mul_cancel_left₀ (by positivity)]
  have hF : Integrable (fun q : X × (Fin m → ℝ) =>
      f q.1 * (simplexComb (d q.1) q.2 ^ (m + 1))⁻¹)
      (volume.prod (volume.restrict (simplexSet m))) := by
    have hmeas : AEStronglyMeasurable (fun q : X × (Fin m → ℝ) =>
        f q.1 * (simplexComb (d q.1) q.2 ^ (m + 1))⁻¹)
        (volume.prod (volume.restrict (simplexSet m))) :=
      ((hf.comp continuous_fst).measurable.mul
        (hcm.measurable.pow_const _).inv).aestronglyMeasurable
    have hs : ∀ y, Integrable (fun x => f y * (simplexComb (d y) x ^ (m + 1))⁻¹)
        (volume.restrict (simplexSet m)) := fun y => by
      refine (((hhi y).1.const_mul (K ^ (m + 1))).mono' ?_ ?_).const_mul _
      · exact ((hcm.comp (Continuous.prodMk_right y)).measurable.pow_const
          _).inv.aestronglyMeasurable
      · filter_upwards [hmem] with x hx using hker y x hx
    refine (integrable_prod_iff hmeas).2 ⟨.of_forall hs, ?_⟩
    refine (hint.norm.const_mul (K ^ (m + 1) * (m.factorial : ℝ)⁻¹)).mono'
      hmeas.norm.integral_prod_right' (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [norm_mul, integral_const_mul, norm_prod]
    calc _ ≤ ‖f y‖ * ∫ x in simplexSet m, K ^ (m + 1) * h y x :=
          mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
            ((hhi y).1.const_mul _) (by filter_upwards [hmem] with x hx using hker y x hx))
              (norm_nonneg _)
      _ = _ := by rw [integral_const_mul, (hhi y).2]; ring
  rw [← integral_integral_swap hF, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only
  rw [prod_inv_of_re_pos (hpos y), integral_const_mul]
  ring

/-! ### The parametric value -/

/-- Entire functions that agree on the real axis are equal. -/
theorem eq_of_real_axis {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ t : ℝ, f t = g t) (z : ℂ) : f z = g z := by
  have hF : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have hG : AnalyticOnNhd ℂ g univ := fun z _ => hg.analyticAt z
  have hfr : ∃ᶠ z in 𝓝[≠] (((0 : ℝ) : ℂ)), f z = g z := by
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] (((0 : ℝ) : ℂ))) :=
      continuous_ofReal.continuousAt.continuousWithinAt.tendsto_nhdsWithin
        fun t ht => ofReal_injective.ne ht
    exact ht.frequently (Eventually.of_forall h).frequently
  exact congrFun (hF.eq_of_frequently_eq hG hfr) z

theorem dot_eq_sq (k : Fin 4 → ℝ) :
    ((Minkowski.dot k k : ℝ) : ℂ) = -(k 0 : ℂ) ^ 2 + ∑ c : Fin 3, (k c.succ : ℂ) ^ 2 := by
  rw [QED.ChainProof.SetECtNumLink.dot_eq, ProjLines.dotV_self]
  rfl

theorem minkQuad_eq {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
    minkQuad A ℓ = -(∑ s, ∑ t, A s t * (ℓ s 0 * ℓ t 0)) + quadForm A fun s c => ℓ s c.succ := by
  simp only [minkQuad, QED.Integration.Spatial.quadForm_eq_sum, mul_add, Finset.sum_add_distrib,
    mul_neg, Finset.sum_neg_distrib]

theorem euclQuad_eq {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
    euclQuad A ℓ = ∑ s, ∑ t, A s t * (ℓ s 0 * ℓ t 0) + quadForm A fun s c => ℓ s c.succ := by
  simp only [euclQuad, QED.Integration.Spatial.quadForm_eq_sum, Fin.sum_univ_succ (n := 3), mul_add,
    Finset.sum_add_distrib]

namespace ProjLines

variable {L m : ℕ} (S : ProjLines L (Fin (m + 1))) (P : MvPolynomial (Fin L × Fin 4) ℂ)

/-- The rows as real coefficients. -/
def α (i : Fin (m + 1)) (s : Fin L) : ℝ := S.row i s

/-- The integrand `P / ∏ᵢ Dᵢ` at zero transfer. -/
noncomputable def polyF (w : Fin L → Fin 4 → ℂ) : ℂ :=
  MvPolynomial.eval (fun j => w j.1 j.2) P * ∏ i, (S.den 0 0 0 w i)⁻¹

variable {S P}

theorem den_shiftPt_zero (z : ℂ) (b : Fin L → ℝ) (ℓ : Fin L → Fin 4 → ℝ) (i : Fin (m + 1)) :
    S.den 0 0 0 (shiftPt z b ℓ) i = shiftDen (∑ j : Fin 3,
      (rowv (S.row i) ℓ j.succ + S.q i j.succ) ^ 2 + S.M i ^ 2) 0 z (S.off b i)
        (rowv (S.row i) ℓ 0) := by
  have h := den_shiftPt_real (S := S) (a := 0) 0 0 z b ℓ i
  simpa using h

/-- The combined denominator after completing the square, at complex energies. -/
theorem simplexComb_den (b : Fin L → ℝ) (ℓ : Fin L → Fin 4 → ℝ) {x : Fin m → ℝ}
    (hx : (symanzikMatrix S.α (simplexPoint x)).PosDef) (z : ℂ) :
    simplexComb (S.den 0 0 0 (shiftPt z b ℓ)) x =
      quadC (symanzikMatrix S.α (simplexPoint x))
        (fun s => z * ℓ s 0 + ((b s + energyShift S.α S.q (simplexPoint x) s : ℝ) : ℂ))
        (fun s c => ℓ s c.succ + spatialShift S.α S.q (simplexPoint x) s c) +
      symanzikV S.α S.q S.M (simplexPoint x) := by
  refine eq_of_real_axis (f := fun z => simplexComb (S.den 0 0 0 (shiftPt z b ℓ)) x) (g := fun z =>
      quadC (symanzikMatrix S.α (simplexPoint x))
        (fun s => z * ℓ s 0 + ((b s + energyShift S.α S.q (simplexPoint x) s : ℝ) : ℂ))
        (fun s c => ℓ s c.succ + spatialShift S.α S.q (simplexPoint x) s c) +
      symanzikV S.α S.q S.M (simplexPoint x)) ?_ ?_ (fun t => ?_) z
  · simp only [simplexComb_eq_sum_simplexPoint, den_shiftPt_zero, shiftDen]
    fun_prop
  · unfold quadC
    fun_prop
  · have h := paramDenom_eq_minkQuad_loopParam S.α S.q S.M (ε := 0) hx.det_pos.ne'
      (fun s => t * ℓ s 0 + b s) fun s c => ℓ s c.succ
    have h1 : S.den 0 0 0 (shiftPt t b ℓ) = fun i => lineDenom S.α S.q S.M 0 i
        (loopMomenta (fun s => t * ℓ s 0 + b s) fun s c => ℓ s c.succ) := by
      funext i
      have e0 : lineMomentum S.α S.q i (loopMomenta (fun s => t * ℓ s 0 + b s)
          fun s c => ℓ s c.succ) 0 = t * rowv (S.row i) ℓ 0 + S.off b i := by
        simp only [lineMomentum, loopMomenta, Fin.cons_zero, α, off, rowv, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, add_assoc]
        congr 1
        exact Finset.sum_congr rfl fun s _ => by ring
      have e1 : ∀ c : Fin 3, lineMomentum S.α S.q i (loopMomenta (fun s => t * ℓ s 0 + b s)
          fun s c => ℓ s c.succ) c.succ = rowv (S.row i) ℓ c.succ + S.q i c.succ := fun c => by
        simp [lineMomentum, loopMomenta, α, rowv]
      rw [den_shiftPt_zero, shiftDen, lineDenom, ofReal_add (Minkowski.dot _ _), dot_eq_sq, e0]
      simp only [e1]
      push_cast
      ring
    simp only [h1]
    refine h.trans ?_
    rw [minkQuad_eq]
    simp only [loopMomenta, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, quadC, ofReal_zero,
      zero_mul, sub_zero]
    push_cast
    simp only [add_assoc]

/-- **The integral over the shifted contour is the parametric value.** -/
theorem integral_eq_pvL {b : Fin L → ℝ} (hb : S.Gap b)
    (hdeg : P.totalDegree + 4 * L < 2 * (m + 1))
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, (S.row i s : ℝ) * y s = 0) → y = 0)
    (hint : Integrable fun ℓ => S.polyF P (shiftPt I b ℓ)) :
    I ^ L * ∫ ℓ, S.polyF P (shiftPt I b ℓ) = pvL S.α S.q S.M P := by
  have hden : ∀ ℓ i, S.den 0 0 0 (shiftPt I b ℓ) i = ((∑ j : Fin 3,
      (rowv (S.row i) ℓ j.succ + S.q i j.succ) ^ 2 + (S.M i ^ 2 - S.off b i ^ 2) +
        rowv (S.row i) ℓ 0 ^ 2 : ℝ) : ℂ) - ((2 * S.off b i * rowv (S.row i) ℓ 0 : ℝ) : ℂ) * I :=
    fun ℓ i => by
      rw [den_shiftPt_zero, shiftDen]
      push_cast
      linear_combination (-(rowv (S.row i) ℓ 0 : ℂ) ^ 2) * I_sq
  have hre : ∀ ℓ i, (S.den 0 0 0 (shiftPt I b ℓ) i).re = ∑ j : Fin 3,
      (rowv (S.row i) ℓ j.succ + S.q i j.succ) ^ 2 + (S.M i ^ 2 - S.off b i ^ 2) +
        rowv (S.row i) ℓ 0 ^ 2 := fun ℓ i => by
    rw [hden, sub_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, sub_zero]
  have hg : ∀ i, 0 < S.M i ^ 2 - S.off b i ^ 2 := fun i => sub_pos.2 (hb i)
  have hpos : ∀ ℓ i, 0 < (S.den 0 0 0 (shiftPt I b ℓ) i).re := fun ℓ i => by
    rw [hre]
    have := hg i
    positivity
  obtain ⟨K, -, hK⟩ := exists_le_all fun i => 2 + S.off b i ^ 2 / (S.M i ^ 2 - S.off b i ^ 2)
  have hKle : ∀ ℓ i, ‖S.den 0 0 0 (shiftPt I b ℓ) i‖ ≤
      K * (S.den 0 0 0 (shiftPt I b ℓ) i).re := by
    intro ℓ i
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hK i) (hpos ℓ i).le)
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_pos (hpos ℓ i)]
    have him : (S.den 0 0 0 (shiftPt I b ℓ) i).im = -(2 * S.off b i * rowv (S.row i) ℓ 0) := by
      rw [hden, sub_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_sub]
    rw [him, abs_neg, abs_mul, abs_mul, abs_two, hre]
    set Y := ∑ j : Fin 3, (rowv (S.row i) ℓ j.succ + S.q i j.succ) ^ 2
    have hY : 0 ≤ Y := by positivity
    set g := S.M i ^ 2 - S.off b i ^ 2 with hgdef
    have h1 : S.off b i ^ 2 = S.off b i ^ 2 / g * g := by rw [div_mul_cancel₀ _ (hg i).ne']
    have h2 : 0 ≤ S.off b i ^ 2 / g := div_nonneg (sq_nonneg _) (hg i).le
    nlinarith [sq_nonneg (|S.off b i| - |rowv (S.row i) ℓ 0|), sq_abs (S.off b i),
      sq_abs (rowv (S.row i) ℓ 0), mul_nonneg h2 hY,
      mul_nonneg h2 (sq_nonneg (rowv (S.row i) ℓ 0)), hg i]
  have hcw := continuous_shiftPt I b
  have hcP : Continuous fun ℓ => MvPolynomial.eval (fun j : Fin L × Fin 4 =>
      shiftPt I b ℓ j.1 j.2) P :=
    (MvPolynomial.continuous_eval P).comp (continuous_pi fun j =>
      (continuous_apply j.2).comp ((continuous_apply j.1).comp hcw))
  have hcd : Continuous fun ℓ => S.den 0 0 0 (shiftPt I b ℓ) := continuous_pi fun i => by
    simp only [den_shiftPt_zero, shiftDen, rowv]
    fun_prop
  unfold polyF at hint ⊢
  rw [integral_prod_inv_swap hcP hcd hpos hKle hint, pvL, integral_const_mul]
  have hae : ∀ᵐ x ∂(volume.restrict (simplexSet m)),
      ∫ ℓ, MvPolynomial.eval (fun j : Fin L × Fin 4 => shiftPt I b ℓ j.1 j.2) P *
        (simplexComb (S.den 0 0 0 (shiftPt I b ℓ)) x ^ (m + 1))⁻¹ =
      ∫ ℓ, euclNumeratorKernelLoopParam S.α S.q S.M P 0 x ℓ := by
    filter_upwards [ae_posDef_loopParam S.α hspan] with x ⟨hx, hA⟩
    set e : Fin L → ℝ := fun s => b s + energyShift S.α S.q (simplexPoint x) s with he
    set u : Fin L → Fin 4 → ℝ := fun s => Fin.cons 0 (spatialShift S.α S.q (simplexPoint x) s)
    have hu : ∀ (ℓ : Fin L → Fin 4 → ℝ) s, (ℓ + u) s 0 = ℓ s 0 := fun ℓ s => by simp [u]
    have hu' : ∀ (ℓ : Fin L → Fin 4 → ℝ) s (c : Fin 3), (ℓ + u) s c.succ =
        ℓ s c.succ + spatialShift S.α S.q (simplexPoint x) s c := fun ℓ s c => by simp [u]
    have hV : e ⬝ᵥ symanzikMatrix S.α (simplexPoint x) *ᵥ e <
        symanzikV S.α S.q S.M (simplexPoint x) := by
      have h1 := simplexComb_den b (-u) hA I
      have h2 : 0 < (simplexComb (S.den 0 0 0 (shiftPt I b (-u))) x).re := by
        rw [re_simplexComb]
        obtain ⟨h0, h1⟩ := simplexPoint_mem_stdSimplex hx
        obtain ⟨i, hi⟩ : ∃ i, 0 < simplexPoint x i := by
          by_contra hne
          push Not at hne
          linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hne i]
        exact Finset.sum_pos' (fun i _ => mul_nonneg (h0 i) (hpos _ i).le)
          ⟨i, Finset.mem_univ i, mul_pos hi (hpos _ i)⟩
      rw [h1] at h2
      have h3 : quadC (symanzikMatrix S.α (simplexPoint x))
          (fun s => I * ((-u) s 0 : ℝ) + (e s : ℂ))
          (fun s c => (-u) s c.succ + spatialShift S.α S.q (simplexPoint x) s c) =
          ((-(e ⬝ᵥ symanzikMatrix S.α (simplexPoint x) *ᵥ e) : ℝ) : ℂ) := by
        simp [quadC, u, quadForm_eq, dot_mulVec_eq]
      rw [h3, add_re, ofReal_re, ofReal_re] at h2
      linarith
    have h1 : ∀ ℓ : Fin L → Fin 4 → ℝ, MvPolynomial.eval (fun j : Fin L × Fin 4 =>
        shiftPt I b ℓ j.1 j.2) P * (simplexComb (S.den 0 0 0 (shiftPt I b ℓ)) x ^ (m + 1))⁻¹ =
        quadK (symanzikMatrix S.α (simplexPoint x)) (symanzikV S.α S.q S.M (simplexPoint x)) e
          (loopParamShift S.α S.q x) P (m + 1) 1 (ℓ + u) := by
      intro ℓ
      rw [simplexComb_den b ℓ hA I, quadK]
      simp only [hu, hu', one_mul]
      refine congrArg (· * _) ?_
      refine congrArg (fun f => MvPolynomial.eval f P) (funext fun ⟨s, μ⟩ => ?_)
      refine Fin.cases ?_ (fun j => ?_) μ
      · simp only [shiftPt, loopParamShift, loopMomenta, Fin.cons_zero, he]
        push_cast
        ring
      · simp only [shiftPt, loopParamShift, loopMomenta, Fin.cons_succ]
        push_cast
        ring
    simp only [h1]
    rw [integral_add_right_eq_self fun ℓ => quadK (symanzikMatrix S.α (simplexPoint x))
      (symanzikV S.α S.q S.M (simplexPoint x)) e (loopParamShift S.α S.q x) P (m + 1) 1 ℓ,
      integral_shift_quad hA hV hdeg]
    refine integral_congr_ae (.of_forall fun ℓ => ?_)
    simp only [quadK, euclNumeratorKernelLoopParam, zero_mul, add_zero, ofReal_zero, sub_zero]
    congr 1
    · refine congrArg (fun f => MvPolynomial.eval f P) (funext fun ⟨s, μ⟩ => ?_)
      refine Fin.cases ?_ (fun j => ?_) μ <;> simp [wickArg]
    · congr 3
      rw [euclQuad_eq]
      have h2 := fun s t => (by linear_combination (ℓ s 0 * ℓ t 0 : ℂ) * I_sq :
        I * (ℓ s 0 : ℂ) * (I * ℓ t 0) = -(ℓ s 0 * ℓ t 0 : ℂ))
      simp only [quadC, h2, mul_neg, Finset.sum_neg_distrib, neg_neg]
      push_cast
      rfl
  rw [integral_congr_ae hae]
  ring

end ProjLines

end QED.ChainProof.SetECtProj

end
