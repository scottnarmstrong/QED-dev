/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenPhotonSize
public import QED.FourLoop.SetFour.OpenCounter
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Group IV(c): one electron propagator under a Gaussian

The integrals of `exp(-s l²) / D(k + l)` and of `exp(-s l²) l_μ / D(k + l)` over the momentum `l` as
integrals over the parameter `b` of the electron: `1/D = ∫ exp(-b D) db`, and the `l`-integral is
then Gaussian. With `u = s + b` and `D = D(k)` the exponent becomes `-b²/u - (b s/u) D`. The first
moment is proportional to the momentum `q = p - k` of the electron.

* `inner_zero`, `inner_one`: the two integrals;
* `gauss_inverse`: the integral of `exp(-s l²) / l²` is `π² / s`.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set
open QED.TotalProof.Lbl (sqE electronDen castE restE sqE_nonneg continuous_sqE)

namespace QED.FourLoop.OpenPhoton

/-- The exponential in the parameter `b` of the electron. -/
noncomputable def selfExp (s : ℝ) (D : ℂ) (b : ℝ) : ℂ :=
  (Real.exp (-(b ^ 2 / (s + b))) : ℂ) * cexp (-((b * s / (s + b) : ℝ) : ℂ) * D)

/-! ### Gaussian integrals in one variable -/

section Line

variable {u : ℝ} (hu : 0 < u) (c : ℂ)

include hu

private theorem line_integrable : Integrable fun x : ℝ => cexp (-(u : ℂ) * x ^ 2 + c * x) := by
  simpa using integrable_cexp_quadratic (b := (u : ℂ)) (by simpa using hu) c 0

private theorem line_zero : ∫ x : ℝ, cexp (-(u : ℂ) * x ^ 2 + c * x) =
    ((Real.pi / u : ℝ) : ℂ) ^ (1 / 2 : ℂ) * cexp (c ^ 2 / (4 * u)) := by
  have h := integral_cexp_quadratic (b := -(u : ℂ)) (by simpa using hu) c 0
  simp only [add_zero, neg_neg, zero_sub] at h
  rw [h]
  congr 2
  · push_cast; rfl
  · rw [mul_neg, div_neg, neg_neg]

private theorem line_mul_integrable :
    Integrable fun x : ℝ => (x : ℂ) * cexp (-(u : ℂ) * x ^ 2 + c * x) := by
  refine ((line_integrable hu (c + 1)).norm.add (line_integrable hu (c - 1)).norm).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply]
  have e1 : cexp (-(u : ℂ) * x ^ 2 + (c + 1) * x) =
      cexp (-(u : ℂ) * x ^ 2 + c * x) * (Real.exp x : ℂ) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; ring
  have e2 : cexp (-(u : ℂ) * x ^ 2 + (c - 1) * x) =
      cexp (-(u : ℂ) * x ^ 2 + c * x) * (Real.exp (-x) : ℂ) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [e1, e2, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, ← mul_add, mul_comm]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (norm_nonneg _) <;>
    linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x), Real.exp_pos x, Real.exp_pos (-x)]

private theorem line_one : ∫ x : ℝ, (x : ℂ) * cexp (-(u : ℂ) * x ^ 2 + c * x) =
    c / (2 * u) * ∫ x : ℝ, cexp (-(u : ℂ) * x ^ 2 + c * x) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => cexp (-(u : ℂ) * x ^ 2 + c * x))
      (-(2 * u : ℂ) * ((x : ℂ) * cexp (-(u : ℂ) * x ^ 2 + c * x)) +
        c * cexp (-(u : ℂ) * x ^ 2 + c * x)) x := fun x => by
    have h1 : HasDerivAt (fun z : ℂ => cexp (-(u : ℂ) * z ^ 2 + c * z))
        (cexp (-(u : ℂ) * (x : ℂ) ^ 2 + c * x) * (-(u : ℂ) * (2 * x) + c)) (x : ℂ) := by
      have a := ((hasDerivAt_pow 2 (x : ℂ)).const_mul (-(u : ℂ))).add
        ((hasDerivAt_id' (x : ℂ)).const_mul c)
      refine (a.cexp).congr_deriv ?_
      simp
    exact h1.comp_ofReal.congr_deriv (by ring)
  have i1 := (line_mul_integrable hu c).const_mul (-(2 * u : ℂ))
  have i0 := (line_integrable hu c).const_mul c
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd (i1.add i0) (line_integrable hu c)
  rw [integral_add i1 i0, integral_const_mul, integral_const_mul] at h
  have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu.ne'
  generalize (∫ x : ℝ, (x : ℂ) * cexp (-(u : ℂ) * x ^ 2 + c * x)) = A at h ⊢
  generalize (∫ x : ℝ, cexp (-(u : ℂ) * x ^ 2 + c * x)) = B at h ⊢
  field_simp
  linear_combination -h

end Line

/-! ### Four variables -/

/-- The Gaussian exponent with a complex linear term. -/
noncomputable def gaussExp (u : ℝ) (c : Fin 4 → ℂ) (l : E4) : ℂ :=
  cexp (-(u : ℂ) * (sqE l : ℂ) + ∑ i, c i * l i)

theorem continuous_gaussExp (u : ℝ) (c : Fin 4 → ℂ) : Continuous (gaussExp u c) := by
  have := continuous_sqE
  unfold gaussExp
  fun_prop

private theorem gaussExp_eq (u : ℝ) (c : Fin 4 → ℂ) (l : E4) :
    gaussExp u c l = ∏ i, cexp (-(u : ℂ) * (l i : ℂ) ^ 2 + c i * l i) := by
  rw [gaussExp, ← Complex.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sqE]
  push_cast; rfl

private theorem half_pow (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 4 = x ^ 2 := by
  rw [← Complex.cpow_mul_nat, ← Complex.cpow_natCast]
  congr 1; push_cast; norm_num

theorem gaussExp_zero {u : ℝ} (hu : 0 < u) (c : Fin 4 → ℂ) : ∫ l : E4, gaussExp u c l =
    ((Real.pi / u : ℝ) : ℂ) ^ 2 * cexp ((∑ i, c i ^ 2) / (4 * u)) := by
  simp only [gaussExp_eq]
  rw [integral_fintype_prod_volume_eq_prod (𝕜 := ℂ)
    (fun i (x : ℝ) => cexp (-(u : ℂ) * (x : ℂ) ^ 2 + c i * x))]
  simp only [line_zero hu]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, half_pow,
    ← Complex.exp_sum, Finset.sum_div]

theorem gaussExp_one {u : ℝ} (hu : 0 < u) (c : Fin 4 → ℂ) (μ : Fin 4) :
    ∫ l : E4, (l μ : ℂ) * gaussExp u c l = c μ / (2 * u) * ∫ l : E4, gaussExp u c l := by
  have e : ∀ l : E4, (l μ : ℂ) * gaussExp u c l =
      ∏ i, (if i = μ then (l i : ℂ) else 1) * cexp (-(u : ℂ) * (l i : ℂ) ^ 2 + c i * l i) :=
    fun l => by
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ μ, ite_eq_left
        (Finset.mem_univ μ), gaussExp_eq]
  rw [integral_congr_ae (Filter.Eventually.of_forall e)]
  simp only [gaussExp_eq]
  rw [integral_fintype_prod_volume_eq_prod (𝕜 := ℂ) (fun i (x : ℝ) =>
      (if i = μ then (x : ℂ) else 1) * cexp (-(u : ℂ) * (x : ℂ) ^ 2 + c i * x)),
    integral_fintype_prod_volume_eq_prod (𝕜 := ℂ)
      (fun i (x : ℝ) => cexp (-(u : ℂ) * (x : ℂ) ^ 2 + c i * x))]
  have h : ∀ i, ∫ x : ℝ, (if i = μ then (x : ℂ) else 1) *
      cexp (-(u : ℂ) * (x : ℂ) ^ 2 + c i * x) = (if i = μ then c i / (2 * u) else 1) *
        ∫ x : ℝ, cexp (-(u : ℂ) * (x : ℂ) ^ 2 + c i * x) := fun i => by
    split_ifs
    · exact line_one hu _
    · simp
  simp only [h]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ μ, ite_eq_left (Finset.mem_univ μ)]

/-! ### The momentum of the electron -/

/-- The momentum `p - k` of the electron, in Euclidean components. -/
noncomputable def electronMom (k : E4) : Fin 4 → ℂ := restE 1 - castE k

theorem electronMom_sq (k : E4) : ∑ i, electronMom k i ^ 2 = electronDen 1 k - 1 := by
  simp [Fin.sum_univ_four, electronMom, restE, castE, electronDen, sqE]
  ring_nf
  simp
  ring

theorem den_shift (k l : E4) : electronDen 1 (k + l) =
    electronDen 1 k + (sqE l : ℂ) - 2 * ∑ i, electronMom k i * l i := by
  simp [Fin.sum_univ_four, electronMom, restE, castE, electronDen, sqE]
  ring

theorem exp_shift {s b : ℝ} (k l : E4) :
    (Real.exp (-(s * sqE l)) : ℂ) * cexp (-(b : ℂ) * electronDen 1 (k + l)) =
      cexp (-(b : ℂ) * electronDen 1 k) *
        gaussExp (s + b) (fun i => 2 * b * electronMom k i) l := by
  rw [Complex.ofReal_exp, ← Complex.exp_add, gaussExp, ← Complex.exp_add, den_shift]
  congr 1
  simp only [mul_assoc, ← Finset.mul_sum]
  push_cast; ring

theorem exp_square {s b : ℝ} (hs : 0 < s) (hb : 0 < b) (k : E4) :
    cexp (-(b : ℂ) * electronDen 1 k) *
      cexp ((∑ i, (2 * b * electronMom k i) ^ 2) / (4 * ((s + b : ℝ) : ℂ))) =
        selfExp s (electronDen 1 k) b := by
  have hu : ((s : ℂ) + b) ≠ 0 := by exact_mod_cast (add_pos hs hb).ne'
  simp only [mul_pow, ← Finset.mul_sum, electronMom_sq]
  rw [selfExp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-! ### The electron parameter -/

private theorem schwinger {D : ℂ} (hD : 0 < D.re) :
    ∫ b in Ioi (0 : ℝ), cexp (-(b : ℂ) * D) = D⁻¹ := by
  have h := integral_exp_mul_complex_Ioi (a := -D) (by simpa using hD) 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div] at h
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun b => by
    show cexp _ = cexp _
    congr 1; ring)

private theorem norm_schwinger (D : ℂ) (b : ℝ) :
    ‖cexp (-(b : ℂ) * D)‖ = Real.exp (-D.re * b) := by
  rw [Complex.norm_exp]; congr 1; simp [mul_comm]

/-- Fubini for the momentum and the electron parameter, with a weight `m` and a denominator `A`
whose real part is the square of the shifted momentum. -/
theorem inner_fubini {s : ℝ} (hs : 0 < s) (k : E4) {A : E4 → ℂ} (hA : Continuous A)
    (hAre : ∀ l, (A l).re = sqE (k + l)) {m : E4 → ℂ} (hm : Continuous m) {K : ℝ}
    (hK : ∀ l, ‖m l‖ ≤ K * Real.exp (s / 2 * sqE l)) :
    Integrable (fun l : E4 => (Real.exp (-(s * sqE l)) : ℂ) *
      (m l * (A l)⁻¹)) ∧
    ∫ l : E4, (Real.exp (-(s * sqE l)) : ℂ) * (m l * (A l)⁻¹) =
      ∫ b in Ioi (0 : ℝ), ∫ l : E4, m l * ((Real.exp (-(s * sqE l)) : ℂ) *
        cexp (-(b : ℂ) * A l)) := by
  obtain ⟨C, hC, h2⟩ := gauss_root (q := 2) (by norm_num)
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hK 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hI := (h2 (s / 2) (by positivity) k).1.const_mul K
  have hre : ∀ᵐ l : E4, 0 < (A l).re := (ae_add_ne k).mono fun l hl => by
    rw [hAre]; exact sqE_pos hl
  set f : E4 → ℝ → ℂ := fun l b => m l * ((Real.exp (-(s * sqE l)) : ℂ) *
    cexp (-(b : ℂ) * A l)) with hf
  have hcont : Continuous (Function.uncurry f) := by
    have h1 := continuous_sqE
    rw [hf]; unfold Function.uncurry
    fun_prop
  have hle : ∀ l, Real.exp (-(s * sqE l)) * ‖m l‖ ≤ K * Real.exp (-(s / 2 * sqE l)) := fun l => by
    calc _ ≤ Real.exp (-(s * sqE l)) * (K * Real.exp (s / 2 * sqE l)) :=
          mul_le_mul_of_nonneg_left (hK l) (Real.exp_pos _).le
      _ = K * (Real.exp (-(s * sqE l)) * Real.exp (s / 2 * sqE l)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have hn : ∀ l b, ‖f l b‖ = Real.exp (-(s * sqE l)) * ‖m l‖ *
      Real.exp (-(sqE (k + l)) * b) := fun l b => by
    rw [hf]
    simp only [norm_mul, norm_schwinger, hAre, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    ring
  have hprod : Integrable (Function.uncurry f)
      ((volume : Measure E4).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff hcont.aestronglyMeasurable]
    refine ⟨hre.mono fun l hl => ?_, ?_⟩
    · have h := (integrableOn_exp_mul_complex_Ioi (a := -A l)
        (by simpa using hl) 0).const_mul (m l * (Real.exp (-(s * sqE l)) : ℂ))
      refine h.congr (Filter.Eventually.of_forall fun b => ?_)
      simp only [Function.uncurry, hf, mul_assoc]
      congr 3; ring
    · refine hI.mono' (hcont.norm.stronglyMeasurable.integral_prod_right
        (f := fun l b => ‖Function.uncurry f (l, b)‖)).aestronglyMeasurable
        ((ae_add_ne k).mono fun l hl => ?_)
      have hp := sqE_pos hl
      simp only [Function.uncurry, hn]
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero,
        neg_div_neg_eq, Real.norm_of_nonneg (by positivity), root_sq, one_div]
      rw [← mul_assoc K]
      exact mul_le_mul_of_nonneg_right (hle l) (by positivity)
  have hin : ∀ᵐ l : E4, ∫ b in Ioi (0 : ℝ), f l b =
      (Real.exp (-(s * sqE l)) : ℂ) * (m l * (A l)⁻¹) :=
    hre.mono fun l hl => by
      simp only [hf, integral_const_mul]
      rw [schwinger hl]; ring
  refine ⟨hprod.integral_prod_left.congr hin, ?_⟩
  rw [← integral_integral_swap hprod]
  exact (integral_congr_ae hin).symm

/-- **The propagator denominator under a Gaussian.** -/
theorem inner_zero {s : ℝ} (hs : 0 < s) (k : E4) :
    Integrable (fun l : E4 => (Real.exp (-(s * sqE l)) : ℂ) * (electronDen 1 (k + l))⁻¹) ∧
    ∫ l : E4, (Real.exp (-(s * sqE l)) : ℂ) * (electronDen 1 (k + l))⁻¹ =
      (Real.pi : ℂ) ^ 2 * ∫ b in Ioi (0 : ℝ),
        ((1 / (s + b) ^ 2 : ℝ) : ℂ) * selfExp s (electronDen 1 k) b := by
  have h := inner_fubini hs k
    (A := fun l => electronDen 1 (k + l)) (continuous_electronDen.comp (continuous_const_add k))
    (fun l => electronDen_re _) (m := fun _ => 1) continuous_const (K := 1) fun l => by
    rw [norm_one, one_mul]
    exact Real.one_le_exp (by have := sqE_nonneg l; positivity)
  simp only [one_mul] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun b (hb : 0 < b) => ?_
  simp only [exp_shift]
  have hu' : ((s : ℂ) + b) ≠ 0 := by exact_mod_cast (add_pos hs hb).ne'
  rw [integral_const_mul, gaussExp_zero (add_pos hs hb), mul_left_comm, exp_square hs hb]
  push_cast
  field_simp

/-- **The first moment.** -/
theorem inner_one {s : ℝ} (hs : 0 < s) (k : E4) (μ : Fin 4) :
    Integrable (fun l : E4 => (Real.exp (-(s * sqE l)) : ℂ) *
      ((l μ : ℂ) * (electronDen 1 (k + l))⁻¹)) ∧
    ∫ l : E4, (Real.exp (-(s * sqE l)) : ℂ) * ((l μ : ℂ) * (electronDen 1 (k + l))⁻¹) =
      electronMom k μ * ((Real.pi : ℂ) ^ 2 * ∫ b in Ioi (0 : ℝ),
        ((b / (s + b) ^ 3 : ℝ) : ℂ) * selfExp s (electronDen 1 k) b) := by
  have h := inner_fubini hs k
    (A := fun l => electronDen 1 (k + l)) (continuous_electronDen.comp (continuous_const_add k))
    (fun l => electronDen_re _) (m := fun l => (l μ : ℂ)) (by fun_prop) (K := 1 + 1 / s) fun l => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 := sq_le_sqE l μ
    have h2 := Real.add_one_le_exp (s / 2 * sqE l)
    have h3 : |l μ| ≤ 1 + (l μ) ^ 2 / 2 := by
      rw [← sq_abs]; nlinarith [sq_nonneg (|l μ| - 1)]
    calc |l μ| ≤ 1 + (l μ) ^ 2 / 2 := h3
      _ ≤ 1 + sqE l / 2 := by linarith
      _ ≤ (1 + 1 / s) * (s / 2 * sqE l + 1) := by
          have : (1 + 1 / s) * (s / 2 * sqE l + 1) =
            1 + sqE l / 2 + (s / 2 * sqE l + 1 / s) := by field_simp; ring
          have h4 := sqE_nonneg l
          rw [this]; linarith [(by positivity : 0 ≤ s / 2 * sqE l + 1 / s)]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun b (hb : 0 < b) => ?_
  have hu := add_pos hs hb
  have hu' : ((s : ℂ) + b) ≠ 0 := by exact_mod_cast hu.ne'
  simp only [exp_shift, mul_left_comm (_ : ℂ) (cexp (-(b : ℂ) * electronDen 1 k))]
  rw [integral_const_mul, gaussExp_one hu, gaussExp_zero hu, ← exp_square hs hb]
  push_cast
  field_simp

/-- The integral of `exp(-s l²) / l²`. -/
theorem gauss_inverse {s : ℝ} (hs : 0 < s) :
    Integrable (fun l : E4 => Real.exp (-(s * sqE l)) * (sqE l)⁻¹) ∧
      ∫ l : E4, Real.exp (-(s * sqE l)) * (sqE l)⁻¹ = Real.pi ^ 2 / s := by
  have h := inner_fubini hs 0 (A := fun l => (sqE l : ℂ))
    (Complex.continuous_ofReal.comp continuous_sqE) (fun l => by simp) (m := fun _ => 1)
    continuous_const (K := 1) fun l => by
      rw [norm_one, one_mul]
      exact Real.one_le_exp (by have := sqE_nonneg l; positivity)
  have e : (fun l : E4 => (Real.exp (-(s * sqE l)) : ℂ) * (1 * (sqE l : ℂ)⁻¹)) =
      fun l => ((Real.exp (-(s * sqE l)) * (sqE l)⁻¹ : ℝ) : ℂ) := by
    funext l; push_cast; ring
  rw [e] at h
  refine ⟨h.1.re.congr (Filter.Eventually.of_forall fun l => Complex.ofReal_re _), ?_⟩
  have h2 : ∀ b ∈ Ioi (0 : ℝ), ∫ l : E4, (1 : ℂ) * ((Real.exp (-(s * sqE l)) : ℂ) *
      cexp (-(b : ℂ) * (sqE l : ℂ))) = ((Real.pi ^ 2 * (1 / (s + b) ^ 2) : ℝ) : ℂ) := by
    intro b (hb : 0 < b)
    have h3 : ∀ l : E4, (1 : ℂ) * ((Real.exp (-(s * sqE l)) : ℂ) *
        cexp (-(b : ℂ) * (sqE l : ℂ))) = gaussExp (s + b) (fun _ => 0) l := fun l => by
      rw [one_mul, Complex.ofReal_exp, ← Complex.exp_add, gaussExp]
      congr 1; simp; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall h3), gaussExp_zero (add_pos hs hb)]
    simp [div_eq_mul_inv, mul_pow]
  have h4 := h.2
  rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_complex_ofReal] at h4
  have h5 := Complex.ofReal_injective (h4.trans integral_complex_ofReal)
  rwa [integral_const_mul, (square_integral hs).2, mul_one_div] at h5

end QED.FourLoop.OpenPhoton

end
