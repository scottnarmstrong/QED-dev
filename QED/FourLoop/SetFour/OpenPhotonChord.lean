/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenPhotonLine
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Group IV(c): the inner photon on a shifted path

* `chordAt`: the integrand of `chordLine` at a complex inner momentum;
* `gauss_moment`: the moments of the Gauss factor;
* `chordLine_eq_lower`: the energy of the inner photon may be shifted.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set Filter Topology
open QED.TotalProof.Lbl (gammaE numE castE sqE restE pauliE electronDen slashE)

namespace QED.FourLoop.OpenPhoton

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### Gauss moments -/

theorem continuous_sqE : Continuous sqE := by unfold sqE; fun_prop

theorem integrable_gauss_moment (m : ℕ) :
    Integrable fun l : E4 => Real.exp (-sqE l) * (1 + 4 * sqE l) ^ m := by
  have h1 : Integrable fun l : E4 => Real.exp (-(1 / 2) * sqE l) := by
    have : Integrable fun l : E4 => ∏ μ, Real.exp (-(1 / 2) * l μ ^ 2) :=
      Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq (by norm_num)
    refine this.congr (.of_forall fun l => ?_)
    simp only [← Real.exp_sum, sqE, Finset.mul_sum]
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → (1 + 4 * t) ^ m ≤ C * Real.exp (t / 2) := by
    refine ⟨8 ^ m * m.factorial * Real.exp (1 / 8), fun t ht => ?_⟩
    have h := Real.pow_div_factorial_le_exp (t / 2 + 1 / 8) (by positivity) m
    rw [div_le_iff₀ (by positivity), Real.exp_add] at h
    calc (1 + 4 * t) ^ m = 8 ^ m * (t / 2 + 1 / 8) ^ m := by rw [← mul_pow]; ring
      _ ≤ 8 ^ m * (Real.exp (t / 2) * Real.exp (1 / 8) * m.factorial) := by gcongr
      _ = _ := by ring
  refine (h1.const_mul C).mono' (by
    have := continuous_sqE
    exact (by fun_prop : Continuous fun l : E4 =>
      Real.exp (-sqE l) * (1 + 4 * sqE l) ^ m).aestronglyMeasurable) (.of_forall fun l => ?_)
  have hs := sqE_nonneg_all l
  rw [Real.norm_of_nonneg (by positivity)]
  calc Real.exp (-sqE l) * (1 + 4 * sqE l) ^ m ≤
        Real.exp (-sqE l) * (C * Real.exp (sqE l / 2)) := by gcongr; exact hC _ hs
    _ = C * (Real.exp (-sqE l) * Real.exp (sqE l / 2)) := by ring
    _ = C * Real.exp (-(1 / 2) * sqE l) := by rw [← Real.exp_add]; congr 2; ring

/-- The moment of order `m`. -/
noncomputable def moment (m : ℕ) : ℝ := ∫ l : E4, Real.exp (-sqE l) * (1 + 4 * sqE l) ^ m

theorem moment_nonneg (m : ℕ) : 0 ≤ moment m :=
  integral_nonneg fun l => by have := sqE_nonneg_all l; positivity

/-- **The moments of the Gauss factor.** -/
theorem gauss_moment (m : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun l : E4 => Real.exp (-(s * sqE l)) * (1 + 4 * (s * sqE l)) ^ m) ∧
      ∫ l : E4, Real.exp (-(s * sqE l)) * (1 + 4 * (s * sqE l)) ^ m = moment m / s ^ 2 := by
  have h0 : √s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have e (l : E4) : s * sqE l = sqE (√s • l) := by
    simp only [sqE, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hs.le]
  simp only [e]
  refine ⟨(integrable_gauss_moment m).comp_smul h0, ?_⟩
  rw [Measure.integral_comp_smul volume
    (fun l : E4 => Real.exp (-sqE l) * (1 + 4 * sqE l) ^ m) (√s)]
  have : √s ^ 4 = s ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hs.le]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, this, moment, smul_eq_mul]
  rw [abs_of_pos (by positivity), inv_mul_eq_div]

/-! ### The integrand at a complex inner momentum -/

/-- `dressed` at a complex inner momentum. -/
noncomputable def dressedAt (κ : Fin 4 → E4) (z : Fin 4 → ℂ) (ν i j r : Fin 4) : Mat :=
  if r < i ∨ j < r then bare κ r else
    (if r = i then bare κ r * gammaE ν else 1) * propAt (castE (κ r) + z) *
      (if r = j then gammaE ν * bare κ r else 1)

theorem castE_add (k l : E4) : castE k + castE l = castE (k + l) := by
  funext μ; simp [castE]

theorem dressedAt_cast (κ : Fin 4 → E4) (l : E4) (ν i j : Fin 4) :
    dressedAt κ (castE l) ν i j = dressed κ l ν i j := by
  funext r
  simp only [dressedAt, dressed, castE_add, propAt_cast]

/-- The Gauss factor at a complex momentum. -/
noncomputable def gaussAt (s : ℝ) (z : Fin 4 → ℂ) : ℂ := cexp (-(s * ∑ μ, z μ ^ 2))

theorem gaussAt_cast (s : ℝ) (l : E4) : gaussAt s (castE l) = (Real.exp (-(s * sqE l)) : ℂ) := by
  simp [gaussAt, castE, sqE]

theorem norm_gaussAt_lower (s η : ℝ) (l : E4) :
    ‖gaussAt s (lower η l)‖ = Real.exp (s * η ^ 2) * Real.exp (-(s * sqE l)) := by
  rw [gaussAt, Complex.norm_exp, ← Real.exp_add]
  congr 1
  have : ∑ μ, lower η l μ ^ 2 = ((sqE l - η ^ 2 : ℝ) : ℂ) - ((2 * l 0 * η : ℝ) : ℂ) * I := by
    simp only [lower, sqE, Fin.sum_univ_four, ite_true, Fin.isValue, one_ne_zero, ite_false,
      sub_zero, Fin.reduceEq]
    push_cast
    linear_combination (η : ℂ) ^ 2 * I_sq
  rw [this]
  simp only [neg_re, mul_re, ofReal_re, sub_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
    sub_zero, zero_mul]
  ring

/-- The integrand of `chordLine` at a complex inner momentum. -/
noncomputable def chordAt (s : ℝ) (c : Fin 4 × Fin 4) (κ : Fin 4 → E4) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) (z : Fin 4 → ℂ) : ℂ :=
  gaussAt s z * ∑ ν, lineWord (dressedAt κ z ν c.1 c.2) a u ρ

theorem chordLine_eq (s : ℝ) (c : Fin 4 × Fin 4) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    chordLine s c k₁ k₃ a u ρ = (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
      ∫ l : E4, chordAt s c (segment k₁ k₃) a u ρ (castE l) := by
  simp only [chordLine, chordAt, gaussAt_cast, dressedAt_cast]

/-! ### The shift -/

private theorem tendsto_gauss (K : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun t : ℝ => K * ((1 + s * t ^ 2) ^ 2 * Real.exp (-(s * t ^ 2)))) atTop (𝓝 0) := by
  have h (n : ℕ) := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  have h1 : Tendsto (fun w : ℝ => (1 + w) ^ 2 * Real.exp (-w)) atTop (𝓝 0) := by
    have := ((h 0).add ((h 1).const_mul 2)).add (h 2)
    simp only [mul_zero, add_zero] at this
    exact this.congr fun w => by ring
  have h2 : Tendsto (fun t : ℝ => s * t ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).const_mul_atTop hs
  simpa using (h1.comp h2).const_mul K

/-- **The shift of the energy** for a Gauss factor times a function which is holomorphic and
polynomially bounded in the strip, at almost every spatial momentum. -/
theorem integral_gauss_lower {F : (Fin 4 → ℂ) → ℂ} {s η : ℝ} (hs : 0 < s) (h0 : 0 ≤ η)
    (h1 : η ≤ 1 / 2) (hr : Integrable fun l : E4 => gaussAt s (castE l) * F (castE l))
    (hl : Integrable fun l : E4 => gaussAt s (lower η l) * F (lower η l))
    (hF : ∀ᵐ q : Fin 3 → ℝ,
      DifferentiableOn ℂ (fun z => F (energy z q)) {z | -(1 / 2) ≤ z.im ∧ z.im ≤ 0} ∧
        ∃ K : ℝ, ∀ x y : ℝ, 0 ≤ y → y ≤ 1 / 2 → ‖F (energy (x - y * I) q)‖ ≤ K * (1 + |x|) ^ 4) :
    ∫ l : E4, gaussAt s (lower η l) * F (lower η l) =
      ∫ l : E4, gaussAt s (castE l) * F (castE l) := by
  refine integral_lower_energy (Φ := fun z => gaussAt s z * F z) h0 hr hl ?_
  filter_upwards [hF] with q ⟨hd, K, hK⟩
  have hg : Differentiable ℂ fun z => gaussAt s (energy z q) := by
    have : (fun z => gaussAt s (energy z q)) =
        fun z => cexp (-(s * (z ^ 2 + ∑ j, (q j : ℂ) ^ 2))) := by
      funext z
      simp [gaussAt, energy, Fin.sum_univ_succ]
    rw [this]
    fun_prop
  refine ⟨hg.differentiableOn.mul (hd.mono fun z hz => ⟨by linarith [hz.1], hz.2⟩), _,
    tendsto_gauss (Real.exp (s * (1 / 4)) * (|K| * (16 * (1 + 1 / s) ^ 2))) hs,
    fun x y hy hy' => ?_⟩
  have b1 : ‖gaussAt s (energy (x - y * I) q)‖ ≤
      Real.exp (s * (1 / 4)) * Real.exp (-(s * |x| ^ 2)) := by
    rw [← lower_cons, norm_gaussAt_lower]
    have : x ^ 2 ≤ sqE (Fin.cons x q : Fin 4 → ℝ) := by
      simp only [sqE, Fin.sum_univ_succ, Fin.cons_zero]
      exact le_add_of_nonneg_right (by positivity)
    rw [sq_abs]
    gcongr
    nlinarith
  have b2 : ‖F (energy (x - y * I) q)‖ ≤
      |K| * (16 * (1 + 1 / s) ^ 2 * (1 + s * |x| ^ 2) ^ 2) := by
    refine (hK x y hy (by linarith)).trans ((mul_le_mul_of_nonneg_right (le_abs_self K)
      (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg K)))
    have h2 : (1 + |x|) ^ 2 ≤ 4 * ((1 + 1 / s) * (1 + s * |x| ^ 2)) := by
      have e : (1 + 1 / s) * (1 + s * |x| ^ 2) = 1 + 1 / s + s * |x| ^ 2 + |x| ^ 2 := by
        field_simp; ring
      have : 0 ≤ 1 / s := by positivity
      have : 0 ≤ s * |x| ^ 2 := by positivity
      rw [e]
      nlinarith [sq_nonneg (1 - |x|)]
    calc (1 + |x|) ^ 4 = ((1 + |x|) ^ 2) ^ 2 := by ring
      _ ≤ (4 * ((1 + 1 / s) * (1 + s * |x| ^ 2))) ^ 2 := by gcongr
      _ = _ := by ring
  rw [norm_mul]
  refine (mul_le_mul b1 b2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  ring

/-- The set of the shifted energies. -/
private theorem strip_eq {z : ℂ} (hz : -(1 / 2) ≤ z.im ∧ z.im ≤ 0) :
    ∃ x y : ℝ, 0 ≤ y ∧ y ≤ 1 / 2 ∧ z = x - y * I :=
  ⟨z.re, -z.im, by linarith [hz.2], by linarith [hz.1], by
    conv_lhs => rw [← re_add_im z]
    push_cast; ring⟩

private theorem denAt_strip_ne {k : E4} {q : Fin 3 → ℝ}
    (hq : 0 < ∑ j, (k (Fin.succ j) + q j) ^ 2) {z : ℂ} (hz : -(1 / 2) ≤ z.im ∧ z.im ≤ 0) :
    denAt (castE k + energy z q) ≠ 0 := by
  obtain ⟨x, y, h0, h1, rfl⟩ := strip_eq hz
  have := denAt_strip k q (x := x) h0 h1
  intro h
  rw [h, norm_zero] at this
  linarith

private theorem differentiable_energy (k : E4) (q : Fin 3 → ℝ) (μ : Fin 4) :
    Differentiable ℂ fun z => (castE k + energy z q) μ := by
  refine Fin.cases ?_ (fun j => ?_) μ
  · exact (differentiable_id (𝕜 := ℂ)).const_add (castE k 0)
  · exact differentiable_const (castE k j.succ + (q j : ℂ))

private theorem differentiableOn_denAt (k : E4) (q : Fin 3 → ℝ) :
    Differentiable ℂ fun z => denAt (castE k + energy z q) := by
  have h := differentiable_energy k q
  have h1 : Differentiable ℂ fun z => ∑ μ, (castE k + energy z q) μ ^ 2 :=
    Differentiable.fun_sum fun μ _ => (h μ).fun_pow 2
  have h2 : Differentiable ℂ fun z => 2 * I * (castE k + energy z q) 0 := (h 0).const_mul _
  simp only [denAt]
  exact h1.fun_add h2

private theorem differentiable_num (k : E4) (q : Fin 3 → ℝ) :
    Differentiable ℂ fun z => numE 1 (restE 1 - (castE k + energy z q)) := by
  have h (μ : Fin 4) : Differentiable ℂ fun z => energy z q μ • gammaE μ := by
    refine Differentiable.smul_const ?_ _
    refine Fin.cases ?_ (fun j => ?_) μ
    · exact differentiable_id
    · exact differentiable_const (q j : ℂ)
  have h1 : Differentiable ℂ fun z => ∑ μ, energy z q μ • gammaE μ :=
    Differentiable.fun_sum fun μ _ => h μ
  simp only [numE_sub, slashE]
  exact h1.const_add _

theorem differentiableOn_propAt {k : E4} {q : Fin 3 → ℝ}
    (hq : 0 < ∑ j, (k (Fin.succ j) + q j) ^ 2) :
    DifferentiableOn ℂ (fun z => propAt (castE k + energy z q))
      {z | -(1 / 2) ≤ z.im ∧ z.im ≤ 0} := by
  have h1 : DifferentiableOn ℂ (fun z => (denAt (castE k + energy z q))⁻¹)
      {z | -(1 / 2) ≤ z.im ∧ z.im ≤ 0} :=
    (differentiableOn_denAt k q).differentiableOn.fun_inv fun z hz => denAt_strip_ne hq hz
  exact h1.fun_smul (differentiable_num k q).differentiableOn

theorem norm_propAt_strip {k : E4} {q : Fin 3 → ℝ}
    (hq : 0 < ∑ j, (k (Fin.succ j) + q j) ^ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ, 0 ≤ y → y ≤ 1 / 2 →
      ‖propAt (castE k + energy (x - y * I) q)‖ ≤ K * (1 + |x|) := by
  set m := ∑ j, (k (Fin.succ j) + q j) ^ 2 with hm
  have hg := one_le_gammaSize
  have hQ : 0 ≤ ∑ j, |q j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2 / m * (8 * gammaSize * (1 + ‖k‖) + gammaSize * (1 + ∑ j, |q j|)), by positivity,
    fun x y h0 h1 => ?_⟩
  have a := denAt_strip k q (x := x) h0 h1
  rw [← hm] at a
  have b : ‖(denAt (castE k + energy (x - y * I) q))⁻¹‖ ≤ 2 / m := by
    rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) hq]
    linarith
  have c : ∑ μ, ‖energy (x - y * I) q μ‖ ≤ |x| + (1 + ∑ j, |q j|) := by
    have : ‖(x : ℂ) - y * I‖ ≤ |x| + 1 := (norm_sub_le _ _).trans (by
      simp only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_nonneg h0]
      linarith)
    simp only [Fin.sum_univ_succ (n := 3), energy, Fin.cons_zero, Fin.cons_succ, Complex.norm_real,
      Real.norm_eq_abs]
    linarith
  rw [propAt, norm_smul, numE_sub, mul_assoc]
  refine mul_le_mul b ((norm_add_le _ _).trans ((add_le_add (norm_numE_cast_le k)
    ((norm_slashE_sum_le _).trans (mul_le_mul_of_nonneg_left c (by linarith)))).trans ?_))
    (norm_nonneg _) (by positivity)
  have hx := abs_nonneg x
  have h2 : 0 ≤ gammaSize * |x| := by positivity
  nlinarith [mul_nonneg h2 (norm_nonneg k), mul_nonneg h2 hQ]

/-! ### The words -/

/-- The sum over the index of the inner photon. -/
noncomputable def wordAt (c : Fin 4 × Fin 4) (κ : Fin 4 → E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4)
    (z : Fin 4 → ℂ) : ℂ := ∑ ν, lineWord (dressedAt κ z ν c.1 c.2) a u ρ

theorem chordAt_eq (s : ℝ) (c : Fin 4 × Fin 4) (κ : Fin 4 → E4) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) (z : Fin 4 → ℂ) : chordAt s c κ a u ρ z = gaussAt s z * wordAt c κ a u ρ z := rfl

/-- The projected line is linear in each segment, hence continuous and differentiable. -/
theorem differentiableOn_lineWord {S : ℂ → Fin 4 → Mat} {U : Set ℂ}
    (h : ∀ r, DifferentiableOn ℂ (fun z => S z r) U) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    DifferentiableOn ℂ (fun z => lineWord (S z) a u ρ) U := by
  have h1 := ((((((h 0).fun_mul (differentiableOn_const (gammaE (a 0)))).fun_mul (h 1)).fun_mul
    (differentiableOn_const (gammaE (a 1)))).fun_mul (h 2)).fun_mul
      (differentiableOn_const (gammaE (a 2)))).fun_mul (h 3) |>.fun_mul
        (differentiableOn_const (pauliE 1 u ρ))
  exact (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 4) ℂ ℂ)).differentiable
    |>.comp_differentiableOn h1

theorem continuous_lineWord {X : Type*} [TopologicalSpace X] {S : X → Fin 4 → Mat}
    (h : ∀ r, Continuous fun x => S x r) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Continuous fun x => lineWord (S x) a u ρ := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  unfold lineWord
  fun_prop

theorem differentiableOn_wordAt {κ : Fin 4 → E4} {q : Fin 3 → ℝ}
    (hq : ∀ r, 0 < ∑ j, (κ r (Fin.succ j) + q j) ^ 2) (c : Fin 4 × Fin 4) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) : DifferentiableOn ℂ (fun z => wordAt c κ a u ρ (energy z q))
      {z | -(1 / 2) ≤ z.im ∧ z.im ≤ 0} := by
  refine DifferentiableOn.fun_sum fun ν _ => differentiableOn_lineWord (fun r => ?_) a u ρ
  simp only [dressedAt]
  split
  · exact differentiableOn_const _
  · exact (((differentiableOn_const _).fun_mul (differentiableOn_propAt (hq r))).fun_mul
      (differentiableOn_const _))

theorem norm_dressedAt_le (κ : Fin 4 → E4) (z : Fin 4 → ℂ) (ν i j r : Fin 4) :
    ‖dressedAt κ z ν i j r‖ ≤ if r < i ∨ j < r then ‖bare κ r‖ else
      (if r = i then ‖bare κ r‖ * gammaSize else 1) * ‖propAt (castE (κ r) + z)‖ *
        (if r = j then gammaSize * ‖bare κ r‖ else 1) := by
  have hg := one_le_gammaSize
  have h1 : ‖(1 : Mat)‖ ≤ 1 := by
    rw [Matrix.linfty_opNorm_def]
    simp [Matrix.one_apply, apply_ite]
  unfold dressedAt
  split
  · exact le_rfl
  · refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) ?_ (norm_nonneg _) ?_)
    · split
      · exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_gammaE_size_le ν) (norm_nonneg _))
      · exact h1
    · split
      · exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_gammaE_size_le ν)
            (norm_nonneg _))
      · exact h1
    · split <;> positivity

theorem norm_wordAt_strip {κ : Fin 4 → E4} {q : Fin 3 → ℝ}
    (hq : ∀ r, 0 < ∑ j, (κ r (Fin.succ j) + q j) ^ 2) (c : Fin 4 × Fin 4) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) : ∃ K : ℝ, ∀ x y : ℝ, 0 ≤ y → y ≤ 1 / 2 →
      ‖wordAt c κ a u ρ (energy (x - y * I) q)‖ ≤ K * (1 + |x|) ^ 4 := by
  obtain ⟨C, hC, hw⟩ := norm_lineWord_le
  have hg := one_le_gammaSize
  have hr (r : Fin 4) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (ν : Fin 4) (x y : ℝ), 0 ≤ y → y ≤ 1 / 2 →
      ‖dressedAt κ (energy (x - y * I) q) ν c.1 c.2 r‖ ≤ K * (1 + |x|) := by
    obtain ⟨K, hK, h⟩ := norm_propAt_strip (hq r)
    refine ⟨‖bare κ r‖ + (‖bare κ r‖ * gammaSize + 1) * K * (gammaSize * ‖bare κ r‖ + 1),
      by positivity, fun ν x y h0 h1 => (norm_dressedAt_le _ _ _ _ _ _).trans ?_⟩
    have hx := abs_nonneg x
    split
    · refine (le_add_of_nonneg_right (by positivity)).trans (le_mul_of_one_le_right (by positivity)
        (by linarith))
    · have a1 : (if r = c.1 then ‖bare κ r‖ * gammaSize else 1) ≤ ‖bare κ r‖ * gammaSize + 1 := by
        split
        · linarith
        · linarith [mul_nonneg (norm_nonneg (bare κ r)) (by linarith : 0 ≤ gammaSize)]
      have a2 : (if r = c.2 then gammaSize * ‖bare κ r‖ else 1) ≤ gammaSize * ‖bare κ r‖ + 1 := by
        split
        · linarith
        · linarith [mul_nonneg (by linarith : 0 ≤ gammaSize) (norm_nonneg (bare κ r))]
      have a3 := h x y h0 h1
      have a4 : 0 ≤ (if r = c.2 then gammaSize * ‖bare κ r‖ else 1) := by split <;> positivity
      refine (mul_le_mul (mul_le_mul a1 a3 (norm_nonneg _) (by positivity)) a2 a4
        (by positivity)).trans ?_
      have : 0 ≤ ‖bare κ r‖ * (1 + |x|) := by positivity
      nlinarith
  choose K hK h using hr
  refine ⟨4 * (C * (K 0 * K 1 * K 2 * K 3)), fun x y h0 h1 => ?_⟩
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ν _ => (hw _ a u ρ).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (mul_le_mul (h 0 ν x y h0 h1)
      (h 1 ν x y h0 h1) (norm_nonneg _) (mul_nonneg (hK 0) (by positivity))) (h 2 ν x y h0 h1)
        (norm_nonneg _) ?_) (h 3 ν x y h0 h1) (norm_nonneg _) ?_) hC)).trans (le_of_eq ?_))
  · have := hK 0; have := hK 1; positivity
  · have := hK 0; have := hK 1; have := hK 2; positivity
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring

/-- **The inner photon on the shifted path**, if both integrals converge absolutely. -/
theorem integral_chordAt_lower {s η : ℝ} (hs : 0 < s) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2)
    (c : Fin 4 × Fin 4) (κ : Fin 4 → E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4)
    (hr : Integrable fun l : E4 => chordAt s c κ a u ρ (castE l))
    (hl : Integrable fun l : E4 => chordAt s c κ a u ρ (lower η l)) :
    ∫ l : E4, chordAt s c κ a u ρ (lower η l) = ∫ l : E4, chordAt s c κ a u ρ (castE l) := by
  refine integral_gauss_lower (F := wordAt c κ a u ρ) hs h0 h1 hr hl ?_
  filter_upwards [ae_all_iff.2 fun r => ae_spatial_ne (κ r)] with q hq
  exact ⟨differentiableOn_wordAt hq c a u ρ, norm_wordAt_strip hq c a u ρ⟩

/-- The same for the double pole of the electron next to a soft photon. -/
theorem integral_square_lower {s η : ℝ} (hs : 0 < s) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2)
    (hr : Integrable fun l : E4 => gaussAt s (castE l) * (denAt (castE l) ^ 2)⁻¹)
    (hl : Integrable fun l : E4 => gaussAt s (lower η l) * (denAt (lower η l) ^ 2)⁻¹) :
    ∫ l : E4, gaussAt s (lower η l) * (denAt (lower η l) ^ 2)⁻¹ =
      ∫ l : E4, gaussAt s (castE l) * (denAt (castE l) ^ 2)⁻¹ := by
  refine integral_gauss_lower (F := fun z => (denAt z ^ 2)⁻¹) hs h0 h1 hr hl ?_
  filter_upwards [ae_spatial_ne 0] with q hq
  have e (z : ℂ) : castE 0 + energy z q = energy z q := by
    funext μ; simp [castE]
  refine ⟨?_, (2 / ∑ j, ((0 : E4) (Fin.succ j) + q j) ^ 2) ^ 2, fun x y a b => ?_⟩
  · have := (differentiableOn_denAt 0 q).differentiableOn.fun_pow 2 |>.fun_inv
      fun z hz => pow_ne_zero 2 (denAt_strip_ne hq hz)
    exact this.congr fun z _ => by simp only [e]
  · have h := denAt_strip 0 q (x := x) a b
    rw [e] at h
    have hx := abs_nonneg x
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))
    rw [norm_inv, norm_pow, ← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hq]
    linarith

/-! ### The shift that belongs to `s ≥ 1` -/

/-- The shift of the energy for `s ≥ 1`. -/
noncomputable def step (s : ℝ) : ℝ := 1 / (2 * √s)

theorem step_pos {s : ℝ} (hs : 1 ≤ s) : 0 < step s := by
  have : 0 < √s := Real.sqrt_pos.2 (by linarith)
  unfold step; positivity

theorem step_le {s : ℝ} (hs : 1 ≤ s) : step s ≤ 1 / 2 := by
  have : 1 ≤ √s := Real.one_le_sqrt.2 hs
  unfold step
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem step_sq {s : ℝ} (hs : 1 ≤ s) : step s ^ 2 = 1 / (4 * s) := by
  rw [step, div_pow, mul_pow, Real.sq_sqrt (by linarith)]
  norm_num

theorem ratio_step {s : ℝ} (hs : 1 ≤ s) (l : E4) : ratio (step s) l = 4 * (s * sqE l) := by
  rw [ratio, step_sq hs]; field_simp

theorem denAt_lower_ne {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 2) (z : E4) : denAt (lower η z) ≠ 0 := by
  have a := height_le z h0.le h1
  have b := height_pos h0 z
  intro h
  rw [h, norm_zero] at a
  linarith

theorem continuous_lower (η : ℝ) (μ : Fin 4) : Continuous fun l : E4 => lower η l μ := by
  unfold lower; fun_prop

theorem continuous_propAt_lower {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 2) (k : E4) :
    Continuous fun l : E4 => propAt (castE k + lower η l) := by
  have h2 : Continuous fun l : E4 => denAt (castE k + lower η l) := by
    have := continuous_lower η
    unfold denAt
    simp only [Pi.add_apply]
    fun_prop
  have h3 : Continuous fun l : E4 => numE 1 (restE 1 - (castE k + lower η l)) := by
    have := continuous_lower η
    simp only [numE_sub, slashE]
    fun_prop
  exact (h2.inv₀ fun l => by rw [castE_add_lower]; exact denAt_lower_ne h0 h1 _).smul h3

theorem continuous_wordAt_lower {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 2) (c : Fin 4 × Fin 4)
    (κ : Fin 4 → E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Continuous fun l : E4 => wordAt c κ a u ρ (lower η l) := by
  refine continuous_finsetSum _ fun ν _ => continuous_lineWord (fun r => ?_) a u ρ
  have h := continuous_propAt_lower h0 h1 (κ r)
  unfold dressedAt
  split
  · exact continuous_const
  · exact (continuous_const.mul h).mul continuous_const

theorem continuous_gaussAt_lower (s η : ℝ) : Continuous fun l : E4 => gaussAt s (lower η l) := by
  have := continuous_lower η
  unfold gaussAt
  fun_prop

/-- **The Gauss integral on the shifted path** for a function with a polynomial bound. -/
theorem gauss_lower_bound {F : (Fin 4 → ℂ) → ℂ} {s A : ℝ} (hs : 1 ≤ s) (m : ℕ)
    (hc : Continuous fun l : E4 => F (lower (step s) l))
    (hA : ∀ l : E4, ‖F (lower (step s) l)‖ ≤ A * (1 + ratio (step s) l) ^ m) :
    Integrable (fun l : E4 => gaussAt s (lower (step s) l) * F (lower (step s) l)) ∧
      ‖(4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∫ l : E4, gaussAt s (lower (step s) l) * F (lower (step s) l)‖ ≤
        moment m * A / s ^ 2 := by
  have hs0 : 0 < s := by linarith
  obtain ⟨h1, h2⟩ := gauss_moment m hs0
  have hb (l : E4) : ‖gaussAt s (lower (step s) l) * F (lower (step s) l)‖ ≤
      Real.exp (1 / 4) * A * (Real.exp (-(s * sqE l)) * (1 + 4 * (s * sqE l)) ^ m) := by
    rw [norm_mul, norm_gaussAt_lower, step_sq hs, show s * (1 / (4 * s)) = 1 / 4 by field_simp]
    refine (mul_le_mul_of_nonneg_left (hA l) (by positivity)).trans (le_of_eq ?_)
    rw [ratio_step hs]; ring
  have hi := h1.const_mul (Real.exp (1 / 4) * A)
  refine ⟨hi.mono' ((continuous_gaussAt_lower s _).mul hc).aestronglyMeasurable (.of_forall hb), ?_⟩
  have h3 := norm_integral_le_of_norm_le hi (.of_forall hb)
  rw [integral_const_mul, h2] at h3
  have hA0 : 0 ≤ A := by
    have := (norm_nonneg _).trans (hA 0)
    exact nonneg_of_mul_nonneg_left this (pow_pos (by linarith [ratio_nonneg (step s) 0]) m)
  have hm := moment_nonneg m
  have hp : ‖(4 * (Real.pi : ℂ) ^ 2)⁻¹‖ = 1 / (4 * Real.pi ^ 2) := by
    rw [norm_inv, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    simp
  have hc : 1 / (4 * Real.pi ^ 2) * Real.exp (1 / 4) ≤ 1 := by
    have e1 : Real.exp (1 / 4) ≤ 3 :=
      (Real.exp_le_exp.2 (by norm_num)).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    have e2 := Real.pi_gt_three
    rw [one_div_mul_eq_div, div_le_one (by positivity)]
    nlinarith
  rw [norm_mul, hp]
  calc _ ≤ 1 / (4 * Real.pi ^ 2) * (Real.exp (1 / 4) * A * (moment m / s ^ 2)) := by gcongr
    _ = 1 / (4 * Real.pi ^ 2) * Real.exp (1 / 4) * (moment m * A / s ^ 2) := by ring
    _ ≤ 1 * (moment m * A / s ^ 2) := by gcongr
    _ = _ := one_mul _

/-- **A place of the inner photon for `s ≥ 1`**, from a bound of the integrand on the shifted
path. -/
theorem norm_chordLine_le {s A : ℝ} (hs : 1 ≤ s) (m : ℕ) {c : Fin 4 × Fin 4} {k₁ k₃ : E4}
    {a : Fin 3 → Fin 4} {u ρ : Fin 4}
    (hr : Integrable fun l : E4 => (Real.exp (-(s * sqE l)) : ℂ) *
      ∑ ν, lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ)
    (hA : ∀ l : E4, ‖wordAt c (segment k₁ k₃) a u ρ (lower (step s) l)‖ ≤
      A * (1 + ratio (step s) l) ^ m) :
    ‖chordLine s c k₁ k₃ a u ρ‖ ≤ moment m * A / s ^ 2 := by
  have h0 := step_pos hs
  have h1 := step_le hs
  obtain ⟨b1, b2⟩ := gauss_lower_bound hs m
    (continuous_wordAt_lower h0 h1 c (segment k₁ k₃) a u ρ) hA
  rw [chordLine_eq, ← integral_chordAt_lower (by linarith) h0.le h1 c _ a u ρ ?_ b1]
  · exact b2
  · simpa only [chordAt, gaussAt_cast, dressedAt_cast] using hr

end QED.FourLoop.OpenPhoton

end
