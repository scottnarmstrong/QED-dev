/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopSoftC
public import QED.FourLoop.SetFour.LoopZeroC
public import QED.FourLoop.SetFour.LoopRadBound
public import QED.FourLoop.SetFour.InnerLineBound
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Group IV(c): the loop in outer momenta which move with the transfer

If the momenta `k₁`, `k₃` of the photons move with `r` times the momentum transfer, the derivative
of the loop in the transfer is `fourSoft + r • fourSlope`, where `fourSlope` is the derivative of
the loop without transfer in the common shift of `k₁` and `k₃`.

* `hasDerivAt_fourE_moved`: this derivative;
* `integral_sum_fourSlope`: the integral of `fourSlope` over the loop momentum, summed over the
  orders of the photons and over the masses with weights of sum zero, vanishes, because the loop
  without transfer vanishes for all `k₁`, `k₃`.
-/

@[expose] public section

open Complex MeasureTheory Matrix Filter Topology
open QED.TotalProof.Lbl
open QED.FourLoop.InnerLight (propAt)
open QED.FourLoop.LoopB

namespace QED.FourLoop.LoopC

open QED.FourLoop.Ring

/-! ### The loop at given momenta of its lines -/

/-- The propagator of mass `M` at a real Euclidean momentum. -/
noncomputable def lineM (M : ℝ) (q : E4) : Mat := propAt M (massAt M 0) (castE q)

/-- The trace of four vertices and four lines. -/
noncomputable def fourWord (N S : Fin 4 → Mat) : ℂ :=
  trace (N 0 * S 0 * (N 1 * S 1) * (N 2 * S 2) * (N 3 * S 3))

/-- The vertices of the loop in the order `i`. -/
noncomputable def fourVert (i : Fin 6) (a : Fin 3 → Fin 4) (u : Fin 4) : Fin 4 → Mat :=
  Fin.cons (gammaE u) fun j => gammaE (a (source i j))

/-- The momenta of the four lines, for the momenta `r` of the three photons. -/
def fourLine {V : Type*} [AddCommGroup V] (i : Fin 6) (r : Fin 3 → V) (L : V) : Fin 4 → V :=
  ![L - (r (source i 0) + r (source i 1) + r (source i 2)),
    L - (r (source i 1) + r (source i 2)), L - r (source i 2), L]

/-- The momenta of the photons at the transfer `x`, for `k₁` and `k₃` moved by `y`. -/
def threeR {V : Type*} [AddCommGroup V] (x k₁ k₃ : V) : Fin 3 → V := ![k₁, k₃ - k₁, x - k₃]

theorem fourE_eq_word (i : Fin 6) (M : ℝ) (Δ k₁ k₃ L : E4) (a : Fin 3 → Fin 4) (u : Fin 4) :
    fourE i M (massAt M 0) (castE Δ) (castE k₁) (castE k₃) (castE L) a u =
      fourWord (fourVert i a u) fun s => lineM M (fourLine i (threeR Δ k₁ k₃) L s) := by
  have h (j : Fin 3) : threeE (castE Δ) (castE k₁) (castE k₃) j = castE (threeR Δ k₁ k₃ j) := by
    fin_cases j <;> simp [threeE, threeR, castE_sub]
  have ha (k l : E4) : castE k + castE l = castE (k + l) := by funext μ; simp [castE]
  simp only [fourE, h, ha, ← castE_sub]
  rfl

/-- The coefficients of a common direction in the four lines. -/
def fourDir (i : Fin 6) (x y : ℝ) : Fin 4 → ℝ := fourLine i (threeR x y y) 0

theorem fourLine_move (i : Fin 6) (x y t : ℝ) (e k₁ k₃ L : E4) (s : Fin 4) :
    fourLine i (threeR ((t * x) • e) (k₁ + (t * y) • e) (k₃ + (t * y) • e)) L s =
      fourLine i (threeR 0 k₁ k₃) L s + (t * fourDir i x y s) • e := by
  have h (j : Fin 3) : threeR ((t * x) • e) (k₁ + (t * y) • e) (k₃ + (t * y) • e) j =
      threeR 0 k₁ k₃ j + (t * threeR x y y j) • e := by
    fin_cases j <;> simp only [threeR, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> module
  fin_cases s <;> simp only [fourLine, fourDir, h, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] <;> module

/-! ### The derivative -/

/-- The derivative of `fourWord` if the line `s` moves with `c s` in the direction `ρ`. -/
noncomputable def fourTurn (N : Fin 4 → Mat) (M : ℝ) (ρ : Fin 4) (c : Fin 4 → ℝ)
    (q : Fin 4 → E4) : ℂ :=
  ∑ s, -(c s : ℂ) * fourWord N fun j =>
    if j = s then lineM M (q j) * gammaE ρ * lineM M (q j) else lineM M (q j)

theorem fourTurn_add (N : Fin 4 → Mat) (M : ℝ) (ρ : Fin 4) (c c' : Fin 4 → ℝ) (r : ℝ)
    (q : Fin 4 → E4) : fourTurn N M ρ (fun s => c s + r * c' s) q =
      fourTurn N M ρ c q + r * fourTurn N M ρ c' q := by
  simp only [fourTurn, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  push_cast
  ring

theorem fourDir_add (i : Fin 6) (y : ℝ) :
    fourDir i 1 y = fun s => fourDir i 1 0 s + y * fourDir i 0 1 s := by
  funext s
  have h (j : Fin 3) : threeR 1 y y j = threeR 1 0 0 j + y * threeR 0 1 1 j := by
    fin_cases j <;> simp [threeR]
    ring
  fin_cases s <;> simp [fourDir, fourLine, h] <;> ring

theorem lineM_eq {M : ℝ} (hM : M ≠ 0) (q : E4) :
    lineM M q = (M : ℂ)⁻¹ • propE (M⁻¹ • q) := by
  rw [lineM, propAt_scale hM, ← propAt_one, castE_smul]
  push_cast
  rfl

open scoped Matrix.Norms.Operator

theorem hasDerivAt_lineM {M : ℝ} (hM : M ≠ 0) (q : E4) (c : ℝ) (ρ : Fin 4) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => lineM M (q + (t * c) • Pi.single ρ 1))
      (-(c : ℂ) • (lineM M (q + (t₀ * c) • Pi.single ρ 1) * gammaE ρ *
        lineM M (q + (t₀ * c) • Pi.single ρ 1))) t₀ := by
  set k : E4 := M⁻¹ • (q + (t₀ * c) • Pi.single ρ 1) with hk
  have h := hasDerivAt_propAt k ((M⁻¹ * c : ℝ) : ℂ) ρ
  have h1 : HasDerivAt (fun t : ℝ => t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
  have h2 := h.scomp_of_eq t₀ h1 (sub_self t₀).symm
  refine ((h2.const_smul (M : ℂ)⁻¹).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
  · rw [lineM_eq hM, ← hk, one_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← neg_smul]
    congr 1
    push_cast
    ring
  · have e : castE k + ((M⁻¹ * c : ℝ) : ℂ) • castE ((t - t₀) • Pi.single ρ 1) =
        castE (M⁻¹ • (q + (t * c) • Pi.single ρ 1)) := by
      funext μ
      simp only [hk, castE, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    simp only [Function.comp_apply, Pi.smul_apply, e]
    rw [lineM_eq hM, propAt_one]

theorem hasDerivAt_fourWord (N : Fin 4 → Mat) {S : Fin 4 → ℝ → Mat} {S' : Fin 4 → Mat} {t₀ : ℝ}
    (h : ∀ s, HasDerivAt (S s) (S' s) t₀) :
    HasDerivAt (fun t => fourWord N fun s => S s t)
      (∑ s, fourWord N fun j => if j = s then S' j else S j t₀) t₀ := by
  have h1 := ((((h 0).const_mul (N 0)).mul ((h 1).const_mul (N 1))).mul
    ((h 2).const_mul (N 2))).mul ((h 3).const_mul (N 3))
  refine (((Matrix.traceLinearMap (Fin 4) ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t₀ h1).congr_deriv ?_)
  change Matrix.trace (n := Fin 4) (R := ℂ) _ = _
  simp [fourWord, Fin.sum_univ_four, add_mul, Matrix.mul_assoc, trace_add]

theorem fourWord_smul (N A B : Fin 4 → Mat) (x : ℂ) (s : Fin 4) :
    (fourWord N fun j => if j = s then x • A j else B j) =
      x * fourWord N fun j => if j = s then A j else B j := by
  fin_cases s <;> simp [fourWord]

/-- **The derivative of the loop** in moving lines. -/
theorem hasDerivAt_lines (N : Fin 4 → Mat) {M : ℝ} (hM : M ≠ 0) (ρ : Fin 4) (c : Fin 4 → ℝ)
    (q : Fin 4 → E4) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => fourWord N fun s => lineM M (q s + (t * c s) • Pi.single ρ 1))
      (fourTurn N M ρ c fun s => q s + (t₀ * c s) • Pi.single ρ 1) t₀ := by
  let B (j : Fin 4) : Mat := lineM M (q j + (t₀ * c j) • Pi.single ρ 1)
  let A (j : Fin 4) : Mat := B j * gammaE ρ * B j
  have h (s : Fin 4) : HasDerivAt (fun t : ℝ => lineM M (q s + (t * c s) • Pi.single ρ 1))
      (-(c s : ℂ) • A s) t₀ := hasDerivAt_lineM hM (q s) (c s) ρ t₀
  refine (hasDerivAt_fourWord N h).congr_deriv (Finset.sum_congr rfl fun s _ => ?_)
  refine Eq.trans ?_ (fourWord_smul N A B (-(c s : ℂ)) s)
  refine congrArg _ (funext fun j => ?_)
  by_cases h : j = s
  · subst h; simp only [ite_true]
  · simp only [h, ite_false, B]

/-- The derivative of the loop without transfer in the common shift of `k₁` and `k₃` along `ρ`. -/
noncomputable def fourSlope (i : Fin 6) (M : ℝ) (k₁ k₃ L : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    ℂ := fourTurn (fourVert i a u) M ρ (fourDir i 0 1) (fourLine i (threeR 0 k₁ k₃) L)

/-- **The derivative of the loop in the transfer**, if `k₁` and `k₃` move with `r` times the
transfer. -/
theorem hasDerivAt_fourE_moved (i : Fin 6) {M : ℝ} (hM : M ≠ 0) (r : ℝ) (k₁ k₃ L : E4)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    HasDerivAt (fun t : ℝ => fourE i M (massAt M 0) (castE (t • Pi.single ρ 1))
      (castE k₁ + (r : ℂ) • castE (t • Pi.single ρ 1))
      (castE k₃ + (r : ℂ) • castE (t • Pi.single ρ 1)) (castE L) a u)
      (fourSoft i M k₁ k₃ L a u ρ + r * fourSlope i M k₁ k₃ L a u ρ) 0 := by
  have key (r : ℝ) : HasDerivAt (fun t : ℝ => fourE i M (massAt M 0) (castE (t • Pi.single ρ 1))
      (castE k₁ + (r : ℂ) • castE (t • Pi.single ρ 1))
      (castE k₃ + (r : ℂ) • castE (t • Pi.single ρ 1)) (castE L) a u)
      (fourTurn (fourVert i a u) M ρ (fourDir i 1 0) (fourLine i (threeR 0 k₁ k₃) L) +
        r * fourSlope i M k₁ k₃ L a u ρ) 0 := by
    have h := hasDerivAt_lines (fourVert i a u) hM ρ (fourDir i 1 r)
      (fourLine i (threeR 0 k₁ k₃) L) 0
    simp only [zero_mul, zero_smul, add_zero] at h
    rw [fourDir_add, fourTurn_add] at h
    refine h.congr_of_eventuallyEq (.of_forall fun t => ?_)
    have e (k : E4) : castE k + (r : ℂ) • castE (t • Pi.single ρ 1) =
        castE (k + (t * r) • Pi.single ρ 1) := by
      funext μ
      simp only [castE, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    have h1 := fourLine_move i 1 r t (Pi.single ρ 1) k₁ k₃ L
    simp only [mul_one] at h1
    simp only [e, fourE_eq_word, h1, fourDir_add i r]
  have h0 := key 0
  simp only [ofReal_zero, zero_smul, add_zero, zero_mul] at h0
  rw [(hasDerivAt_fourE i hM k₁ k₃ L a u ρ).unique h0]
  exact key r

/-! ### The integral -/

theorem lineM_le {M : ℝ} (hM : M ≠ 0) : ∃ K, 0 ≤ K ∧ ∀ q, ‖lineM M q‖ ≤ K * decay q := by
  refine ⟨|M|⁻¹ * (7 * (1 + |M|)), by positivity, fun q => ?_⟩
  have h : decay (M⁻¹ • q) ≤ (1 + |M|) * decay q := by
    have h0 : 0 < |M| := abs_pos.2 hM
    have hx := norm_nonneg q
    rw [decay, decay, norm_smul, norm_inv, Real.norm_eq_abs, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : |M| * (|M|⁻¹ * ‖q‖) = ‖q‖ := by field_simp
    nlinarith [mul_nonneg (inv_nonneg.2 h0.le) hx]
  rw [lineM_eq hM, norm_smul, norm_inv, norm_real, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((propE_le _).trans ?_) (by positivity)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem decay_shift (L b : E4) {B : ℝ} (hb : ‖b‖ ≤ B) : decay (L + b) ≤ (1 + B) * decay L := by
  have h : ‖L‖ ≤ ‖L + b‖ + ‖b‖ := by simpa using norm_sub_le (L + b) b
  have hB := (norm_nonneg b).trans hb
  rw [decay, decay, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [norm_nonneg (L + b), mul_nonneg hB (norm_nonneg (L + b))]

theorem fourWord_le (N : Fin 4 → Mat) (hN : ∀ j, ‖N j‖ ≤ 1) (S : Fin 4 → Mat) :
    ‖fourWord N S‖ ≤ 4 * ∏ j, ‖S j‖ := by
  have h (j : Fin 4) : ‖N j * S j‖ ≤ ‖S j‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hN j))
  refine (InnerLight.norm_trace_le _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [Fin.prod_univ_four]
  refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul (h 0) (h 1) (norm_nonneg _) (norm_nonneg _)))
      (h 2) (norm_nonneg _) (by positivity))) (h 3) (norm_nonneg _) (by positivity))

/-- **The bound of the derivative**: five powers of the loop momentum, uniform in small shifts. -/
theorem fourTurn_le {M : ℝ} (hM : M ≠ 0) (N : Fin 4 → Mat) (hN : ∀ j, ‖N j‖ ≤ 1) (ρ : Fin 4)
    (c : Fin 4 → ℝ) (B : ℝ) : ∃ K, ∀ (L : E4) (b : Fin 4 → E4), (∀ s, ‖b s‖ ≤ B) →
      ‖fourTurn N M ρ c fun s => L + b s‖ ≤ K * decay L ^ 5 := by
  obtain ⟨K, hK, h⟩ := lineM_le hM
  refine ⟨∑ s, |c s| * (4 * (K * (1 + B)) ^ 5), fun L b hb => ?_⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  have hd := (decay_pos L).le
  set A := K * (1 + B) with hA
  have hA0 : 0 ≤ A := by positivity
  have h1 (j : Fin 4) : ‖lineM M (L + b j)‖ ≤ A * decay L := by
    refine (h _).trans ?_
    rw [hA, mul_assoc]
    exact mul_le_mul_of_nonneg_left (decay_shift L (b j) (hb j)) hK
  have h2 (j : Fin 4) : ‖lineM M (L + b j) * gammaE ρ * lineM M (L + b j)‖ ≤
      (A * decay L) ^ 2 := by
    refine (norm_mul_le _ _).trans ?_
    rw [pow_two]
    refine mul_le_mul ((norm_mul_le _ _).trans ?_) (h1 j) (norm_nonneg _) (by positivity)
    exact (mul_le_of_le_one_right (norm_nonneg _) (gammaE_norm_le ρ)).trans (h1 j)
  rw [fourTurn, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_mul, norm_neg, norm_real, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((fourWord_le N hN _).trans ?_) (abs_nonneg _)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h3 : ∏ j, ‖if j = s then lineM M (L + b j) * gammaE ρ * lineM M (L + b j) else
      lineM M (L + b j)‖ ≤ ∏ j, (A * decay L) ^ (if j = s then 2 else 1) := by
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    split_ifs
    · exact h2 j
    · rw [pow_one]; exact h1 j
  refine h3.trans (le_of_eq ?_)
  have h4 : ∀ s : Fin 4, ∑ j : Fin 4, (if j = s then 2 else 1) = 5 := by decide
  rw [Finset.prod_pow_eq_pow_sum, h4 s, mul_pow]

theorem continuous_lineM {M : ℝ} (hM : M ≠ 0) : Continuous (lineM M) := by
  have e : lineM M = fun q => (M : ℂ)⁻¹ • propE (M⁻¹ • q) := funext (lineM_eq hM)
  rw [e]
  exact (continuous_propE.comp (continuous_const_smul M⁻¹)).const_smul (M : ℂ)⁻¹

theorem continuous_fourTurn {M : ℝ} (hM : M ≠ 0) (N : Fin 4 → Mat) (ρ : Fin 4) (c : Fin 4 → ℝ) :
    Continuous (fourTurn N M ρ c) := by
  unfold fourTurn fourWord
  refine continuous_finsetSum _ fun s _ => continuous_const.mul ?_
  have h (j : Fin 4) : Continuous fun q : Fin 4 → E4 =>
      if j = s then lineM M (q j) * gammaE ρ * lineM M (q j) else lineM M (q j) := by
    have h1 : Continuous fun q : Fin 4 → E4 => lineM M (q j) :=
      (continuous_lineM hM).comp (continuous_apply j)
    split_ifs
    · exact (h1.mul continuous_const).mul h1
    · exact h1
  exact Continuous.matrix_trace ((((continuous_const.mul (h 0)).mul
    (continuous_const.mul (h 1))).mul (continuous_const.mul (h 2))).mul
      (continuous_const.mul (h 3)))

theorem integrable_decay : Integrable fun L : E4 => decay L ^ 5 := by
  have h : Integrable fun L : E4 => (1 + ‖L‖) ^ (-(5 : ℝ)) :=
    integrable_one_add_norm (by simp; norm_num)
  refine h.congr (.of_forall fun L => ?_)
  have h0 : (0 : ℝ) ≤ 1 + ‖L‖ := by positivity
  simp only [decay]
  rw [Real.rpow_neg h0, inv_pow, ← Real.rpow_natCast]
  norm_num

theorem fourVert_le (i : Fin 6) (a : Fin 3 → Fin 4) (u : Fin 4) (j : Fin 4) :
    ‖fourVert i a u j‖ ≤ 1 := by
  refine Fin.cases ?_ (fun j => ?_) j <;> exact gammaE_norm_le _

/-- **The integral of the slope vanishes**, summed over the orders and over the masses `M f` with
weights of sum zero. -/
theorem integral_sum_fourSlope {ι : Type*} [Fintype ι] {c : ι → ℂ} {M : ι → ℝ}
    (hc : ∑ f, c f = 0) (hM : ∀ f, 0 < M f) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    (∀ i f, Integrable fun L : E4 => fourSlope i (M f) k₁ k₃ L a u ρ) ∧
      ∫ L : E4, ∑ f, c f * ∑ i, fourSlope i (M f) k₁ k₃ L a u ρ = 0 := by
  let e : E4 := Pi.single ρ 1
  let b (i : Fin 6) (t : ℝ) (s : Fin 4) : E4 :=
    fourLine i (threeR 0 k₁ k₃) 0 s + (t * fourDir i 0 1 s) • e
  have hb (i : Fin 6) (t : ℝ) (L : E4) (s : Fin 4) :
      fourLine i (threeR 0 k₁ k₃) L s + (t * fourDir i 0 1 s) • e = L + b i t s := by
    have : fourLine i (threeR 0 k₁ k₃) L s = L + fourLine i (threeR 0 k₁ k₃) 0 s := by
      fin_cases s <;> simp [fourLine, sub_eq_add_neg]
    rw [this, add_assoc]
  let F (t : ℝ) (L : E4) : ℂ := ∑ f, c f * ∑ i, fourE i (M f) (massAt (M f) 0) 0
    (castE (k₁ + t • e)) (castE (k₃ + t • e)) (castE L) a u
  let F' (t : ℝ) (L : E4) : ℂ := ∑ f, c f * ∑ i,
    fourTurn (fourVert i a u) (M f) ρ (fourDir i 0 1) fun s => L + b i t s
  have hF (t : ℝ) := integral_fourE_zero hc hM (k₁ + t • e) (k₃ + t • e) a u
  have hd (L : E4) (t : ℝ) : HasDerivAt (fun t => F t L) (F' t L) t := by
    refine HasDerivAt.fun_sum fun f _ => (HasDerivAt.fun_sum fun i _ => ?_).const_mul (c f)
    have h := hasDerivAt_lines (fourVert i a u) (hM f).ne' ρ (fourDir i 0 1)
      (fourLine i (threeR 0 k₁ k₃) L) t
    have h1 (t : ℝ) (s : Fin 4) := fourLine_move i 0 1 t e k₁ k₃ L s
    have h0 : (0 : Fin 4 → ℂ) = castE 0 := by funext μ; simp [castE]
    simp only [mul_zero, zero_smul, mul_one] at h1
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
    · exact congrArg _ (funext fun s => hb i t L s)
    · simp only [h0, fourE_eq_word, h1]
      rfl
  have hB : ∃ B, ∀ (i : Fin 6) (t : ℝ), t ∈ Metric.ball (0 : ℝ) 1 → ∀ s, ‖b i t s‖ ≤ B := by
    refine ⟨∑ i, ∑ s, (‖fourLine i (threeR 0 k₁ k₃) 0 s‖ + |fourDir i 0 1 s| * ‖e‖),
      fun i t ht s => ?_⟩
    have ht' : |t| ≤ 1 := by simpa using (mem_ball_zero_iff.1 ht).le
    have h1 : ‖b i t s‖ ≤ ‖fourLine i (threeR 0 k₁ k₃) 0 s‖ + |fourDir i 0 1 s| * ‖e‖ := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) ht') (norm_nonneg _)
    refine h1.trans ((Finset.single_le_sum (f := fun s => ‖fourLine i (threeR 0 k₁ k₃) 0 s‖ +
      |fourDir i 0 1 s| * ‖e‖) (fun _ _ => by positivity) (Finset.mem_univ s)).trans ?_)
    exact Finset.single_le_sum (f := fun i => ∑ s, (‖fourLine i (threeR 0 k₁ k₃) 0 s‖ +
      |fourDir i 0 1 s| * ‖e‖)) (fun _ _ => by positivity) (Finset.mem_univ i)
  obtain ⟨B, hB⟩ := hB
  choose K hK using fun (i : Fin 6) (f : ι) =>
    fourTurn_le (hM f).ne' (fourVert i a u) (fourVert_le i a u) ρ (fourDir i 0 1) B
  have hcont (i : Fin 6) (f : ι) (t : ℝ) : Continuous fun L : E4 =>
      fourTurn (fourVert i a u) (M f) ρ (fourDir i 0 1) fun s => L + b i t s :=
    (continuous_fourTurn (hM f).ne' _ ρ _).comp (by fun_prop)
  have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := by simp
  have e0 (i : Fin 6) (f : ι) (L : E4) : fourSlope i (M f) k₁ k₃ L a u ρ =
      fourTurn (fourVert i a u) (M f) ρ (fourDir i 0 1) fun s => L + b i 0 s := by
    rw [fourSlope]
    refine congrArg _ (funext fun s => ?_)
    rw [← hb]
    simp
  refine ⟨fun i f => ?_, ?_⟩
  · simp only [e0]
    exact (integrable_decay.const_mul (K i f)).mono' (hcont i f 0).aestronglyMeasurable
      (.of_forall fun L => hK i f L _ (hB i 0 h0))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure E4))
    (F := F) (F' := F') (x₀ := (0 : ℝ)) (s := Metric.ball 0 1)
    (bound := fun L => (∑ f, ‖c f‖ * ∑ i, K i f) * decay L ^ 5) (Metric.ball_mem_nhds 0 one_pos)
    (.of_forall fun t => (hF t).1.1) (hF 0).1
    (continuous_finsetSum _ fun f _ => continuous_const.mul
      (continuous_finsetSum _ fun i _ => hcont i f 0)).aestronglyMeasurable
    (.of_forall fun L t ht => ?_) (integrable_decay.const_mul _)
    (.of_forall fun L t _ => hd L t)
  · have h1 : (fun t => ∫ L, F t L) = fun _ => 0 := funext fun t => (hF t).2
    rw [h1] at h
    simp only [e0]
    exact h.2.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  · refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun f _ => ?_
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hK i f L _ (hB i t ht)

end QED.FourLoop.LoopC

end
