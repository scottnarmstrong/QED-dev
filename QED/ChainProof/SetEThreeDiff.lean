/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtSmoothParam
public import QED.Integration.LoopParamLimit
import QED.ChainProof.SetDWardParamEuclidean

/-!
# Differentiability of the parametric value `pvL` in the external momenta

The denominator `Q(x, ℓ) + V(x, y)` of the kernel in `(x, ℓ)` is unbounded, but only `V` depends on
the external momenta `y`, and `V` is bounded on the simplex. Divided by its value at `y₀`, the
denominator is a bounded family, so that `differentiableAt_integral_poly_div` applies.

* `differentiableAt_integral_poly_div_add`: the general lemma for `A(x, y) / (D(x) + V(x, y))ᴺ`.
* `eventually_le_symanzikV`: a lower bound `c ≤ V` at `y₀` gives `c / 2 ≤ V` for all `y` near `y₀`.
* `differentiableAt_pvL`: `pvL` is differentiable at `y₀`, from the lower bound at `y₀` and the
  integrable majorant at every `y`.
-/

@[expose] public section

open Complex Matrix MeasureTheory MvPolynomial Filter Topology
open QED.ChainProof.SetDWard QED.ChainProof.SetECtSmooth QED.GradedProof.X1D
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.TwoLoop.Bridge (IsLoopPoly)

namespace QED.ChainProof.SetEThree

section General

variable {ι : Type*} {K : ℕ} {V : ι → (Fin K → Fin 4 → ℝ) → ℂ} {y₀ : Fin K → Fin 4 → ℝ}

/-- A family of polynomials with bounded values is equicontinuous. -/
theorem eventually_norm_sub_le {d : ℕ} (hV : ∀ x, IsLoopPoly K d (V x)) {S : Set ι} {B : ℝ}
    (hB : ∀ x ∈ S, ∀ κ, ‖V x (gridPt d κ)‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 y₀, ∀ x ∈ S, ‖V x y - V x y₀‖ ≤ δ := by
  have hc : Continuous fun y => ∑ κ, ‖gridWt (L := K) d κ y - gridWt d κ y₀‖ * B :=
    continuous_finsetSum _ fun κ _ => (((differentiable_gridWt d κ).continuous.sub
      continuous_const).norm).mul continuous_const
  have h0 := hc.tendsto y₀
  simp only [sub_self, norm_zero, zero_mul, Finset.sum_const_zero] at h0
  filter_upwards [h0.eventually_lt_const hδ] with y hy x hx
  rw [IsLoopPoly.eq_grid (hV x) y, IsLoopPoly.eq_grid (hV x) y₀, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun κ _ => ?_).trans hy.le)
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hB x hx κ) (norm_nonneg _)

/-- **Differentiability of `∫ A(·, y) / (D + V(·, y))ᴺ`** at `y₀` for an unbounded `D` and a
bounded `V`, from the integrability of `A(·, y) / (D + V(·, y₀))ᴺ` at the grid points `y`. -/
theorem differentiableAt_integral_poly_div_add [MeasurableSpace ι] {μ : Measure ι} {n d N : ℕ}
    {A : ι → (Fin K → Fin 4 → ℝ) → ℂ} {D : ι → ℂ} (hA : ∀ x, IsLoopPoly K n (A x))
    (hV : ∀ x, IsLoopPoly K d (V x)) (hDm : AEStronglyMeasurable D μ)
    (hVm : ∀ y, AEStronglyMeasurable (fun x => V x y) μ)
    (hVb : ∀ y, ∃ B : ℝ, ∀ᵐ x ∂μ, ‖V x y‖ ≤ B) {c : ℝ} (hc : 0 < c)
    (h0 : ∀ᵐ x ∂μ, c ≤ ‖D x + V x y₀‖)
    (hAi : ∀ κ, Integrable (fun x => A x (gridPt n κ) * ((D x + V x y₀) ^ N)⁻¹) μ) :
    (∀ᶠ y in 𝓝 y₀, Integrable (fun x => A x y / (D x + V x y) ^ N) μ) ∧
      DifferentiableAt ℝ (fun y => ∫ x, A x y / (D x + V x y) ^ N ∂μ) y₀ := by
  classical
  let E x := D x + V x y₀
  let W x y := (E x)⁻¹ * (D x + V x y)
  have hEm : AEStronglyMeasurable E μ := hDm.add (hVm y₀)
  have hWm : ∀ y, AEStronglyMeasurable (fun x => W x y) μ := fun y =>
    hEm.aemeasurable.inv.aestronglyMeasurable.mul (hDm.add (hVm y))
  have hE : ∀ᵐ x ∂μ, E x ≠ 0 := h0.mono fun x hx => norm_pos_iff.1 (hc.trans_le hx)
  have hW : ∀ x y, E x ≠ 0 → W x y = 1 + (E x)⁻¹ * (V x y - V x y₀) := fun x y h => by
    simp only [W]
    rw [show D x + V x y = E x + (V x y - V x y₀) by simp only [E]; ring, mul_add,
      inv_mul_cancel₀ h]
  have hWn : ∀ x y, c ≤ ‖E x‖ → ‖(E x)⁻¹ * (V x y - V x y₀)‖ ≤ c⁻¹ * ‖V x y - V x y₀‖ :=
    fun x y h => by
      rw [norm_mul, norm_inv]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hc h) (norm_nonneg _)
  choose B hB using hVb
  have hgrid : ∀ᵐ x ∂μ, ∀ κ, ‖V x (gridPt d κ)‖ ≤ ∑ κ, |B (gridPt d κ)| := by
    filter_upwards [ae_all_iff.2 fun κ => hB (gridPt d κ)] with x hx κ
    exact ((hx κ).trans (le_abs_self _)).trans (Finset.single_le_sum
      (f := fun κ => |B (gridPt d κ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ κ))
  have hlow : ∀ᶠ y in 𝓝 y₀, ∀ᵐ x ∂μ, 1 / 2 ≤ ‖W x y‖ := by
    filter_upwards [eventually_norm_sub_le (y₀ := y₀) hV (S := {x | ∀ κ, _ ≤ _})
      (fun x hx => hx) (half_pos hc)] with y hy
    filter_upwards [hgrid, hE, h0] with x h1 h2 h3
    have h4 := (hWn x y h3).trans (mul_le_mul_of_nonneg_left (hy x h1) (inv_pos.2 hc).le)
    rw [show c⁻¹ * (c / 2) = 1 / 2 by field_simp] at h4
    have h5 := norm_sub_le_norm_add (1 : ℂ) ((E x)⁻¹ * (V x y - V x y₀))
    rw [norm_one] at h5
    rw [hW x y h2]
    linarith
  have heq : ∀ y, (fun x => A x y * (E x ^ N)⁻¹ / W x y ^ N) =ᵐ[μ]
      fun x => A x y / (D x + V x y) ^ N := fun y => hE.mono fun x hx => by
    simp only [W, mul_pow, inv_pow]
    have := pow_ne_zero N hx
    field_simp
  have hint : ∀ᶠ y in 𝓝 y₀, ∀ κ : Fin K × Fin 4 → Fin (n + 1),
      Integrable (fun x => A x (gridPt n κ) * (E x ^ N)⁻¹ * (W x y ^ N)⁻¹) μ := by
    filter_upwards [hlow] with y hy κ
    refine (hAi κ).mul_bdd (c := ((1 / 2 : ℝ) ^ N)⁻¹)
      ((hWm y).aemeasurable.pow_const _).inv.aestronglyMeasurable (hy.mono fun x hx => ?_)
    rw [norm_inv, norm_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hx _)
  have hA' : ∀ x, IsLoopPoly K n fun y => A x y * (E x ^ N)⁻¹ := fun x => by
    simpa only [mul_comm] using (hA x).const_mul (E x ^ N)⁻¹
  constructor
  · filter_upwards [hint] with y hy
    refine (integrable_finsetSum Finset.univ fun κ _ =>
      (hy κ).const_mul (gridWt n κ y)).congr (.trans (.of_forall fun x => ?_) (heq y))
    simp only
    rw [IsLoopPoly.eq_grid (hA' x) y, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun κ _ => (mul_assoc _ _ _).symm
  · simp only [← integral_congr_ae (heq _)]
    refine differentiableAt_integral_poly_div hA'
      (fun x => ((IsLoopPoly.const (D x)).add (hV x)).const_mul _) hAi hWm
      (fun y => ⟨1 + c⁻¹ * (B y + B y₀), ?_⟩) one_pos ?_ hint
    · filter_upwards [hE, h0, hB y, hB y₀] with x h1 h2 h3 h4
      rw [hW x y h1]
      refine (norm_add_le _ _).trans (add_le_add norm_one.le ((hWn x y h2).trans ?_))
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h3 h4))
        (inv_pos.2 hc).le
    · exact hE.mono fun x hx => by
        rw [hW x y₀ hx, sub_self, mul_zero, add_zero, norm_one]

end General

section Parametric

variable {L n K : ℕ} (a : Fin (n + 1) → Fin L → ℝ) (M : Fin (n + 1) → ℝ)
  {mom : (Fin K → Fin 4 → ℝ) → Fin (n + 1) → Fin 4 → ℝ}

/-- `V` is quadratic in the external momenta, for any number of loops. -/
theorem isLoopPoly_symanzikV_loopParam (hmom : ∀ i μ, IsLoopPoly K 1 fun y => (mom y i μ : ℂ))
    (z : Fin (n + 1) → ℝ) : IsLoopPoly K 2 fun y => (symanzikV a (mom y) M z : ℂ) := by
  have hd : ∀ {u v : (Fin K → Fin 4 → ℝ) → Fin 4 → ℝ}, (∀ μ, IsLoopPoly K 1 fun y => (u y μ : ℂ)) →
      (∀ μ, IsLoopPoly K 1 fun y => (v y μ : ℂ)) →
      IsLoopPoly K 2 fun y => ((Minkowski.dot (u y) (v y) : ℝ) : ℂ) := fun hu hv => by
    simp only [Minkowski.dot, ofReal_sum, ofReal_mul, mul_assoc]
    exact .sum _ fun μ _ => .sum _ fun ν _ => .const_mul _ ((hu μ).mul (hv ν))
  have hB : ∀ s μ, IsLoopPoly K 1 fun y => (symanzikVector a (mom y) z s μ : ℂ) := fun s μ => by
    simp only [symanzikVector, ofReal_sum, ofReal_mul]
    exact .sum _ fun i _ => .const_mul _ (hmom i μ)
  simp only [symanzikV, ofReal_sub, ofReal_sum, ofReal_mul, ofReal_add]
  exact .sub (.sum _ fun i _ => .const_mul _ ((IsLoopPoly.const _).add (hd (hmom i) (hmom i))))
    (.sum _ fun s _ => .sum _ fun t _ => .const_mul _ (hd (hB s) (hB t)))

/-- `V` is bounded on the simplex. -/
theorem norm_symanzikV_le {x : Fin n → ℝ} (hx : x ∈ simplexSet n)
    (hU : symanzikU a (simplexPoint x) ≠ 0) (p : Fin (n + 1) → Fin 4 → ℝ) :
    ‖(symanzikV a p M (simplexPoint x) : ℂ)‖ ≤ ∑ i, (M i ^ 2 + ∑ μ, p i μ ^ 2) := by
  have hz := simplexPoint_mem_stdSimplex hx
  simpa only [norm_real, Real.norm_eq_abs] using abs_symanzikV_le a p M hz.1 hz.2 hU

variable {c : ℝ} {y₀ : Fin K → Fin 4 → ℝ}

/-- **`hV` near `y₀`**, for all momenta `y`, on and off the mass shell. -/
theorem eventually_le_symanzikV (hmom : ∀ i μ, IsLoopPoly K 1 fun y => (mom y i μ : ℂ))
    (hc : 0 < c) (hV : ∀ x ∈ simplexSet n, symanzikU a (simplexPoint x) ≠ 0 →
      c ≤ symanzikV a (mom y₀) M (simplexPoint x)) :
    ∀ᶠ y in 𝓝 y₀, ∀ x ∈ simplexSet n, symanzikU a (simplexPoint x) ≠ 0 →
      c / 2 ≤ symanzikV a (mom y) M (simplexPoint x) := by
  have h := eventually_norm_sub_le (y₀ := y₀)
    (fun x => isLoopPoly_symanzikV_loopParam a M hmom (simplexPoint x))
    (S := {x | x ∈ simplexSet n ∧ symanzikU a (simplexPoint x) ≠ 0}) (fun x hx κ =>
      (norm_symanzikV_le a M hx.1 hx.2 _).trans (Finset.single_le_sum (f := fun κ => ∑ i, (M i ^ 2 +
        ∑ μ, mom (gridPt 2 κ) i μ ^ 2)) (fun _ _ => by positivity) (Finset.mem_univ κ)))
    (half_pos hc)
  filter_upwards [h] with y hy x hx hU
  have h := hy x ⟨hx, hU⟩
  rw [← ofReal_sub, norm_real, Real.norm_eq_abs] at h
  linarith [neg_abs_le (symanzikV a (mom y) M (simplexPoint x) -
    symanzikV a (mom y₀) M (simplexPoint x)), hV x hx hU]

/-- **`pvL` is differentiable in the external momenta** at `y₀`, for a numerator `P y` whose
shifted values are polynomials in `y`. -/
theorem differentiableAt_pvL (hmom : ∀ i μ, IsLoopPoly K 1 fun y => (mom y i μ : ℂ)) {d : ℕ}
    {P : (Fin K → Fin 4 → ℝ) → MvPolynomial (Fin L × Fin 4) ℂ}
    (hP : ∀ x ℓ, IsLoopPoly K d fun y =>
      eval (fun j => wickArg ℓ j - (loopParamShift a (mom y) x j.1 j.2 : ℂ)) (P y))
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, a i s * y s = 0) → y = 0) (hc : 0 < c)
    (hV : ∀ x ∈ simplexSet n, symanzikU a (simplexPoint x) ≠ 0 →
      c ≤ symanzikV a (mom y₀) M (simplexPoint x))
    (hDom : ∀ y, Integrable (fun z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
      euclNumeratorMajorantLoopParam a (mom y) (P y) c z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume)) :
    DifferentiableAt ℝ (fun y => pvL a (mom y) M (P y)) y₀ := by
  set ν := (volume.restrict (simplexSet n)).prod (volume : Measure (Fin L → Fin 4 → ℝ))
  let D (z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ)) : ℝ :=
    euclQuad (symanzikMatrix a (simplexPoint z.1)) z.2
  let V (z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ)) (y) : ℝ := symanzikV a (mom y) M (simplexPoint z.1)
  have hae : ∀ᵐ z ∂ν, z.1 ∈ simplexSet n ∧ symanzikU a (simplexPoint z.1) ≠ 0 ∧ 0 ≤ D z :=
    (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_posDef_loopParam a hspan)).mono
      fun z hz => ⟨hz.1, hz.2.det_pos.ne', by
        simp only [D, sd_euclQuad_eq_weighted_lineSquares]
        exact Finset.sum_nonneg fun i _ => mul_nonneg ((simplexPoint_mem_stdSimplex hz.1).1 i)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩
  have hZ : Continuous (simplexPoint : (Fin n → ℝ) → Fin (n + 1) → ℝ) :=
    continuous_pi QED.Integration.TwoLoop.continuous_simplexPoint
  have hDm : Measurable D := by
    have : Continuous D := by
      simp only [D, sd_euclQuad_eq_weighted_lineSquares]
      fun_prop
    exact this.measurable
  have hInv : ∀ s t, Measurable fun x => (symanzikMatrix a (simplexPoint x))⁻¹ s t := fun s t => by
    have hA : Continuous fun x => symanzikMatrix a (simplexPoint x) :=
      continuous_matrix fun s t => by simp only [symanzikMatrix, of_apply]; fun_prop
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact hA.matrix_det.measurable.inv.mul (hA.matrix_adjugate.matrix_elem s t).measurable
  have hVm : ∀ y, Measurable fun z => V z y := fun y => by
    have h : Measurable fun x => symanzikV a (mom y) M (simplexPoint x) := by
      simp only [symanzikV, symanzikVector, Minkowski.dot_eq]
      exact .sub (by fun_prop) (Finset.measurable_sum _ fun s _ =>
        Finset.measurable_sum _ fun t _ => (hInv s t).mul (by fun_prop))
    exact h.comp measurable_fst
  have hN : ∀ y, Measurable fun z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
      eval (fun j => wickArg z.2 j - (loopParamShift a (mom y) z.1 j.1 j.2 : ℂ)) (P y) := by
    intro y
    have hS := sd_measurable_loopParamShift a (mom y)
    refine (P y).continuous_eval.measurable.comp (measurable_pi_iff.2 fun j => ?_)
    refine .sub ?_ (by fun_prop)
    unfold wickArg
    split_ifs <;> fun_prop
  have h := differentiableAt_integral_poly_div_add (μ := ν) (N := n + 1) (y₀ := y₀)
    (A := fun z y => eval (fun j => wickArg z.2 j - (loopParamShift a (mom y) z.1 j.1 j.2 : ℂ))
      (P y)) (D := fun z => (D z : ℂ)) (V := fun z y => (V z y : ℂ)) (fun z => hP z.1 z.2)
    (fun z => isLoopPoly_symanzikV_loopParam a M hmom _) (by fun_prop) (fun y => by fun_prop)
    (fun y => ⟨_, hae.mono fun z hz => norm_symanzikV_le a M hz.1 hz.2.1 (mom y)⟩) hc
    (hae.mono fun z hz => ?_) fun κ => ?_
  · refine (h.2.const_mul ((n.factorial : ℂ) * I ^ L)).congr_of_eventuallyEq ?_
    filter_upwards [h.1] with y hy
    rw [pvL, integral_const_mul, mul_assoc, integral_prod _ hy]
    simp only [euclNumeratorKernelLoopParam, ofReal_zero, zero_mul, sub_zero, div_eq_mul_inv, D, V]
  · rw [← ofReal_add, norm_real]
    exact ((hV _ hz.1 hz.2.1).trans (le_add_of_nonneg_left hz.2.2)).trans (le_abs_self _)
  · refine (hDom (gridPt d κ)).mono' ((hN _).mul (by fun_prop)).aestronglyMeasurable
      (hae.mono fun z hz => ?_)
    have h1 := hV _ hz.1 hz.2.1
    rw [norm_mul, norm_inv, norm_pow, ← ofReal_add, norm_real]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (add_pos_of_nonneg_of_pos hz.2.2 hc) _)
      (pow_le_pow_left₀ (add_nonneg hz.2.2 hc.le) ?_ _)) (norm_nonneg _)
    exact (add_le_add_right h1 _).trans (le_abs_self _)

end Parametric

end QED.ChainProof.SetEThree

end
