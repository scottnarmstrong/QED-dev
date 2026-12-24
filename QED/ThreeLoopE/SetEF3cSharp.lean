/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cSharpDefs
public import QED.ThreeLoopE.SetEF3cSharpElem
public import QED.ThreeLoopE.SetESep
import QED.ThreeLoopE.SetEF3cDomFinal
import QED.ThreeLoopE.SetEF3cSharpBlock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The domination theorem for f3c with sharp damping

`cSharp_dominated`: the density of f3c with the forest `{1, P, Q}`, the exact power of the dimension
in every term and the sharp damping of ruling D-70 is bounded on the positive orthant by one
integrable function for all complex `d` with `‖d - 4‖ ≤ 1 / 48`.

The proof adds to `cSub_dominated` a bound of the change of damping of one block,
`cTermP - cTermSharpP`, by a product of functions of one variable (`cShp_change_le`). The product is
invariant under the reflection, so that it also bounds the change of the block `Q`.
-/

public section

open MeasureTheory

namespace QED.ThreeLoopE.SetEF3c

open SetESep SetEShp

variable {α : Fin 8 → ℝ}

private theorem dim_le {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 48) (a : ℝ) :
    ‖d + (a : ℂ)‖ ≤ 1 + |4 + a| := by
  have e : d + (a : ℂ) = (d - 4) + ((4 + a : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]; linarith

private theorem meanP_le (h : ∀ i, 0 < α i) {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 48) :
    ‖cMeanP d α‖ ≤ 1000000 * (α 3 / (α 0 + α 3)) * ‖cG d (cP22 α) (cP23 α) (cP33 α)‖ := by
  have b0 := dim_le hd 0; have b1 := dim_le hd (-1); have b2 := dim_le hd (-2)
  have b3 := dim_le hd 2; have b4 := dim_le hd 4
  norm_num [← sub_eq_add_neg] at b0 b1 b2 b3 b4
  obtain ⟨hz0, hz1⟩ := cSP_mem h
  have hz : ‖(cSP α : ℂ)‖ = cSP α := by rw [Complex.norm_real, Real.norm_of_nonneg hz0.le]
  have b5 : ‖(d - 2) * (cSP α : ℂ) - 2‖ ≤ 5 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hz, Complex.norm_ofNat]
    nlinarith [norm_nonneg (d - 2)]
  have e : α 3 / (α 0 + α 3) = cSP α := rfl
  rw [e, cMeanP]
  simp only [norm_mul, norm_pow, hz, Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc 16 * ‖d - 1‖ * ‖d - 2‖ ^ 2 * ‖d + 2‖ * ‖d + 4‖ * (cSP α * ‖(d - 2) * (cSP α : ℂ) - 2‖)
      ≤ 16 * 4 * 3 ^ 2 * 7 * 9 * (cSP α * 5) := by gcongr
    _ ≤ _ := by linarith

/-- The norm of the change of damping. -/
private theorem change_norm (h : ∀ i, 0 < α i) (d : ℂ) :
    ‖cTermP d α - cTermSharpP d α‖ = α 3 * (α 4 * α 5 * α 6 * α 7) *
      (cUP α ^ (-d.re / 2) * (α 0 + α 3) ^ (-d.re / 2)) *
      (|Real.exp (-(cFP α / cUP α)) - Real.exp (-(α 1 + α 2))| *
        Real.exp (-(α 3 ^ 2 / (α 0 + α 3)))) * ‖cMeanP d α‖ := by
  have hU := cUP_pos h
  have hA := add_pos (h 0) (h 3)
  have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  have ep : ∏ i, (α i : ℂ) ^ (cNu i - 1) = ((α 3 * (α 4 * α 5 * α 6 * α 7) : ℝ) : ℂ) := by
    have : α 3 * (α 4 * α 5 * α 6 * α 7) = α 3 * (α 4 * (α 5 * (α 6 * α 7))) := by ring
    rw [this]
    simp [Fin.prod_univ_succ, cNu]
  have ee : ∀ s : ℝ, Real.exp (-(s + α 3 ^ 2 / (α 0 + α 3))) =
      Real.exp (-s) * Real.exp (-(α 3 ^ 2 / (α 0 + α 3))) := fun s => by
    rw [← Real.exp_add]; congr 1; ring
  have e : cTermP d α - cTermSharpP d α = ((α 3 * (α 4 * α 5 * α 6 * α 7) : ℝ) : ℂ) *
      ((cUP α * (α 0 + α 3) : ℝ) : ℂ) ^ (-d / 2) *
      (((Real.exp (-(cFP α / cUP α)) - Real.exp (-(α 1 + α 2))) *
        Real.exp (-(α 3 ^ 2 / (α 0 + α 3))) : ℝ) : ℂ) * cMeanP d α := by
    rw [cTermP, cTermSharpP, ep, ee, ee]; push_cast; ring
  rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hU hA), Real.norm_of_nonneg (by positivity),
    norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le,
    show (-d / 2).re = -d.re / 2 by simp, Real.mul_rpow hU.le hA.le]

/-- The product of the functions of one variable, in terms of the two scales. -/
private theorem scales_le (h : ∀ i, 0 < α i) :
    α 0 / (α 0 + α 3) * (α 3 / (α 0 + α 3)) * (min (α 0 + α 3) (α 0 + α 3)⁻¹) ^ 2 *
      (cShpR α * (min (cShpN α) (cShpN α)⁻¹) ^ 6) ≤ ∏ i, min (α i) (α i)⁻¹ := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7
  have hN := cShpN_pos h
  have hA := add_pos h0 h3
  have m1 := shp_min_pos hN
  have m0 := shp_min_pos hA
  have hm : ∀ i, 0 < min (α i) (α i)⁻¹ := fun i => shp_min_pos (h i)
  have p0 := hm 0; have p1 := hm 1; have p2 := hm 2; have p3 := hm 3; have p4 := hm 4
  have p5 := hm 5; have p6 := hm 6; have p7 := hm 7
  have r0 := shp_ratio_le h0 (by linarith : α 0 ≤ α 0 + α 3)
  have r3 := shp_ratio_le h3 (by linarith : α 3 ≤ α 0 + α 3)
  have r1 := shp_ratio_le h1 (by unfold cShpN; linarith : α 1 ≤ cShpN α)
  have r2 := shp_ratio_le h2 (by unfold cShpN; linarith : α 2 ≤ cShpN α)
  have r4 := shp_ratio_le h4 (by unfold cShpN; linarith : α 4 ≤ cShpN α)
  have r5 := shp_ratio_le h5 (by unfold cShpN; linarith : α 5 ≤ cShpN α)
  have r6 := shp_ratio_le h6 (by unfold cShpN; linarith : α 6 ≤ cShpN α)
  have r7 := shp_ratio_le h7 (by unfold cShpN; linarith : α 7 ≤ cShpN α)
  generalize min (α 0 + α 3) (α 0 + α 3)⁻¹ = a at *
  generalize min (cShpN α) (cShpN α)⁻¹ = b at *
  rw [Fin.prod_univ_eight]
  calc _ = α 0 / (α 0 + α 3) * a * (α 1 / cShpN α * b) * (α 2 / cShpN α * b) *
        (α 3 / (α 0 + α 3) * a) * (α 4 / cShpN α * b) * (α 5 / cShpN α * b) *
        (α 6 / cShpN α * b) * (α 7 / cShpN α * b) := by unfold cShpR; ring
    _ ≤ _ := by gcongr

/-- **The change of damping of the block `P`** is bounded by a product of functions of one
variable. -/
theorem cShp_change_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℂ, ‖d - 4‖ ≤ 1 / 48 → ∀ α : Fin 8 → ℝ,
    (∀ i, 0 < α i) →
      ‖cTermP d α - cTermSharpP d α‖ ≤ C * ∏ i, shpPhi (1 / 288) (α i) := by
  obtain ⟨C, hC, b⟩ := cShp_weight_le
  refine ⟨9000000 * C, by positivity, fun d hd α h => ?_⟩
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7
  have hU := cUP_pos h
  have hN := cShpN_pos h
  have hR := cShpR_pos h
  have hA := add_pos h0 h3
  have hm := shp_min_pos hN
  have hm1 := shp_min_le_one (cShpN α)
  have hm0 := shp_min_pos hA
  obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := cShp_exponents h
  have hd5 : ‖d‖ ≤ 5 := by simpa using (dim_le hd 0).trans (by norm_num)
  obtain ⟨e, he⟩ : ∃ e, e = -(d.re - 4) / 2 := ⟨_, rfl⟩
  have he' : |e| ≤ 1 / 96 := by
    have := (Complex.abs_re_le_norm (d - 4)).trans hd
    simp only [Complex.sub_re, Complex.re_ofNat] at this
    rw [he, abs_div, abs_neg, abs_two]; linarith
  have ed : -d.re / 2 = -2 + e := by rw [he]; ring
  -- the four estimates
  have W := b d hd5 α h
  have E := shp_exp_sub_le (δ := 1 / 24) hN hR x1 x2 x3 x4 x5 (by norm_num) (by norm_num)
  have V := shp_rpow_le hN hR x1 x6 x7 he'
  have O := shp_outer_le h0 h3 he'
  have M := meanP_le h hd
  obtain ⟨g, hg⟩ : ∃ g, g = ‖cG d (cP22 α) (cP23 α) (cP33 α)‖ := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by rw [hg]; exact norm_nonneg _
  rw [← hg] at W M
  -- the powers of the ratios and of the scale
  have K : cShpR α ^ (1 / 6 : ℝ) * ((min (cShpN α) (cShpN α)⁻¹) ^ (-(2 * (1 / 96)) : ℝ) *
      cShpR α ^ (-(1 / 96) : ℝ)) * ((min (cShpN α) (cShpN α)⁻¹) ^ (1 / 24 : ℝ) *
      cShpR α ^ (-(2 * (1 / 24)) : ℝ)) ≤
      (cShpR α * (min (cShpN α) (cShpN α)⁻¹) ^ 6) ^ (1 / 288 : ℝ) := by
    generalize min (cShpN α) (cShpN α)⁻¹ = m at *
    rw [Real.mul_rpow hR.le (by positivity), ← Real.rpow_natCast m 6, ← Real.rpow_mul hm.le]
    calc _ = cShpR α ^ (1 / 6 : ℝ) * cShpR α ^ (-(1 / 96) : ℝ) * cShpR α ^ (-(2 * (1 / 24)) : ℝ) *
          (m ^ (-(2 * (1 / 96)) : ℝ) * m ^ (1 / 24 : ℝ)) := by ring
      _ = cShpR α ^ (7 / 96 : ℝ) * m ^ ((6 : ℕ) * (1 / 288) : ℝ) := by
          rw [← Real.rpow_add hR, ← Real.rpow_add hR, ← Real.rpow_add hm]; norm_num
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hm.le _)
          exact Real.rpow_le_rpow_of_exponent_ge hR x1 (by norm_num)
  have P := scales_le h
  have eU : cUP α ^ 2 * cUP α ^ (-2 + e) = cUP α ^ e := by
    rw [← Real.rpow_natCast (cUP α) 2, ← Real.rpow_add hU]; congr 1; push_cast; ring
  have ephi : ∏ i, shpPhi (1 / 288) (α i) =
      (∏ i, α i)⁻¹ * (∏ i, min (α i) (α i)⁻¹) ^ (1 / 288 : ℝ) := by
    simp only [shpPhi]
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib,
      Real.finsetProd_rpow _ _ fun i _ => (shp_min_pos (h i)).le]
  have hprod : 0 < ∏ i, α i := Finset.prod_pos fun i _ => h i
  rw [ephi, change_norm h, ed]
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = |Real.exp (-(cFP α / cUP α)) - Real.exp (-(α 1 + α 2))| := ⟨_, rfl⟩
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; exact abs_nonneg _
  rw [← hΔ] at E ⊢
  obtain ⟨X, hX⟩ : ∃ X, X = α 0 / (α 0 + α 3) * (α 3 / (α 0 + α 3)) *
    (min (α 0 + α 3) (α 0 + α 3)⁻¹) ^ 2 := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  rw [← hX] at O P
  have hY0 : 0 < cShpR α * (min (cShpN α) (cShpN α)⁻¹) ^ 6 := by positivity
  have T : α 3 * (α 4 * α 5 * α 6 * α 7) * (cUP α ^ (-2 + e) * (α 0 + α 3) ^ (-2 + e)) *
      (Δ * Real.exp (-(α 3 ^ 2 / (α 0 + α 3)))) * ‖cMeanP d α‖ * ∏ i, α i ≤
      9000000 * C * (∏ i, min (α i) (α i)⁻¹) ^ (1 / 288 : ℝ) := by
    calc _ ≤ α 3 * (α 4 * α 5 * α 6 * α 7) * (cUP α ^ (-2 + e) * (α 0 + α 3) ^ (-2 + e)) *
          (Δ * Real.exp (-(α 3 ^ 2 / (α 0 + α 3)))) * (1000000 * (α 3 / (α 0 + α 3)) * g) *
          ∏ i, α i := by gcongr
      _ = 1000000 * (α 0 * α 3 ^ 2 * (α 0 + α 3) ^ (-2 + e) * (α 3 / (α 0 + α 3)) *
          Real.exp (-(α 3 ^ 2 / (α 0 + α 3)))) *
          (α 1 * α 2 * (α 4 * α 5 * α 6 * α 7) ^ 2 * g) * cUP α ^ (-2 + e) * Δ := by
          rw [Fin.prod_univ_eight]; ring
      _ ≤ 1000000 * (3 * X ^ (1 / 288 : ℝ)) * (C * (cUP α ^ 2 * cShpR α ^ (1 / 6 : ℝ))) *
          cUP α ^ (-2 + e) * Δ := by gcongr
      _ = 3000000 * C * X ^ (1 / 288 : ℝ) * (cShpR α ^ (1 / 6 : ℝ) * cUP α ^ e * Δ) := by
          rw [← eU]; ring
      _ ≤ 3000000 * C * X ^ (1 / 288 : ℝ) * (cShpR α ^ (1 / 6 : ℝ) *
          ((min (cShpN α) (cShpN α)⁻¹) ^ (-(2 * (1 / 96)) : ℝ) * cShpR α ^ (-(1 / 96) : ℝ)) *
          (3 * ((min (cShpN α) (cShpN α)⁻¹) ^ (1 / 24 : ℝ) *
            cShpR α ^ (-(2 * (1 / 24)) : ℝ)))) := by gcongr
      _ = 9000000 * C * X ^ (1 / 288 : ℝ) * (cShpR α ^ (1 / 6 : ℝ) *
          ((min (cShpN α) (cShpN α)⁻¹) ^ (-(2 * (1 / 96)) : ℝ) * cShpR α ^ (-(1 / 96) : ℝ)) *
          ((min (cShpN α) (cShpN α)⁻¹) ^ (1 / 24 : ℝ) *
            cShpR α ^ (-(2 * (1 / 24)) : ℝ))) := by ring
      _ ≤ 9000000 * C * X ^ (1 / 288 : ℝ) *
          (cShpR α * (min (cShpN α) (cShpN α)⁻¹) ^ 6) ^ (1 / 288 : ℝ) := by gcongr
      _ = 9000000 * C * (X * (cShpR α * (min (cShpN α) (cShpN α)⁻¹) ^ 6)) ^ (1 / 288 : ℝ) := by
          rw [Real.mul_rpow hX0.le hY0.le]; ring
      _ ≤ _ := by gcongr
  calc _ ≤ 9000000 * C * (∏ i, min (α i) (α i)⁻¹) ^ (1 / 288 : ℝ) / ∏ i, α i :=
        (le_div_iff₀ hprod).2 T
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- The product majorant is invariant under the reflection. -/
private theorem prod_cSwap (φ : ℝ → ℝ) (α : Fin 8 → ℝ) : ∏ i, φ (cSwap α i) = ∏ i, φ (α i) := by
  rw [Fin.prod_univ_eight, Fin.prod_univ_eight]
  change φ (α 2) * φ (α 1) * φ (α 0) * φ (α 7) * φ (α 6) * φ (α 5) * φ (α 4) * φ (α 3) = _
  ring

/-- **The change from the pilot damping to the sharp damping is dominated.** -/
theorem cSharp_sub_cSub_dominated : SepDom volume {α : Fin 8 → ℝ | ∀ i, 0 < α i}
    (Metric.closedBall 4 (1 / 48)) fun d α => cSharp d α - cSub d α := by
  obtain ⟨C, -, b⟩ := cShp_change_le
  refine ⟨fun α => 2 * C * ∏ i, shpPhi (1 / 288) (α i),
    (integrableOn_shpPhi_prod (by norm_num)).const_mul _, fun d hd α h => ?_⟩
  have hd' : ‖d - 4‖ ≤ 1 / 48 := by simpa [dist_eq_norm] using hd
  have b2 := b d hd' (cSwap α) (cSwap_pos h)
  rw [prod_cSwap] at b2
  beta_reduce
  rw [cSharp_eq, add_sub_cancel_left]
  refine (norm_add_le _ _).trans ((add_le_add (b d hd' α h) b2).trans_eq ?_)
  ring

/-- **The density of f3c with sharp damping is dominated**, uniformly for `‖d - 4‖ ≤ 1 / 48`. -/
theorem cSharp_dominated :
    SepDom volume {α : Fin 8 → ℝ | ∀ i, 0 < α i} (Metric.closedBall 4 (1 / 48)) cSharp :=
  (cSub_dominated.add cSharp_sub_cSub_dominated).mono fun d _ α _ => by
    rw [add_sub_cancel]

/-- The density of f3c with sharp damping is integrable near dimension four. -/
theorem cSharp_integrableOn {d : ℂ} (hd : d ∈ Metric.closedBall (4 : ℂ) (1 / 48)) :
    IntegrableOn (cSharp d) {α : Fin 8 → ℝ | ∀ i, 0 < α i} := by
  obtain ⟨g, hg, b⟩ := cSharp_dominated
  exact Integrable.mono' hg (measurable_cSharp d).aestronglyMeasurable
    ((ae_restrict_iff' SetEOv.measurableSet_ovOrth).2 (Filter.Eventually.of_forall (b d hd)))

end QED.ThreeLoopE.SetEF3c
