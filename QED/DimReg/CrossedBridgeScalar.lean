/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.CrossedBridgeLabelCheck
import QED.Integration.SimplexMerge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Scalar projective representation for a crossed-ladder monomial

The checked sector exponents identify the existing continued two-loop values
with convergent projective integrals at the shifted dimensions. The Gamma
factors of the positive integer labels become factorials.
-/

@[expose] public section

open Complex Filter MeasureTheory Topology

namespace QED.DimReg.CrossedBridge

open TwoLoopSESector QED.DimReg.LPChange QED.Integration.ChengWu
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.SimplexMerge (integral_simplex_comp_perm integrableOn_simplex_comp_perm_iff)
open QED.TwoLoop.UnitXGraph

/-- The projective kernel of one group monomial, expressed in the crossed-ladder order. -/
noncomputable def crossedMonomialKernel (m : ℕ) (n : Fin 5 → ℕ) (d : ℂ)
    (z : Fin 5 → ℝ) : ℂ :=
  (∏ i, (z i : ℂ) ^ n i) *
    (gXU (z 0) (z 1) (z 2) (z 3) (z 4) : ℂ) ^ (2 - 3 * d / 2) *
    (gXEn (z 0) (z 1) (z 2) (z 3) (z 4) : ℂ) ^ (d - (↑m + 4))

private theorem sum_crossedLabel {m : ℕ} {n : Fin 5 → ℕ} (h : crossedLabelOK m n = true) :
    ∑ i, crossedLabel n i = 3 * (m : ℤ) + 8 := by
  have hn := crossedLabel_degree h
  simp only [crossedLabel, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [← Nat.cast_sum]
  change ((∑ i, n (crossedLinePerm i) : ℕ) : ℤ) + 5 = _
  rw [Equiv.sum_comp crossedLinePerm n, hn]
  push_cast
  ring

private theorem crossedShift_irr {d : ℂ} (hd : Irr d) (m : ℕ) : Irr (crossedShift m d) := by
  intro q hq
  apply hd (q - (2 * (m : ℚ) + 4))
  push_cast
  unfold crossedShift at hq
  linear_combination hq

private theorem val_eq_projectiveIntegral_sign {n : Fin 5 → ℤ} {D : ℂ}
    (hn : ∀ i, 1 ≤ n i) (hD : Irr D) (hc : sectorData.ReGt (lineNu n) (lineD D) 0 0) :
    val n D = (-1 : ℂ) ^ (∑ i, n i) * crossedLPFamily.integral (fun i => (n i : ℂ)) D := by
  have h := (continuousAt_Iline_pos hn hD).tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  change limUnder (𝓝[≠] (0 : ℂ)) (Iline n D) = _
  rw [h.limUnder_eq, Iline, normF, Jline, ← sectorData.lpIntegral_eq_lpCont _
    (differentiable_lineD D) hc, ← crossedLPFamily_lpPoly_eq]
  have hν : lineNu n 0 = fun i => (n i : ℂ) := by
    funext i
    simp only [lineNu, add_zero]
  simp only [lineD, lineNu, mul_zero, add_zero, FeynmanFamily.integral,
    hν, FeynmanFamily.prefactor, crossedLPFamily, Nat.cast_ofNat,
    div_eq_mul_inv, mul_inv, Finset.prod_inv_distrib]
  ring_nf

private theorem crossedProjExponents {m : ℕ} {n : Fin 5 → ℕ} (h : crossedLabelOK m n = true)
    (d : ℂ) :
    crossedLPFamily.projA (fun i => (crossedLabel n i : ℂ)) (crossedShift m d) =
      ↑m + 4 - d ∧
    crossedLPFamily.projB (fun i => (crossedLabel n i : ℂ)) (crossedShift m d) =
      3 * d / 2 - 2 := by
  have hs : ∑ i, (crossedLabel n i : ℂ) = 3 * (m : ℂ) + 8 := by
    exact_mod_cast sum_crossedLabel h
  constructor <;> simp only [FeynmanFamily.projA, FeynmanFamily.projB, crossedLPFamily,
    crossedShift, Nat.cast_ofNat, hs] <;> ring

private theorem crossedProjIntegrand_perm {m : ℕ} {n : Fin 5 → ℕ}
    (d : ℂ) (z : Fin 5 → ℝ) :
    (∏ i, ((z ∘ crossedLinePerm) i : ℂ) ^ ((crossedLabel n i : ℂ) - 1)) *
        (MvPolynomial.eval (z ∘ crossedLinePerm) crossedLPFamily.U : ℂ) ^ (2 - 3 * d / 2) *
        (MvPolynomial.eval (z ∘ crossedLinePerm) crossedLPFamily.F : ℂ) ^ (d - (↑m + 4)) =
      crossedMonomialKernel m n d z := by
  unfold crossedMonomialKernel
  rw [eval_crossedLPFamily_U, eval_crossedLPFamily_F]
  change _ * (gXU (z 0) (z 1) (z 2) (z 3) (z 4) : ℂ) ^ _ *
    (gXEn (z 0) (z 1) (z 2) (z 3) (z 4) : ℂ) ^ _ = _
  congr 2
  calc
    _ = ∏ i, (z (crossedLinePerm i) : ℂ) ^ n (crossedLinePerm i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, crossedLabel, Int.cast_add, Int.cast_natCast, Int.cast_one,
        add_sub_cancel_right, cpow_natCast]
    _ = _ := Equiv.prod_comp crossedLinePerm (fun i => (z i : ℂ) ^ n i)

/-- A certified monomial has an integrable projective kernel, and its label value equals the
corresponding Gamma-weighted simplex integral with the self-energy normalization. -/
theorem val_crossedMonomial {m : ℕ} (hm : 0 < m) {n : Fin 5 → ℕ}
    (hn : crossedLabelOK m n = true) {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 100) (hirr : Irr d) :
    IntegrableOn (fun y => crossedMonomialKernel m n d (simplexPoint y)) (simplexSet 4) ∧
      (∏ i, ((n i).factorial : ℂ)) * val (crossedLabel n) (crossedShift m d) =
        (-1 : ℂ) ^ (3 * (m : ℤ) + 8) * Gamma (↑m + 4 - d) *
          ∫ y in simplexSet 4, crossedMonomialKernel m n d (simplexPoint y) := by
  let ν : Fin 5 → ℂ := fun i => crossedLabel n i
  let D := crossedShift m d
  let f : (Fin 5 → ℝ) → ℂ := fun z =>
    (∏ i, (z i : ℂ) ^ (ν i - 1)) *
      (MvPolynomial.eval z crossedLPFamily.U : ℂ) ^ (2 - 3 * d / 2) *
      (MvPolynomial.eval z crossedLPFamily.F : ℂ) ^ (d - (↑m + 4))
  have hΓ : ∏ i, Gamma (ν i) = ∏ i, ((n i).factorial : ℂ) := by
    calc
      _ = ∏ i, ((n (crossedLinePerm i)).factorial : ℂ) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [ν, crossedLabel, Int.cast_add, Int.cast_natCast, Int.cast_one,
          Gamma_nat_eq_factorial]
      _ = _ := Equiv.prod_comp crossedLinePerm (fun i => ((n i).factorial : ℂ))
  obtain ⟨hA, hB⟩ := crossedProjExponents hn d
  have ha : 0 < (crossedLPFamily.projA ν D).re := by
    rw [show crossedLPFamily.projA ν D = _ from hA]
    have h := re_le_norm (d - 4)
    simp only [sub_re, re_ofNat] at h
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    simp only [sub_re, add_re, natCast_re, re_ofNat]
    linarith
  have hb : 0 < (crossedLPFamily.projB ν D).re := by
    rw [show crossedLPFamily.projB ν D = _ from hB]
    have h := neg_le_abs ((d - 4).re)
    have h' := (abs_re_le_norm (d - 4)).trans hd
    simp only [sub_re, re_ofNat] at h h'
    simp only [sub_re, div_ofNat_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith
  have hU (z : Fin 5 → ℝ) (hz : ∀ i, 0 < z i) : 0 < MvPolynomial.eval z crossedLPFamily.U := by
    rw [eval_crossedLPFamily_U]
    exact gXU_pos (hz 2) (hz 4) (hz 3) (hz 0) (hz 1)
  have hF (z : Fin 5 → ℝ) (hz : ∀ i, 0 < z i) : 0 < MvPolynomial.eval z crossedLPFamily.F := by
    rw [eval_crossedLPFamily_F]
    have := hz 0
    have := hz 1
    have := hz 2
    have := hz 3
    have := hz 4
    unfold gXEn
    positivity
  have hRe := reGt_crossedLabel hn hd
  have hν : lineNu (crossedLabel n) 0 = ν := by
    funext i
    simp only [ν, lineNu, add_zero]
  have hconv : LPConvergent crossedLPFamily.lpPoly ν D := by
    rw [crossedLPFamily_lpPoly_eq]
    simpa only [hν, lineD, add_zero, mul_zero] using
      sectorData.lpConvergent_of_re (differentiable_lineD D) hRe
  have hproj (y : Fin 4 → ℝ) : crossedLPFamily.projIntegrand ν D y = f (simplexPoint y) := by
    unfold FeynmanFamily.projIntegrand f
    rw [show crossedLPFamily.projA ν D = _ from hA,
      show crossedLPFamily.projB ν D = _ from hB]
    rw [show -(↑m + 4 - d) = d - (↑m + 4) by ring,
      show -(3 * d / 2 - 2) = 2 - 3 * d / 2 by ring]
  have hperm (y : Fin 4 → ℝ) : f (simplexPoint y ∘ crossedLinePerm) =
      crossedMonomialKernel m n d (simplexPoint y) := crossedProjIntegrand_perm d _
  have hset := simplexSet_ae_eq_openSimplex (0 : Fin 4)
  have hi := (lpConvergent_iff_proj crossedLPFamily ν D
    crossedLPFamily_isHomogeneous hU hF ha hb).mp hconv
  have hi' : IntegrableOn (fun y => f (simplexPoint y)) (simplexSet 4) := by
    rw [IntegrableOn, Measure.restrict_congr_set hset, ← IntegrableOn]
    rw [← funext hproj]
    exact hi
  constructor
  · have := (integrableOn_simplex_comp_perm_iff crossedLinePerm f).mpr hi'
    simpa only [hperm] using this
  rw [val_eq_projectiveIntegral_sign (crossedLabel_pos n) (crossedShift_irr hirr m) hRe,
    integral_eq_proj crossedLPFamily ν D crossedLPFamily_isHomogeneous hU hF ha hb hconv,
    show crossedLPFamily.projA ν D = _ from hA, hΓ, sum_crossedLabel hn]
  have he : (∫ y in openSimplex 4, crossedLPFamily.projIntegrand ν D y) =
      ∫ y in simplexSet 4, crossedMonomialKernel m n d (simplexPoint y) := by
    rw [← setIntegral_congr_set hset]
    simp only [hproj]
    simpa only [hperm] using (integral_simplex_comp_perm crossedLinePerm f).symm
  rw [he]
  have hne : (∏ i, ((n i).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (Nat.factorial_ne_zero (n i))
  field_simp

end QED.DimReg.CrossedBridge
