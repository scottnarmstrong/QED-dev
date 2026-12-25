/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblEuclidParts
import QED.TotalProof.LblLoopMoment
import QED.TotalProof.LblLoopFeynman

/-!
# The closed loop integral

`partLoop : PartLoop`: for every order and slot the five-propagator loop integral converges
absolutely and equals `π²` times the integral of `loopTerm` over the Feynman triangle. The proof
takes the merged Feynman formula of `LblLoopFeynman`, translates the loop momentum at fixed
parameters, and applies the moments of `LblLoopMoment`.
-/

public section

open MeasureTheory Set Matrix Complex
open QED.Integration.Feynman

namespace QED.TotalProof.Lbl

/-- The line with Feynman coordinate `r` of `(x, y, 1 - x - y)`. -/
private def lineAt : Fin 3 → Fin 3 := ![1, 2, 0]

private theorem line_table : ∀ (σ : Fin 6) (j : Fin 4), ∃ p q : Fin 3,
    List.Perm [loopLine σ j 0, loopLine σ j 1, loopLine σ j 2, loopLine σ j 3, loopLine σ j 4]
      [lineAt 0, lineAt 1, lineAt 2, lineAt p, lineAt q] ∧
    ∀ r, loopMult σ j (lineAt r) - 1 = lblCopies p q r := by
  decide

/-- The denominator of one loop line. -/
private def lineDen (k₁ k₃ : Fin 4 → ℝ) (r : Fin 3) (L : Fin 4 → ℝ) : ℝ :=
  1 + sqE (L + loopBase k₁ k₃ (lineAt r))

private theorem sqE_nonneg (L : Fin 4 → ℝ) : 0 ≤ sqE L :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem lineDen_continuous (k₁ k₃ : Fin 4 → ℝ) (r : Fin 3) :
    Continuous (lineDen k₁ k₃ r) := by
  unfold lineDen
  exact continuous_const.add (lblLoop_continuous_sqE.comp (by fun_prop))

private theorem lineDen_pos (k₁ k₃ : Fin 4 → ℝ) (r : Fin 3) (L : Fin 4 → ℝ) :
    0 < lineDen k₁ k₃ r L := by
  unfold lineDen
  linarith [sqE_nonneg (L + loopBase k₁ k₃ (lineAt r))]

private theorem lineDen_lower (k₁ k₃ : Fin 4 → ℝ) (r : Fin 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ L, c * (1 + ‖L‖) ^ 2 ≤ lineDen k₁ k₃ r L := by
  set b := loopBase k₁ k₃ (lineAt r) with hb
  refine ⟨(2 * (1 + ‖b‖) ^ 2)⁻¹, by positivity, fun L => ?_⟩
  have h1 : 1 + ‖L‖ ≤ (1 + ‖b‖) * (1 + ‖L + b‖) := by
    have h : ‖L‖ ≤ ‖L + b‖ + ‖b‖ := by simpa using norm_sub_le (L + b) b
    nlinarith [norm_nonneg b, norm_nonneg (L + b)]
  have h2 : (1 + ‖L‖) ^ 2 ≤ (1 + ‖b‖) ^ 2 * (1 + ‖L + b‖) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (1 + ‖L + b‖) ^ 2 ≤ 2 * lineDen k₁ k₃ r L := by
    unfold lineDen
    rw [← hb]
    nlinarith [lblLoop_norm_sq_le (L + b), sq_nonneg (1 - ‖L + b‖)]
  rw [inv_mul_le_iff₀ (by positivity)]
  calc (1 + ‖L‖) ^ 2 ≤ (1 + ‖b‖) ^ 2 * (1 + ‖L + b‖) ^ 2 := h2
    _ ≤ (1 + ‖b‖) ^ 2 * (2 * lineDen k₁ k₃ r L) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

private theorem numE_shift (L b : Fin 4 → ℝ) :
    numE 1 (castE (L + b)) = numE 1 (castE b) - slashE (castE L) := by
  simp only [numE, slashE, castE, Pi.add_apply, ofReal_add, add_smul, Finset.sum_add_distrib]
  abel

/-- Completing the square. -/
private theorem combined_den (k₁ k₃ L : Fin 4 → ℝ) (x y : ℝ) :
    ∑ r, simplexPoint ![x, y] r * lineDen k₁ k₃ r (L - (x • k₁ + y • k₃)) =
      sqE L + loopDen k₁ k₃ x y := by
  rw [Fin.sum_univ_three, lbl_simplexPoint]
  simp [lineDen, lineAt, loopBase, loopDen, denA, sqE, Fin.sum_univ_four]
  ring

private theorem loopDen_pos (k₁ k₃ : Fin 4 → ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y ≤ 1) : 0 < loopDen k₁ k₃ x y := by
  have hz : 0 ≤ 1 - x - y := by linarith
  have h1 := mul_nonneg (sqE_nonneg (k₃ - k₁)) (mul_nonneg hx hy)
  have h2 := mul_nonneg (sqE_nonneg k₁) (mul_nonneg hx hz)
  have h3 := mul_nonneg (sqE_nonneg k₃) (mul_nonneg hy hz)
  unfold loopDen denA
  linarith

/-- The momentum integral at a point of the Feynman triangle. -/
private theorem inner_integral (σ : Fin 6) (j : Fin 4) (k₁ k₃ : Fin 4 → ℝ) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) {p q : Fin 3}
    (hn : ∀ r, loopMult σ j (lineAt r) - 1 = lblCopies p q r) :
    24 * ((lblWeight (lblCopies p q) (simplexPoint ![x, y]) : ℂ) *
      ∫ L : Fin 4 → ℝ, loopWord (loopVertex σ j a u ρ)
          (fun i => numE 1 (castE (L + loopBase k₁ k₃ (loopLine σ j i)))) *
        (((∑ r, simplexPoint ![x, y] r * lineDen k₁ k₃ r L) ^ 5 : ℝ) : ℂ)⁻¹) =
      (Real.pi : ℂ) ^ 2 * loopTerm σ j k₁ k₃ x y a u ρ := by
  have hw : lblWeight (lblCopies p q) (simplexPoint ![x, y]) = loopWeight σ j x y := by
    unfold lblWeight loopWeight
    simp only [← hn, Fin.prod_univ_three, lbl_simplexPoint, lineAt, Matrix.cons_val]
    ring
  rw [hw, ← integral_sub_right_eq_self _ (x • k₁ + y • k₃)]
  simp only [combined_den]
  have hS (L : Fin 4 → ℝ) (i : Fin 5) :
      numE 1 (castE (L - (x • k₁ + y • k₃) + loopBase k₁ k₃ (loopLine σ j i))) =
        loopNumerator k₁ k₃ x y (loopLine σ j i) - slashE (castE L) := by
    rw [show L - (x • k₁ + y • k₃) + loopBase k₁ k₃ (loopLine σ j i) =
      L + (loopBase k₁ k₃ (loopLine σ j i) - x • k₁ - y • k₃) by abel, numE_shift]
    rfl
  simp only [hS]
  rw [mul_left_comm, (lblLoop_word _ _ (loopDen_pos k₁ k₃ hx hy hxy)).2]
  unfold loopTerm
  ring

/-- **The closed loop integral** (Part 3 of the Euclidean form). -/
theorem partLoop : PartLoop := by
  intro σ j k₁ k₃ a u ρ
  obtain ⟨p, q, hperm, hn⟩ := line_table σ j
  let φ : (Fin 4 → ℝ) → ℂ := fun L => loopWord (loopVertex σ j a u ρ)
    (fun i => numE 1 (castE (L + loopBase k₁ k₃ (loopLine σ j i))))
  have hφ : LblGrowth 5 φ := by
    simp only [φ, numE_shift]
    exact lblGrowth_word _ _
  have hprod (L : Fin 4 → ℝ) : ∏ i, (1 + sqE (L + loopBase k₁ k₃ (loopLine σ j i))) =
      (∏ r, lineDen k₁ k₃ r L) * lineDen k₁ k₃ p L * lineDen k₁ k₃ q L := by
    have h := (hperm.map fun l => 1 + sqE (L + loopBase k₁ k₃ l)).prod_eq
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    rw [Fin.prod_univ_five, Fin.prod_univ_three]
    simp only [lineDen]
    linarith
  have hraw : (fun L => loopRaw σ j k₁ k₃ L a u ρ) = fun L => φ L *
      (((∏ r, lineDen k₁ k₃ r L) * lineDen k₁ k₃ p L * lineDen k₁ k₃ q L : ℝ) : ℂ)⁻¹ := by
    funext L
    rw [loopRaw, hprod]
  have hc := lineDen_continuous k₁ k₃
  have hint : Integrable (fun L => loopRaw σ j k₁ k₃ L a u ρ) := by
    rw [hraw]
    choose c hc0 hcb using lineDen_lower k₁ k₃
    refine hφ.integrable (((continuous_finsetProd _ fun r _ => hc r).mul (hc p)).mul (hc q))
      (c := (∏ r, c r) * c p * c q)
      (mul_pos (mul_pos (Finset.prod_pos fun r _ => hc0 r) (hc0 p)) (hc0 q)) fun L => ?_
    have h0 (r : Fin 3) : 0 ≤ c r * (1 + ‖L‖) ^ 2 := mul_nonneg (hc0 r).le (sq_nonneg _)
    have h1 := Finset.prod_le_prod₀ (s := Finset.univ) (fun r _ => h0 r) (fun r _ => hcb r L)
    have h2 := mul_le_mul (mul_le_mul h1 (hcb p L) (h0 p) (Finset.prod_nonneg fun r _ =>
      (lineDen_pos k₁ k₃ r L).le)) (hcb q L) (h0 q) (mul_nonneg (Finset.prod_nonneg fun r _ =>
      (lineDen_pos k₁ k₃ r L).le) (lineDen_pos k₁ k₃ p L).le)
    refine le_trans (le_of_eq ?_) h2
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  refine ⟨hint, ?_⟩
  rw [hraw] at hint
  obtain ⟨hi, he⟩ := lblFeynman_fubini hc (lineDen_pos k₁ k₃) hφ.1 p q hint
  rw [hraw, he, lbl_integral_triangle (hi.const_mul 24), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le (by linarith [hx.2])] at hy
  exact inner_integral σ j k₁ k₃ a u ρ hx.1 hy.1 (by linarith [hy.2]) hn

end QED.TotalProof.Lbl

end
