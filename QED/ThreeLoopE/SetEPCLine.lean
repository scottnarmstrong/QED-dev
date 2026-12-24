/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEPCFact
public import QED.ThreeLoopE.SetEPCMat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the lines of a graph to a loop matrix in a chart

This file is independent of the family.

* `gS_eq`, `gC_eq`, `gF_div`: the Gaussian means in terms of `pInv` and `pMean`;
* `aeval_gPhi`: the value of a numerator does not depend on the choice of the loop momenta;
* `pMat_of_chart`: in the momenta of the chords of an ordered chart the loop matrix is comparable
  with the diagonal form of the chord parameters;
* `trial_line`: the exponent is at least `c * β e ^ 2 / a l` for an electron line `e`, if some
  trial momentum flows only through lines with parameters at most `a l`.
-/

public section

namespace QED.ThreeLoopE.SetEPC

open MvPolynomial SetEGauss

variable {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ} {β : Fin 9 → ℝ}

theorem gMat_symm (L : Fin 9 → Fin 3 → ℤ) (β : Fin 9 → ℝ) (r s : Fin 3) :
    gMat L β r s = gMat L β s r := by
  simp only [gMat, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem gC_eq (r s : Fin 3) : gC L β r s = pInv (gMat L β) r s / 2 := by
  rw [gC, pInv, gU, div_div, mul_comm]

theorem gS_eq (r : Fin 3) : gS L e β r = pMean (gMat L β) (gVec L e β) r := by
  simp only [gS, pMean, pInv, gU, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

theorem gF_div : gF L e β / gU L β = ∑ q, gVec L e β q * pMean (gMat L β) (gVec L e β) q := by
  simp only [← gS_eq, gF, gS, dotProduct, Fin.sum_univ_three]; ring

/-! ### Change of the loop momenta -/

section Basis

variable {B : Fin 3 → Fin 3 → ℤ}

/-- The matrix of the substitution. -/
@[expose] def pB (B : Fin 3 → Fin 3 → ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => (B a b : ℝ)

theorem gMat_gAct : gMat (gAct L B) β = (pB B).transpose * gMat L β * pB B := by
  ext r s
  simp only [gMat, gAct, gActV, pB, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_three]
  simp only [add_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem gVec_gAct (r : Fin 3) : gVec (gAct L B) e β r = ∑ a, (B a r : ℝ) * gVec L e β a := by
  simp only [gVec, gAct, gActV, Finset.mul_sum, Fin.sum_univ_three]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem gU_gAct (hB : (pB B).det ^ 2 = 1) : gU (gAct L B) β = gU L β := by
  rw [gU, gMat_gAct, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, gU]
  linear_combination (gMat L β).det * hB

variable (hB : (pB B).det ^ 2 = 1) (h0 : gU L β ≠ 0)
include hB h0

private theorem inv_gAct (a b : Fin 3) : pInv (gMat L β) a b =
    ∑ r, ∑ s, (B a r : ℝ) * B b s * pInv (gMat (gAct L B) β) r s := by
  have hd : (pB B).det ≠ 0 := fun h => by rw [h] at hB; simp at hB
  have u : IsUnit (pB B).det := isUnit_iff_ne_zero.2 hd
  have uM : IsUnit (gMat L β).det := isUnit_iff_ne_zero.2 h0
  have key : (gMat L β)⁻¹ = pB B * (gMat (gAct L B) β)⁻¹ * (pB B).transpose := by
    rw [gMat_gAct, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose]), Matrix.mul_one,
      Matrix.mul_nonsing_inv_cancel_left _ _ u]
  have p : ∀ (N : Matrix (Fin 3) (Fin 3) ℝ) r s, N⁻¹ r s = pInv N r s := fun N r s => by
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, pInv, div_eq_inv_mul]
  have := congrFun (congrFun key a) b
  rw [p, Matrix.mul_apply] at this
  rw [this]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, p, pB, Matrix.of_apply, Fin.sum_univ_three]
  ring

private theorem gS_gAct (a : Fin 3) : gS L e β a = ∑ r, (B a r : ℝ) * gS (gAct L B) e β r := by
  simp only [gS_eq, pMean, gVec_gAct, inv_gAct hB h0, Fin.sum_univ_three]
  ring

/-- **A numerator has the same value in all loop momenta.** -/
theorem aeval_gPhi (d : ℂ) (P : MvPolynomial (Fin 10) ℤ) :
    aeval (gPt (gAct L B) e d β) (gPhi B P) = aeval (gPt L e d β) P := by
  have hs := gS_gAct (e := e) hB h0
  have hc : ∀ a b, gC L β a b = ∑ r, ∑ s, (B a r : ℝ) * B b s * gC (gAct L B) β r s := by
    intro a b
    simp only [gC_eq, inv_gAct hB h0, Fin.sum_univ_three]; ring
  have cs : ∀ r s, gC (gAct L B) β r s = gC (gAct L B) β s r := fun r s => by
    have e : (gMat (gAct L B) β).transpose = gMat (gAct L B) β := by
      ext r s; exact gMat_symm _ _ _ _
    have := congrFun (congrFun (Matrix.adjugate_transpose (gMat (gAct L B) β)) s) r
    rw [e] at this
    rw [gC, gC, ← this]; rfl
  have key : (aeval (gPt (gAct L B) e d β) : MvPolynomial (Fin 10) ℤ →ₐ[ℤ] ℂ).comp (gPhi B) =
      aeval (gPt L e d β) := by
    refine algHom_ext fun x => ?_
    rw [AlgHom.comp_apply, gPhi_X, aeval_X]
    fin_cases x <;>
      simp [gTen, gSv, gCv, gVarS, gVarC, gPt, Fin.sum_univ_three, hs, hc] <;>
      simp only [cs 1 0, cs 2 0, cs 2 1]
  rw [← key]; rfl

end Basis

/-! ### Charts -/

/-- The line data `L` in the momenta of the chords `b` of an ordered chart; `R` is the inverse of
the matrix of the chords, which is triangular. -/
structure PChart (L : Fin 9 → Fin 3 → ℤ) (β : Fin 9 → ℝ) (b : Fin 3 → Fin 9)
    (R : Fin 3 → Fin 3 → ℤ) : Prop where
  nn : ∀ i, 0 ≤ β i
  pos : ∀ r, 0 < β (b r)
  le₀₁ : β (b 1) ≤ β (b 0)
  le₁₂ : β (b 2) ≤ β (b 1)
  size : ∀ i r, |L i r| ≤ 3
  ord : ∀ i r, L i r ≠ 0 → β i ≤ β (b r)
  inj : Function.Injective b
  left : ∀ r s, ∑ t, R r t * L (b t) s = if r = s then 1 else 0
  tri : ∀ r t, r < t → R r t = 0
  sizeR : ∀ r t, |R r t| ≤ 3

namespace PChart

variable {b : Fin 3 → Fin 9} {R : Fin 3 → Fin 3 → ℤ} (h : PChart L β b R)
include h

theorem le_of_le {r t : Fin 3} (hrt : t ≤ r) : β (b r) ≤ β (b t) := by
  have h1 := h.le₀₁; have h2 := h.le₁₂
  fin_cases r <;> fin_cases t <;> simp at hrt ⊢ <;> first | exact h1 | exact h2 | exact h2.trans h1

private theorem size' (i : Fin 9) (r : Fin 3) : |(L i r : ℝ)| ≤ 3 := by
  exact_mod_cast h.size i r

theorem term_le (i : Fin 9) (r : Fin 3) {c x : ℝ} (hc : |x| ≤ c) :
    |β i * (x * L i r)| ≤ 3 * c * β (b r) := by
  have c0 := (abs_nonneg _).trans hc
  by_cases hL : L i r = 0
  · rw [hL]; simp; have := (h.pos r).le; positivity
  rw [abs_mul, abs_mul, abs_of_nonneg (h.nn i)]
  calc _ ≤ β (b r) * (c * 3) := by
        gcongr
        exacts [(h.pos r).le, h.ord i r hL, h.size' i r]
    _ = _ := by ring

/-- **The loop matrix of an ordered chart.** -/
theorem pMat : PMat 81 (fun r => β (b r)) (gMat L β) where
  one_le := by norm_num
  pos := h.pos
  le₀₁ := h.le₀₁
  le₁₂ := h.le₁₂
  symm := gMat_symm L β
  up r s := by
    rw [gMat_symm]
    simp only [gMat, Matrix.of_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => h.term_le i r (h.size' i s)).trans (le_of_eq ?_))
    simp; ring
  low v := by
    obtain ⟨w, hw⟩ : ∃ w : Fin 9 → ℝ, w = fun i => ∑ s, (L i s : ℝ) * v s := ⟨_, rfl⟩
    have e1 : ∑ r, ∑ s, gMat L β r s * v r * v s = ∑ i, β i * w i ^ 2 := by
      simp only [gMat, Matrix.of_apply, hw, Fin.sum_univ_three, Finset.sum_mul]
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∀ r, v r = ∑ t, (R r t : ℝ) * w (b t) := fun r => by
      have hl : ∀ s, ∑ t, (R r t : ℝ) * L (b t) s = if r = s then 1 else 0 := fun s => by
        exact_mod_cast h.left r s
      have : ∑ t, (R r t : ℝ) * w (b t) = ∑ s, (∑ t, (R r t : ℝ) * L (b t) s) * v s := by
        simp only [hw, Fin.sum_univ_three]; ring
      rw [this]; simp [hl]
    have e3 : ∑ t, β (b t) * w (b t) ^ 2 ≤ ∑ i, β i * w i ^ 2 := by
      rw [← Finset.sum_image (s := Finset.univ) (g := b) (f := fun i => β i * w i ^ 2)
        fun x _ y _ hxy => h.inj hxy]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun i _ _ => mul_nonneg (h.nn i) (sq_nonneg _)
    have e4 : ∀ r ∈ Finset.univ, β (b r) * v r ^ 2 ≤ 27 * ∑ t, β (b t) * w (b t) ^ 2 := by
      intro r _
      have q : ∀ t, β (b r) * ((R r t : ℝ) * w (b t)) ^ 2 ≤ 9 * (β (b t) * w (b t) ^ 2) := by
        intro t
        by_cases ht : r < t
        · rw [h.tri r t ht]; have := (h.pos t).le; simp; positivity
        have h1 := h.le_of_le (not_lt.1 ht)
        have h2 : (R r t : ℝ) ^ 2 ≤ 9 := by
          have : |(R r t : ℝ)| ≤ 3 := by exact_mod_cast h.sizeR r t
          rw [← sq_abs]; nlinarith [abs_nonneg (R r t : ℝ)]
        have h3 := (h.pos t).le
        calc _ = (R r t : ℝ) ^ 2 * (β (b r) * w (b t) ^ 2) := by ring
          _ ≤ 9 * (β (b t) * w (b t) ^ 2) := by
            have := (h.pos r).le
            gcongr
      have c : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z => by
        nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
      rw [e2 r]
      simp only [Fin.sum_univ_three]
      have q0 := q 0; have q1 := q 1; have q2 := q 2
      have := mul_le_mul_of_nonneg_left (c ((R r 0 : ℝ) * w (b 0)) ((R r 1 : ℝ) * w (b 1))
        ((R r 2 : ℝ) * w (b 2))) (h.pos r).le
      linarith
    rw [e1]
    refine (Finset.sum_le_card_nsmul _ _ _ e4).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    linarith

/-- The linear form is bounded by the chords. -/
theorem vec_le (he : ∀ i, |e i| ≤ 1) (q : Fin 3) : |gVec L e β q| ≤ 81 * β (b q) := by
  have := (h.pos q).le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _
    fun i _ => h.term_le i q (c := 1) (by exact_mod_cast he i)).trans ?_)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  linarith

/-- **Decay from a trial momentum.** -/
theorem trial_line {v : Fin 3 → ℤ} {l : Fin 3} {i : Fin 9} (hv : ∀ r, |v r| ≤ 1)
    (hl : ∀ r, r < l → v r = 0) (hs : ∀ j, 0 ≤ e j * ∑ r, L j r * v r)
    (hi : 1 ≤ e i * ∑ r, L i r * v r) : β i ^ 2 / (729 * β (b l)) ≤ gF L e β / gU L β := by
  have pl := h.pos l
  obtain ⟨m, hm⟩ : ∃ m, m = β i / (729 * β (b l)) := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by rw [hm]; have := h.nn i; positivity
  have t := h.pMat.trial (gVec L e β) fun r => m * v r
  rw [gF_div]
  refine le_trans ?_ t
  have a1 : β i ≤ ∑ q, gVec L e β q * v q := by
    have : ∑ q, gVec L e β q * v q = ∑ j, β j * ((e j * ∑ r, L j r * v r : ℤ) : ℝ) := by
      simp only [gVec, Fin.sum_univ_three, Finset.sum_mul]
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [this]
    refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
      β j * ((e j * ∑ r, L j r * v r : ℤ) : ℝ)) (fun j _ => mul_nonneg (h.nn j)
        (by exact_mod_cast hs j)) (Finset.mem_univ i))
    exact le_mul_of_one_le_right (h.nn i) (by exact_mod_cast hi)
  have a2 : ∑ r, ∑ s, gMat L β r s * v r * v s ≤ 729 * β (b l) := by
    have : ∀ r ∈ Finset.univ, ∑ s, gMat L β r s * v r * v s ≤ 243 * β (b l) := fun r _ => by
      have : ∀ s ∈ Finset.univ, gMat L β r s * v r * v s ≤ 81 * β (b l) := fun s _ => by
        by_cases hr : r < l
        · rw [hl r hr]; simp; positivity
        have v1 : ∀ r, |(v r : ℝ)| ≤ 1 := fun r => by exact_mod_cast hv r
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul]
        calc _ ≤ 81 * β (b r) * 1 * 1 := by
              have := (h.pos r).le
              gcongr
              exacts [h.pMat.up r s, v1 r, v1 s]
          _ ≤ _ := by linarith [h.le_of_le (not_lt.1 hr)]
      refine (Finset.sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
      simp; ring
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
    simp; ring
  have e1 : ∑ q, gVec L e β q * (m * v q) = m * ∑ q, gVec L e β q * v q := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
  have e2 : ∑ r, ∑ s, gMat L β r s * (m * v r) * (m * v s) =
      m ^ 2 * ∑ r, ∑ s, gMat L β r s * v r * v s := by
    simp only [Fin.sum_univ_three]; ring
  rw [e1, e2]
  have b1 := mul_le_mul_of_nonneg_left a1 m0
  have b2 := mul_le_mul_of_nonneg_left a2 (sq_nonneg m)
  have e3 : m ^ 2 * (729 * β (b l)) = m * β i := by rw [hm]; field_simp
  have e4 : β i ^ 2 / (729 * β (b l)) = m * β i := by rw [hm]; ring
  rw [e4]; rw [e3] at b2
  linarith

end PChart

end QED.ThreeLoopE.SetEPC
