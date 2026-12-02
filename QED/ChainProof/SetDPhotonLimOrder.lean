/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimPolynomials
public import QED.ChainProof.SetDPhotonLimSector
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Monomial bounds from grouped sector weights -/

public section

namespace QED.ChainProof.SetDWard

/-- Order of a monomial on an integer ray. A repeated factor is counted repeatedly. -/
@[expose] def sdSoftLineOrder (factors : List (Fin 8)) (w : Fin 8 → ℕ) : ℕ :=
  (factors.map w).sum

/-- Componentwise minimum among the monomials of a nonempty coefficient list. -/
@[expose] def sdSoftOrderAt : SdSoftTerms → (Fin 8 → ℕ) → ℕ
  | [], _ => 0
  | [(_, f)], w => sdSoftLineOrder f w
  | (_, f) :: t :: ts, w => min (sdSoftLineOrder f w) (sdSoftOrderAt (t :: ts) w)

theorem sd_softOrderAt_le {P : SdSoftTerms} {t : ℤ × List (Fin 8)}
    (ht : t ∈ P) (w : Fin 8 → ℕ) : sdSoftOrderAt P w ≤ sdSoftLineOrder t.2 w := by
  induction P with
  | nil => cases ht
  | cons u us ih =>
    cases u with
    | mk c f =>
      cases us with
      | nil =>
        rw [List.mem_singleton] at ht
        subst t
        exact le_rfl
      | cons v vs =>
        rcases List.mem_cons.mp ht with h | h
        · subst t
          exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih h)

private theorem sd_weightFactors_eq (A : SdSectorRays 8) (y : Fin 8 → ℝ)
    (factors : List (Fin 8)) :
    (factors.map (sdSectorWeight A y)).sum =
      ∑ j, y j * (sdSoftLineOrder factors (A j) : ℝ) := by
  induction factors with
  | nil => simp [sdSoftLineOrder]
  | cons i l ih =>
    simp only [sdSoftLineOrder, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    rw [ih, sdSectorWeight, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

private theorem sd_factor_product_pow_exp (z : Fin 8 → ℝ) (r : ℝ)
    (w : Fin 8 → ℝ) (hz : ∀ i, z i = r * Real.exp (-w i))
    (factors : List (Fin 8)) :
    (factors.map z).prod = r ^ factors.length * Real.exp (-(factors.map w).sum) := by
  induction factors with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons, pow_succ]
    rw [hz i, ih, neg_add, Real.exp_add]
    ring

private theorem sd_abs_list_sum (L : List ℝ) : |L.sum| ≤ (L.map abs).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (abs_add_le a L.sum).trans (add_le_add_right ih _)

/-- Every homogeneous polynomial is bounded in absolute value by the sum of its
absolute coefficients times the monomial of componentwise minimum. -/
theorem sd_softEval_abs_le_sector (P : SdSoftTerms) (d : ℕ)
    (hdeg : ∀ t ∈ P, t.2.length = d)
    (A : SdSectorRays 8) (y : Fin 8 → ℝ) (hy : ∀ j, 0 ≤ y j)
    (z : Fin 8 → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hz : ∀ i, z i = r * Real.exp (-sdSectorWeight A y i)) :
    |sdSoftEval P z| ≤ (P.map fun t => |(t.1 : ℝ)|).sum * (r ^ d *
      Real.exp (-(∑ j, y j * (sdSoftOrderAt P (A j) : ℝ)))) := by
  unfold sdSoftEval
  have ha := sd_abs_list_sum (P.map fun t => (t.1 : ℝ) * (t.2.map z).prod)
  refine ha.trans ?_
  simp only [List.map_map, Function.comp_def, ← List.sum_map_mul_right]
  apply List.sum_le_sum
  intro t ht
  rw [sd_factor_product_pow_exp z r (sdSectorWeight A y) hz, hdeg t ht,
    sd_weightFactors_eq, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hr _) (Real.exp_pos _).le)]
  gcongr
  · exact hy _
  · exact sd_softOrderAt_le ht _

/-- If one positive term attains the orders on every ray, its monomial bounds
the polynomial from below whenever every coefficient is nonnegative. -/
theorem sd_softEval_ge_sector (P : SdSoftTerms) {t : ℤ × List (Fin 8)}
    (ht : t ∈ P) (htpos : 0 < t.1) (hcoeff : ∀ u ∈ P, 0 ≤ u.1)
    (A : SdSectorRays 8) (y : Fin 8 → ℝ)
    (hmin : ∀ j, sdSoftLineOrder t.2 (A j) = sdSoftOrderAt P (A j))
    (z : Fin 8 → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hz : ∀ i, z i = r * Real.exp (-sdSectorWeight A y i)) :
    r ^ t.2.length * Real.exp (-(∑ j, y j * (sdSoftOrderAt P (A j) : ℝ))) ≤ sdSoftEval P z := by
  have hnon (i : Fin 8) : 0 ≤ z i := hz i ▸ mul_nonneg hr (Real.exp_pos _).le
  have hh (u : ℤ × List (Fin 8)) (hu : u ∈ P) : 0 ≤ (u.1 : ℝ) * (u.2.map z).prod := by
    refine mul_nonneg (by exact_mod_cast hcoeff u hu)
      (List.prod_nonneg fun s hs => ?_)
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
    exact hnon i
  have hle : (t.1 : ℝ) * (t.2.map z).prod ≤ sdSoftEval P z := by
    unfold sdSoftEval
    exact List.single_le_sum (fun s hs => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
      exact hh u hu) _ (List.mem_map_of_mem ht)
  rw [sd_factor_product_pow_exp z r (sdSectorWeight A y) hz, sd_weightFactors_eq] at hle
  simp only [hmin] at hle
  have hcast : (1 : ℝ) ≤ t.1 := by exact_mod_cast htpos
  apply le_trans _ hle
  exact le_mul_of_one_le_left (mul_nonneg (pow_nonneg hr _) (Real.exp_pos _).le) hcast

end QED.ChainProof.SetDWard

end
