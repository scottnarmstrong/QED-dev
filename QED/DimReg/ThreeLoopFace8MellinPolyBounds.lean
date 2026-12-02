/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8MellinBoundary

/-!
# Monomial bounds for an ordered family of polynomial faces

On the nonnegative orthant the original polynomial majorizes every lower
face. A term linear in the newly added variable supplies the second
summand for the beta-prime bound.
-/

@[expose] public section

open Set MeasureTheory Complex QED.DimReg QED.DimReg.Sector

namespace QED.DimReg.ThreeLoop

variable {N M : ℕ}

/-- A natural polynomial is monotone on the nonnegative orthant. -/
theorem nPoly_eval_mono (P : NPoly) {x y : Fin N → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) : P.eval x ≤ P.eval y := by
  induction P with
  | nil => rfl
  | cons t ts ih =>
    simp only [NPoly.eval, List.map_cons, List.sum_cons] at ih ⊢
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) ih
    exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hx i) _)
      (fun i _ => pow_le_pow_left₀ (hx i) (hxy i) _)

/-- A positive-coefficient term gives a lower bound. -/
theorem nPoly_mono_le_eval (P : NPoly) {t : List ℕ × ℕ} (ht : t ∈ P) (hct : 0 < t.2)
    {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i) : mono t.1 x ≤ P.eval x := by
  have hc : (1 : ℝ) ≤ t.2 := by exact_mod_cast hct
  refine (le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _) hc).trans ?_
  exact List.single_le_sum (fun z hz => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _))
    _ (List.mem_map.mpr ⟨t, ht, rfl⟩)

/-- The change from a zero last variable to a nonnegative one only increases the polynomial. -/
theorem nPoly_eval_mellinZeroExtend_snoc_mono (P : NPoly) (f : Fin (M + 1) ↪ Fin N)
    (x : Fin M → ℝ) (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 ≤ t) :
    P.eval (mellinZeroExtend (Fin.castSuccEmb.trans f) x) ≤
      P.eval (mellinZeroExtend f (Fin.snoc x t)) := by
  rw [← mellinZeroExtend_snoc_zero f x]
  refine nPoly_eval_mono P ?_ ?_
  · exact mellinZeroExtend_nonneg _ (fun i => by
      induction i using Fin.lastCases with
      | last => simp only [Fin.snoc_last, le_refl]
      | cast i => simpa only [Fin.snoc_castSucc] using hx i)
  · intro j
    have he := mellinZeroExtend_snoc f x 0 t
    rw [← he]
    by_cases hj : j = f (Fin.last M)
    · rw [hj, Function.update_self, mellinZeroExtend_apply, Fin.snoc_last]
      exact ht
    · rw [Function.update_of_ne hj]

/-- A linear monomial with its other exponents on the old face gives the two-term lower bound. -/
theorem nPoly_linear_face_bound (P : NPoly) (f : Fin (M + 1) ↪ Fin N)
    {t : List ℕ × ℕ} (ht : t ∈ P) (hct : 0 < t.2)
    (hdeg : t.1.getD (f (Fin.last M)) 0 = 1)
    (hoff : ∀ i ∉ Set.range f, t.1.getD i 0 = 0)
    (x : Fin (M + 1) → ℝ) (hx : x ∈ posOrthant (M + 1)) :
    P.eval (mellinZeroExtend (Fin.castSuccEmb.trans f) (Fin.init x)) +
        (∏ i : Fin M, Fin.init x i ^ t.1.getD (f i.castSucc) 0) * x (Fin.last M) ≤
      3 * P.eval (mellinZeroExtend f x) := by
  have hp := mem_posOrthant.mp hx
  have hmono := nPoly_mono_le_eval P ht hct
    (mellinZeroExtend_nonneg f (fun i => (hp i).le))
  have he := prod_pow_mellinZeroExtend f x (fun i => t.1.getD i 0)
  rw [ite_eq_left hoff, Fin.prod_univ_castSucc, hdeg, pow_one] at he
  rw [show (∏ i : Fin M, Fin.init x i ^ t.1.getD (f i.castSucc) 0) * x (Fin.last M) =
    mono t.1 (mellinZeroExtend f x) from he.symm]
  have hprev := nPoly_eval_mellinZeroExtend_snoc_mono P f (Fin.init x)
    (fun i => (hp i.castSucc).le) (hp (Fin.last M)).le
  rw [Fin.snoc_init_self] at hprev
  have hn := Sector.eval_nonneg P (mellinZeroExtend_nonneg f fun i => (hp i).le)
  linarith

end QED.DimReg.ThreeLoop
