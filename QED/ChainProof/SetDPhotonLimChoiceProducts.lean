/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimChoice
import Mathlib.Algebra.BigOperators.Fin

/-! # Row multiplicities of a selection of affine factors -/

public section

namespace QED.ChainProof.SetDWard

/-- The row of one of the seven factors. -/
@[expose] def sdSoftWordRow (w : SdSoftWord) : Fin 7 → Fin 8 :=
  Fin.snoc (Fin.addCases (motive := fun _ => _) sdSoftOpenRow (sdClosedRow w.g))
    (sdClosedRow w.g w.j)

/-- The closed constant factor is a time shift in this position. -/
@[expose] def sdSoftShiftFlag (w : SdSoftWord) : Fin 7 → Bool :=
  Fin.snoc (Fin.addCases (motive := fun _ => _) (fun _ : Fin 2 => false)
    (fun i : Fin 4 => !w.isNumDeriv i && w.flip i)) false

private theorem sd_prod_filter_finRange {n : ℕ} {R : Type*} [CommMonoid R]
    (p : Fin n → Bool) (f : Fin n → R) :
    (((List.finRange n).filter p).map f).prod = ∏ i : Fin n, if p i then f i else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.filter_cons, Fin.prod_univ_succ]
    cases p 0 <;> simp [List.filter_map, List.map_map, ih]

/-- Every selected centered factor contributes exactly one occurrence of its row. -/
theorem sd_softChoice_center_prod {R : Type*} [CommMonoid R]
    (w : SdSoftWord) (T : Finset (Fin 7))
    (hT : ∀ i : Fin 4, sdSoftClosedIndex i ∈ T → w.isNumDeriv i = false ∧ w.flip i = true)
    (hExtra : (Fin.last 6 ∈ T ↔ w.bump = true)) (f : Fin 8 → R) :
    (∏ i ∈ T, f (sdSoftWordRow w i)) =
      ((sdMomentCenter w.g w.j w.bump (sdSoftChoiceState w T)
        (decide (0 ∈ T)) (decide (1 ∈ T))).map f).prod := by
  have hfilter : Finset.univ.filter (· ∈ T) = T := by ext i; simp
  conv_lhs => rw [← hfilter]
  rw [Finset.prod_filter, Fin.prod_univ_castSucc, Fin.prod_univ_add (a := 2) (b := 4)]
  simp only [sdSoftWordRow, Fin.snoc_castSucc, Fin.snoc_last, Fin.addCases_left,
    Fin.addCases_right, Fin.prod_univ_two, sdMomentCenter, List.map_append, List.prod_append,
    List.map_map, sd_softChoice_filter_center w T hT, sd_prod_filter_finRange, Function.comp_apply,
    decide_eq_true_eq]
  have he (i : Fin 4) : (i.natAdd 2).castSucc = sdSoftClosedIndex i := rfl
  simp_rw [he]
  by_cases h₀ : (0 : Fin 7) ∈ T <;> by_cases h₁ : (1 : Fin 7) ∈ T <;>
    cases hb : w.bump <;> simp_all [sdSoftOpenRow, mul_assoc]

/-- Unselected off-block closed factors supply exactly the listed time shifts. -/
theorem sd_softChoice_shift_prod {R : Type*} [CommMonoid R]
    (w : SdSoftWord) (T : Finset (Fin 7)) (f : Fin 8 → R) :
    (∏ i ∈ Finset.univ \ T, if sdSoftShiftFlag w i then f (sdSoftWordRow w i) else 1) =
      ((sdMomentShift w.g w.j w.bump (sdSoftChoiceState w T)).map f).prod := by
  have hfilter : Finset.univ.filter (fun i => i ∉ T) = Finset.univ \ T := by ext; simp
  conv_lhs => rw [← hfilter]
  rw [Finset.prod_filter, Fin.prod_univ_castSucc, Fin.prod_univ_add (a := 2) (b := 4)]
  simp only [sdSoftWordRow, sdSoftShiftFlag, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.addCases_left, Fin.addCases_right, Bool.false_eq_true, ite_false, ite_self,
    Finset.prod_const_one, one_mul, mul_one, sdMomentShift, sdMomentClosed, List.filter_filter,
    List.map_map, sd_prod_filter_finRange, Function.comp_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : sdSoftClosedIndex i ∈ T <;> by_cases hj : i = w.j <;>
    cases hb : w.bump <;> cases hf : w.flip i <;>
      simp [sdSoftChoiceState, SdSoftWord.isNumDeriv, sdSoftClosedIndex] at hi ⊢ <;>
        simp_all

end QED.ChainProof.SetDWard

end
