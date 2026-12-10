/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelOrthantDescend

/-!
# Descending a list of closed Schwinger insertions

All intermediate integrability conditions follow from the integrable
endpoint by successively taking closed-line tails.
-/

public section

open MeasureTheory MvPolynomial
open QED.DimReg (posOrthant)

namespace QED.ChainProof.SetDModel

/-- Apply the eight-coordinate Schwinger weight to a family Gaussian moment. -/
@[expose] noncomputable def sdModelFamilyWeightedMoment (a : Fin 8 → ℕ)
    (P : MvPolynomial (Fin 3 × Fin 4) ℂ) (x : Fin 8 → ℝ) : ℂ :=
  sdModelWeight a x * sdModelFamilyGaussianMoment P (Fin.snoc x 0)

/-- Any finite succession of closed-line insertions preserves the orthant
integral when the final weighted moment is integrable. -/
theorem sdModel_orthant_closed_raise_list (steps : List (Fin 8))
    (hsteps : ∀ i ∈ steps, i.castSucc = (5 : Fin 9) ∨ i.castSucc = 6 ∨ i.castSucc = 7)
    (a : Fin 8 → ℕ) (ha : ∀ j, 0 < a j) (P : MvPolynomial (Fin 3 × Fin 4) ℂ)
    (hI : IntegrableOn
      (sdModelFamilyWeightedMoment (fun i => a i + steps.count i)
        (P * (steps.map fun i => sdModelFamilyDenPolynomial i.castSucc).prod)) (posOrthant 8)) :
    IntegrableOn (sdModelFamilyWeightedMoment a P) (posOrthant 8) ∧
      (∫ x in posOrthant 8, sdModelFamilyWeightedMoment a P x) =
        ∫ x in posOrthant 8, sdModelFamilyWeightedMoment (fun i => a i + steps.count i)
          (P * (steps.map fun i => sdModelFamilyDenPolynomial i.castSucc).prod) x := by
  induction steps generalizing a P with
  | nil =>
    simpa only [List.count_nil, add_zero, List.map_nil, List.prod_nil, mul_one, and_true] using hI
  | cons i steps ih =>
    let a' := Function.update a i (a i + 1)
    let P' := P * sdModelFamilyDenPolynomial i.castSucc
    have ha' (j : Fin 8) : 0 < a' j := by
      by_cases hj : j = i
      · subst j
        simp [a']
      · simpa only [a', Function.update_of_ne hj] using ha j
    have he : (fun j => a j + (i :: steps).count j) = fun j => a' j + steps.count j := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [a']
        omega
      · simp [a', hj, Ne.symm hj]
    have hP : P * ((i :: steps).map fun j => sdModelFamilyDenPolynomial j.castSucc).prod =
        P' * (steps.map fun j => sdModelFamilyDenPolynomial j.castSucc).prod := by
      simp only [List.map_cons, List.prod_cons, P', mul_assoc]
    rw [he, hP] at hI ⊢
    obtain ⟨hb, htail⟩ := ih (fun j hj => hsteps j (List.mem_cons_of_mem _ hj)) a' ha' P' hI
    obtain ⟨h, hhead⟩ := sdModel_orthant_closed_raise a ha P i
      (hsteps i (List.mem_cons_self ..)) hb
    exact ⟨h, hhead.trans htail⟩

end QED.ChainProof.SetDModel
