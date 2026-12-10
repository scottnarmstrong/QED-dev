/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelSoftWordPolynomial
public import QED.ChainProof.SetDModelOrthantDescendList
public import QED.ChainProof.SetDModelLiftedWeighted
public import QED.ChainProof.SetDModelCopiesPermutation

/-!
# Original word multiplicities and their closed deficits

The one repeated closed row in a base word, and the optional second
repetition, give the weighted Schwinger parameters. Raising exactly the
deficits gives the common parent.
-/

public section

open MeasureTheory MvPolynomial
open QED.ChainProof.SetDWard QED.ChainProof.SetDWordTrace
open QED.DimReg (posOrthant)

namespace QED.ChainProof.SetDModel

/-- Canonical exponents of the word prior to lifting. -/
@[expose] def sdModelOriginalFamilyWeight (w : SdSoftWord) (i : Fin 8) : ℕ :=
  sdWordTraceExponent w.o w.g w.j w.bump i.castSucc

/-- The extra labels for the coincident lines in the unraised word. -/
@[expose] def sdModelOriginalCopies (g : Fin 3) (j : Fin 4) (bump : Bool) : List (Fin 8) :=
  g.natAdd 5 :: if bump then [sdClosedRow g j] else []

/-- The nine-line and ten-line groupings have the expected duplicate rows. -/
theorem sdModel_originalClass_perm_nine (g : Fin 3) (j : Fin 4) :
    (List.ofFn (sdSoftClass g)).Perm
      (List.ofFn (sdModelCopyMap (m := 7) (sdModelOriginalCopies g j false))) := by
  revert g j
  decide +kernel

/-- The optional bump adds one more copy of the differentiated closed line. -/
theorem sdModel_originalClass_perm_ten (g : Fin 3) (j : Fin 4) :
    (List.ofFn (sdSoftRepeatClass g j)).Perm
      (List.ofFn (sdModelCopyMap (m := 7) (sdModelOriginalCopies g j true))) := by
  revert g j
  decide +kernel

private theorem original_exponent_cast (o : Bool) (g : Fin 3) (j : Fin 4) (bump : Bool)
    (i : Fin 8) :
    sdWordTraceExponent o g j bump (sdModelSoftToFamily o i).castSucc =
      (sdModelOriginalCopies g j bump).count i + 1 := by
  revert o g j bump i
  decide +kernel

/-- The canonical exponent agrees with the factorial weight of the grouped word. -/
theorem sdModel_originalWeight_perm (w : SdSoftWord) :
    sdModelOriginalFamilyWeight w ∘ sdModelSoftToFamily w.o =
      fun i => (sdModelOriginalCopies w.g w.j w.bump).count i + 1 :=
  funext fun i => original_exponent_cast w.o w.g w.j w.bump i

private theorem original_exponent_pos (o : Bool) (g : Fin 3) (j : Fin 4)
    (bump : Bool) (i : Fin 8) : 0 < sdWordTraceExponent o g j bump i.castSucc := by
  revert o g j bump i
  decide +kernel

private theorem lift_rows_closed (o : Bool) (g : Fin 3) (j : Fin 4) (bump : Bool)
    (i : Fin 8) :
    i ∈ (sdModelLiftExtra g j bump).map (sdModelSoftToFamily o) →
      i.castSucc = (5 : Fin 9) ∨ i.castSucc = 6 ∨ i.castSucc = 7 := by
  revert o g j bump i
  decide +kernel

private theorem initial_plus_deficit (o : Bool) (g : Fin 3) (j : Fin 4)
    (bump : Bool) (i : Fin 8) :
    sdWordTraceExponent o g j bump i.castSucc +
      ((sdModelLiftExtra g j bump).map (sdModelSoftToFamily o)).count i =
      sdModelSoftParent i := by
  revert o g j bump i
  decide +kernel

private theorem lift_deficit_count (o : Bool) (g : Fin 3) (j : Fin 4)
    (bump : Bool) (i : Fin 9) :
    (((sdModelLiftExtra g j bump).map (sdModelSoftToFamily o)).map Fin.castSucc).count i =
      sdModelCommonParent i - sdWordTraceExponent o g j bump i := by
  revert o g j bump i
  decide +kernel

/-- The original canonical numerator is the routed polynomial with no extra insertions. -/
@[expose] noncomputable def sdModelOriginalWordPolynomial (w : SdSoftWord) (K : ℂ) :
    MvPolynomial (Fin 3 × Fin 4) ℂ :=
  sdModelUnroutePolynomial w.o (sdModelSoftWordPolynomial w K)

private theorem clearedWord_eq_raise (w : SdSoftWord) (K : ℂ) :
    sdModelClearedWord w.o w.g w.j w.bump w.ρ w.rs K =
      sdModelOriginalWordPolynomial w K *
        (((sdModelLiftExtra w.g w.j w.bump).map (sdModelSoftToFamily w.o)).map
          fun i => sdModelFamilyDenPolynomial i.castSucc).prod := by
  let l := (sdModelLiftExtra w.g w.j w.bump).map (sdModelSoftToFamily w.o)
  change sdModelOriginalWordPolynomial w K * _ =
    sdModelOriginalWordPolynomial w K * (l.map fun i => sdModelFamilyDenPolynomial i.castSucc).prod
  congr 1
  have he : (l.map fun i => sdModelFamilyDenPolynomial i.castSucc).prod =
      ((l.map Fin.castSucc).map sdModelFamilyDenPolynomial).prod := by
    rw [List.map_map (l := l)]
    rfl
  rw [he, Finset.prod_list_map_count]
  simp_rw [← lift_deficit_count]
  symm
  exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
    rw [List.count_eq_zero_of_not_mem (fun h => hi (List.mem_toFinset.mpr h)), pow_zero]

/-- Integrability and the value of the original word integral follow from
the common-parent endpoint by descending only closed electron factors. -/
theorem sdModel_originalParent_eq_common (w : SdSoftWord) (K : ℂ)
    (hI : IntegrableOn (sdModelFamilyWeightedMoment sdModelSoftParent
      (sdModelClearedWord w.o w.g w.j w.bump w.ρ w.rs K)) (posOrthant 8)) :
    IntegrableOn (sdModelFamilyWeightedMoment (sdModelOriginalFamilyWeight w)
        (sdModelOriginalWordPolynomial w K)) (posOrthant 8) ∧
      (∫ x in posOrthant 8, sdModelFamilyWeightedMoment (sdModelOriginalFamilyWeight w)
        (sdModelOriginalWordPolynomial w K) x) =
        ∫ x in posOrthant 8, sdModelFamilyWeightedMoment sdModelSoftParent
          (sdModelClearedWord w.o w.g w.j w.bump w.ρ w.rs K) x := by
  let l := (sdModelLiftExtra w.g w.j w.bump).map (sdModelSoftToFamily w.o)
  have he : (fun i => sdModelOriginalFamilyWeight w i + l.count i) = sdModelSoftParent :=
    funext fun i => initial_plus_deficit w.o w.g w.j w.bump i
  have hp := clearedWord_eq_raise w K
  rw [hp] at hI ⊢
  have h := sdModel_orthant_closed_raise_list l (lift_rows_closed w.o w.g w.j w.bump)
    (sdModelOriginalFamilyWeight w) (original_exponent_pos w.o w.g w.j w.bump)
    (sdModelOriginalWordPolynomial w K) (by rwa [he])
  rwa [he] at h

end QED.ChainProof.SetDModel
