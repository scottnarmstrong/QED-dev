/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelSoftSquare
public import QED.ChainProof.SetDModelLiftedChoiceExpansion
import QED.ChainProof.SetDPhotonLimAffine

/-!
# The actual lifted spin word on the centered soft contour

The base affine numerator equals the product of the physical spin factors.
The additional row list implements the exact exponent deficits of the
canonical parent.
-/

public section

open Complex Matrix MvPolynomial
open QED.ChainProof.SetDWard QED.ChainProof.SetDWordTrace
open QED.ChainProof.SetDNest (sdRaisedDirection)
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Algebra.DiracTrace (dotV)
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.ChainProof.SetDModel

/-- The regulator-free unit-mass numerator polynomial before changing loop variables. -/
@[expose] noncomputable def sdModelSoftWordPolynomial (w : SdSoftWord) (K : ℂ) :
    MvPolynomial (Fin 3 × Fin 4) ℂ :=
  sdProductPoly (sdParamAlpha w.o w.g) (sdParamOffsets w.g (restMomentum 1) 0)
    (sdParamWordPoly 1 1 (sdRaisedDirection w.ρ) false w.g (some w.bump) w.j w.rs) K

private theorem softComplexLine_eq_affine (o : Bool) (g : Fin 3) (x : Fin 3 × Fin 4 → ℂ)
    (i : Fin 9) (μ : Fin 4) :
    sdComplexLine (sdParamAlpha o g) (sdParamOffsets g (restMomentum 1) 0) x i μ =
      sdModelSoftAffine o x (sdSoftClass g i) μ := by
  simp only [sdComplexLine, sdModelSoftAffine, sd_softAlpha_class, sd_softOffset_class,
    Function.comp_apply, sdSoftAlpha, ofReal_intCast]
  congr 1
  induction μ using Fin.cases <;> simp [sdSoftOffset]

/-- The original word evaluated at the shifted Wick argument equals the
product of the seven soft factors. -/
theorem sdModel_eval_softWordPolynomial_centered (w : SdSoftWord) (hm : w.m = 1) (hM : w.M = 1)
    (hρ : w.ρ ≠ 0) (z : Fin 8 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (K : ℂ) :
    eval (sdModelSoftWickArg w.o z ℓ) (sdModelSoftWordPolynomial w K) =
      K * ∏ i, (sdSoftWordConst w z i + sdSoftWordLinear w ℓ i) := by
  rw [sdModelSoftWordPolynomial, sd_productPoly_eval, ← sd_softWordLine_prod w hρ z ℓ]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have he : sdComplexLine (sdParamAlpha w.o w.g) (sdParamOffsets w.g (restMomentum 1) 0)
      (sdModelSoftWickArg w.o z ℓ) i = sdSoftWordLine w z ℓ i := by
    funext μ
    rw [softComplexLine_eq_affine, sdModel_softAffine_centered]
    simp only [sdSoftWordLine, hm, one_mul]
  rw [he, hm, hM]

private theorem extra_count (o : Bool) (g : Fin 3) (j : Fin 4) (bump : Bool) (i : Fin 9) :
    ((sdModelLiftExtra g j bump).map fun k => (sdModelSoftToFamily o k).castSucc).count i =
      sdModelCommonParent i - sdWordTraceExponent o g j bump i := by
  revert o g j bump i
  decide +kernel

private theorem extra_closed (g : Fin 3) (j : Fin 4) (bump : Bool) (i : Fin 8) :
    i ∈ sdModelLiftExtra g j bump → 5 ≤ i.val := by
  revert g j bump i
  decide +kernel

private theorem closed_factor_routed (o : Bool) (z : Fin 8 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 8) (hi : 5 ≤ i.val) :
    eval (sdModelRouteComplex o (sdModelSoftWickArg o z ℓ))
        (sdModelFamilyDenPolynomial (sdModelSoftToFamily o i).castSucc) =
      ∑ s, sdModelClosedLiftFactor o z ℓ i s := by
  rw [sdModel_eval_routedDen, sdModel_sum_closedLiftFactor]
  have hmass : sdSoftMass 1 1 i = 1 := by
    fin_cases i <;> norm_num at hi
    all_goals rfl
  have ht : sdSoftTime i = 0 := by
    fin_cases i <;> norm_num at hi
    all_goals rfl
  have he : sdModelSoftAffine o (sdModelSoftWickArg o z ℓ) i =
      fun μ => sdWickLine (sdSoftAlpha o i) ℓ μ -
        if μ = 0 then (sdSoftLineShift o z i : ℂ) else 0 := by
    funext μ
    simp only [sdModel_softAffine_centered, ht, zero_sub, ofReal_neg]
    split <;> simp [sub_eq_add_neg]
  simp only [he, hmass, ofReal_one, one_pow]

private theorem product_as_count {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid R]
    (l : List ι) (D : ι → R) :
    (l.map D).prod = ∏ i, D i ^ l.count i := by
  rw [Finset.prod_list_map_count]
  exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
    rw [List.count_eq_zero_of_not_mem (fun h => hi (List.mem_toFinset.mpr h)), pow_zero]

/-- The cleared canonical word gives the actual filled numerator on the
centered soft contour, with the original spin coefficient unchanged. -/
theorem sdModel_eval_clearedWord_centered (w : SdSoftWord) (hm : w.m = 1) (hM : w.M = 1)
    (hρ : w.ρ ≠ 0) (z : Fin 8 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (K : ℂ) :
    eval (sdModelRouteComplex w.o (sdModelSoftWickArg w.o z ℓ))
        (sdModelClearedWord w.o w.g w.j w.bump w.ρ w.rs K) =
      K * sdModelLiftedNumerator w z ℓ := by
  let x := sdModelSoftWickArg w.o z ℓ
  let D (i : Fin 9) := eval (sdModelRouteComplex w.o x) (sdModelFamilyDenPolynomial i)
  let r := sdModelLiftExtra w.g w.j w.bump
  let π := fun i : Fin 8 => (sdModelSoftToFamily w.o i).castSucc
  have hp : (∏ i, D i ^ (sdModelCommonParent i - sdWordTraceExponent w.o w.g w.j w.bump i)) =
      (r.map (D ∘ π)).prod := by
    rw [← List.map_map, product_as_count]
    exact Finset.prod_congr rfl fun i _ => by rw [extra_count]
  have hL : (r.map (D ∘ π)).prod =
      (r.map fun i => ∑ s, sdModelClosedLiftFactor w.o z ℓ i s).prod := by
    congr 1
    apply List.map_congr_left
    intro i hi
    exact closed_factor_routed w.o z ℓ i (extra_closed w.g w.j w.bump i hi)
  unfold sdModelClearedWord
  simp only [map_mul, map_prod, map_pow, sdModel_eval_unroutePolynomial_routeComplex,
    sdModelLiftedNumerator]
  change eval x (sdModelSoftWordPolynomial w K) * (∏ i, D i ^ _) = _
  rw [sdModel_eval_softWordPolynomial_centered w hm hM hρ z ℓ K, hp, hL, mul_assoc]

end QED.ChainProof.SetDModel
