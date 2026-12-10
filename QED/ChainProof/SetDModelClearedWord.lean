/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelFamilyDenominator
public import QED.ChainProof.SetDWordTraceRouting
public import QED.ChainProof.SetDWardParamWordLimit
public import QED.ChainProof.SetDWardValue

/-!
# Clearing one physical word to the common model parent

The changes of loop coordinates are substitutions in the numerator ring.
The product of propagators is grouped using the landed word routing.
-/

public section

open MvPolynomial
open QED.ChainProof.SetDWard QED.ChainProof.SetDWordTrace
open QED.ChainProof.SetDNest (sdRaisedDirection)
open QED.Integration.LoopParam
open QED.ThreeLoopD.SetDTrace (sdTraceDen)
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.ChainProof.SetDModel

/-- The model parent accommodates the triple closed propagators. -/
@[expose] def sdModelCommonParent : Fin 9 → ℕ := ![1, 1, 1, 1, 1, 3, 3, 3, 0]

/-- Pull a polynomial on model momenta back to the canonical family variables. -/
@[expose] noncomputable def sdModelUnroutePolynomial (o : Bool)
    (P : MvPolynomial (Fin 3 × Fin 4) ℂ) : MvPolynomial (Fin 3 × Fin 4) ℂ :=
  eval₂Hom C (fun (j : Fin 3 × Fin 4) =>
    (![X (0, j.2), X (1, j.2),
      if o then X (2, j.2) + X (0, j.2) + X (1, j.2) else -X (2, j.2)] :
        Fin 3 → MvPolynomial (Fin 3 × Fin 4) ℂ) j.1) P

private theorem eval_unroute (o : Bool) (P : MvPolynomial (Fin 3 × Fin 4) ℂ)
    (k : Fin 3 → Fin 4 → ℝ) :
    loopParamEval (sdModelUnroutePolynomial o P) k =
      loopParamEval P (sdWordTraceUnroute o k) := by
  unfold loopParamEval sdModelUnroutePolynomial
  rw [coe_eval₂Hom, ← eval_assoc]
  apply congrArg (fun q => eval q P)
  funext j
  rcases j with ⟨s, μ⟩
  cases o <;> fin_cases s <;>
    simp [sdWordTraceUnroute, Complex.ofReal_add]

/-- The canonical polynomial numerator of the resolved physical spin word,
with all deficits in the common denominator filled by insertion factors. -/
@[expose] noncomputable def sdModelClearedWord (o : Bool) (g : Fin 3) (j : Fin 4)
    (bump : Bool) (ρ : Fin 4) (rs : Fin 9 → Fin 4 × Fin 4) (K : ℂ) :
    MvPolynomial (Fin 3 × Fin 4) ℂ :=
  let a := sdParamAlpha o g
  let p := sdParamOffsets g (restMomentum 1) 0
  let N := sdParamWordPoly 1 1 (sdRaisedDirection ρ) false g (some bump) j rs
  sdModelUnroutePolynomial o (sdProductPoly a p N K) *
    ∏ i, sdModelFamilyDenPolynomial i ^ (sdModelCommonParent i -
      sdWordTraceExponent o g j bump i)

private theorem parent_factor (D : Fin 9 → ℂ) (o : Bool) (g : Fin 3)
    (j : Fin 4) (bump : Bool) :
    (∏ i, D i ^ sdModelCommonParent i) =
      (∏ i, D i ^ sdWordTraceExponent o g j bump i) *
        ∏ i, D i ^ (sdModelCommonParent i - sdWordTraceExponent o g j bump i) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    have h : sdWordTraceExponent o g j bump i ≤ sdModelCommonParent i :=
      sdWordTrace_exponents_le o g j bump i
    rw [← pow_add, Nat.add_sub_of_le h]

/-- On real momenta with nonzero denominators the cleared polynomial evaluates
to the original word times the common model denominator. -/
theorem sdModel_eval_clearedWord (o : Bool) (g : Fin 3) (j : Fin 4) (bump : Bool)
    (ρ : Fin 4) (rs : Fin 9 → Fin 4 × Fin 4) (K : ℂ) (k : Fin 3 → Fin 4 → ℝ)
    (hD : ∀ i, sdTraceDen (Complex.ofReal ∘ k 0) (Complex.ofReal ∘ k 1)
      (Complex.ofReal ∘ k 2) i ≠ 0) :
    let D := sdTraceDen (Complex.ofReal ∘ k 0) (Complex.ofReal ∘ k 1) (Complex.ofReal ∘ k 2)
    loopParamEval (sdModelClearedWord o g j bump ρ rs K) k =
      (∏ i, D i ^ sdModelCommonParent i) *
        sdParamWordKernel o g 0 1 1 0 (restMomentum 1) 0 (sdRaisedDirection ρ)
          false (some bump) j rs K (sdWordTraceUnroute o k) := by
  intro D
  let a := sdParamAlpha o g
  let p := sdParamOffsets g (restMomentum 1) 0
  let N := sdParamWordPoly 1 1 (sdRaisedDirection ρ) false g (some bump) j rs
  let P := sdProductPoly a p N K
  let F (i : Fin 9) := D i ^ (sdModelCommonParent i - sdWordTraceExponent o g j bump i)
  let E := ∏ i : Fin 9, D i ^ sdWordTraceExponent o g j bump i
  have he : E ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hD i)
  have hr : sdWordTraceRoute o (sdWordTraceUnroute o k) =
      fun s => Complex.ofReal ∘ k s := by
    funext s μ
    change (sdWordTraceRouteReal o (sdWordTraceUnroute o k) s μ : ℂ) = _
    rw [sdWordTrace_route_unroute]
    rfl
  have hline (i : Fin 9) : lineDenom a p (sdParamMasses 0 1 1) 0 i
        (sdWordTraceUnroute o k) = D (sdWordTraceLine o g i) := by
    simpa only [hr] using sdWordTrace_lineDenom o g i (sdWordTraceUnroute o k)
  have hfactor :
      (∏ i, (D (sdWordTraceLine o g i))⁻¹) *
        (if bump then (D (sdWordTraceLine o g (j.natAdd 5)))⁻¹ else 1) = E⁻¹ := by
    have hh := congrArg Inv.inv (sdWordTrace_prod_eq_exponents D o g j bump)
    cases bump <;> simpa only [Bool.false_eq_true, ite_false, ite_true, mul_inv,
      Finset.prod_inv_distrib,
      inv_one, E] using hh
  have hEval (i : Fin 9) : eval (fun j => (k j.1 j.2 : ℂ)) (sdModelFamilyDenPolynomial i) = D i :=
    sdModel_eval_familyDenPolynomial i _
  have hleft : loopParamEval (sdModelClearedWord o g j bump ρ rs K) k =
      loopParamEval P (sdWordTraceUnroute o k) * ∏ i, F i := by
    change eval _ (sdModelUnroutePolynomial o P * ∏ i, sdModelFamilyDenPolynomial i ^ _) = _
    rw [map_mul, map_prod]
    congr 1
    · exact eval_unroute o P k
    · exact Finset.prod_congr rfl fun i _ => by rw [map_pow, hEval]
  rw [hleft, parent_factor]
  change _ = (E * ∏ i, F i) * _
  unfold sdParamWordKernel
  dsimp only [a, p] at hline
  simp only [Option.some.injEq, hline, mul_assoc]
  change _ = E * ((∏ i, F i) * (loopParamEval P (sdWordTraceUnroute o k) * _))
  rw [hfactor]
  symm
  calc
    _ = (E * E⁻¹) * (loopParamEval P (sdWordTraceUnroute o k) * ∏ i, F i) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ he, one_mul]

end QED.ChainProof.SetDModel
