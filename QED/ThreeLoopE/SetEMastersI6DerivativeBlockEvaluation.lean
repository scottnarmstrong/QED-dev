/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeFixedData
public import QED.ThreeLoopE.SetEMastersI6DerivativeCertificateTools

/-!
# Block evaluation of the scale primitive

Transport and endpoint expansion are linear in the terms of the scale
primitive. This allows finite arithmetic to be checked on short lists
and combined by the linear evaluation identities.
-/

public section

namespace QED.ThreeLoopE

open I6PeriodExpr

/-- The fixed endpoint polynomial associated with a scale primitive. -/
@[expose] def i6BlockPolynomial (P : I6PeriodExpr) : I6PeriodExpr :=
  i6FixedExpand (i6SharePrimitive (i6TransportScale (regularScale P)))

/-- The value of a polynomial in fixed endpoint words. -/
@[expose] noncomputable def i6BlockValue (P : I6PeriodExpr) : ℝ :=
  evaluate 1 (fun _ => 1) (fun _ => 1) i6FixedValue P

theorem i6_blockValue_append (P Q : I6PeriodExpr) :
    i6BlockValue (P ++ Q) = i6BlockValue P + i6BlockValue Q := by
  exact evaluate_append _ _ _ _ _ _

theorem i6_blockValue_normalize (P : I6PeriodExpr) :
    i6BlockValue (normalize P) = i6BlockValue P := by
  exact evaluate_normalize _ _ _ _ _

theorem i6_blockPolynomial_append (P Q : I6PeriodExpr) :
    i6BlockPolynomial (P ++ Q) = i6BlockPolynomial P ++ i6BlockPolynomial Q := by
  simp only [i6BlockPolynomial, i6FixedExpand, i6SharePrimitive, i6TransportScale,
    regularScale, List.flatMap_append, List.map_append]

theorem i6_blockPolynomial_eval (P : I6PeriodExpr) :
    i6BlockValue (i6BlockPolynomial P) =
      i6WordCombinationReg 1
        (i6ShareWords (i6SharePrimitive (i6TransportScale (regularScale P)))) :=
  i6_fixedExpand_eval _

/-- Here the transport leaves the explicit share power of each term unchanged. -/
theorem i6_transportScale_degree (P : I6PeriodExpr)
    (h : ∀ p ∈ P, p.sharePower ≤ 1) :
    ∀ q ∈ i6TransportScale P, q.sharePower ≤ 1 := by
  intro q hq
  unfold i6TransportScale at hq
  obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp hq
  unfold i6TransportScaleTerm at hq
  obtain ⟨_,_,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
  exact h p hp

/-- Taking the regular scale coefficient leaves the share power unchanged. -/
theorem i6_regularScale_degree (P : I6PeriodExpr)
    (h : ∀ p ∈ P, p.sharePower ≤ 1) :
    ∀ q ∈ regularScale P, q.sharePower ≤ 1 := by
  intro q hq
  unfold regularScale at hq
  obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp hq
  unfold I6PeriodTerm.regularScale at hq
  obtain ⟨_,_,he⟩ := List.mem_filterMap.mp hq
  split at he
  next _ =>
    cases he
    exact h p hp
  next _ => contradiction

theorem i6_blockPolynomial_nil : i6BlockPolynomial [] = [] := rfl

theorem i6_block_affine_add (P Q : I6AffineExpr) :
    i6BlockValue (i6BlockPolynomial (i6ScaleIntegrate (I6AffineExpr.plus P Q))) =
      i6BlockValue (i6BlockPolynomial (i6ScaleIntegrate P)) +
        i6BlockValue (i6BlockPolynomial (i6ScaleIntegrate Q)) := by
  simp only [i6ScaleIntegrate, I6AffineExpr.plus, prefixScale, scale, timesShare, List.map_append,
    i6_blockPolynomial_append, i6_blockValue_append]
  ring

theorem i6_block_affine_degree (P : I6AffineExpr)
    (h0 : P.1.all (fun p => p.sharePower ≤ 1) = true)
    (h1 : P.2.all (fun p => p.sharePower = 0) = true) :
    ∀ q ∈ i6ScaleIntegrate P, q.sharePower ≤ 1 := by
  have H0 (p : I6PeriodTerm) (hp : p ∈ P.1) : p.sharePower ≤ 1 :=
    of_decide_eq_true (List.all_eq_true.mp h0 p hp)
  have H1 (p : I6PeriodTerm) (hp : p ∈ P.2) : p.sharePower = 0 :=
    of_decide_eq_true (List.all_eq_true.mp h1 p hp)
  simp only [i6ScaleIntegrate, prefixScale, scale, timesShare, List.forall_mem_append,
    List.forall_mem_map, I6PeriodTerm.prefixScale, I6PeriodTerm.scale, I6PeriodTerm.timesShare]
  repeat' apply And.intro
  all_goals first
    | exact H0
    | intro p hp
      have h := H1 p hp
      omega

theorem i6_shareData_degree : ∀ q ∈ i6ShareData, q.sharePower ≤ 1 :=
  i6_transportScale_degree _ (i6_regularScale_degree _
    (i6_block_affine_degree _ (by decide +kernel) (by decide +kernel)))

theorem i6_deriv_eq_blockPolynomial :
    deriv setEI6F 0 = (i6BlockValue (i6BlockPolynomial i6ScalePrimitiveData) : ℂ) := by
  rw [i6_shareIntegral.2, i6_shareIntegral_endpoint _ i6_shareData_degree i6_shareIntegral.1,
    i6_blockPolynomial_eval]
  rfl

end QED.ThreeLoopE
