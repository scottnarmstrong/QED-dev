/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2ScaleExact
public import QED.ThreeLoopD.SetDMastersI5C2ScaleEndpointBase
public import QED.ThreeLoopD.SetDMastersI5C2ScaleEndpointSteps
import QED.ThreeLoopD.SetDMastersI5C2FinitePart

/-!
# Recursive scale expansion of convergent outer words

The radial base polynomial fixes the integration constant. A finite
deletion computation expresses every admitted outer endpoint word
in radial iterated integrals.
-/

public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopD

/-- Specialize the periods and the independent rational residue parameter. -/
@[expose] noncomputable def i5C2ScalePeriods (ρ : ℂ) (a : I5C2OuterScalar) : ℂ :=
  if a = .residueRatio then ρ else a.value 0

namespace I5C2Pole

open I5C2ScaleTerm

/-- Freeze any scalar coefficient from the radial base, where the residue ratio is one. -/
@[expose] def freezeScaleBase (L : List ScaleBaseTerm) : List ScaleBaseTerm :=
  L.map fun p => (p.1, p.2.filter fun a => decide (a ≠ .residueRatio))

/-- The deletion computation is defined when the base data exist throughout the closure. -/
@[expose] def endpointReady : ℕ → List I5C2Pole → Bool
  | 0, _ => false
  | n + 1, w => (scaleEndpointBase w).isSome &&
      (scaleEndpointSteps w).all (fun p => endpointReady n p.2.2)

/-- The scale words of the convergent outer endpoint. -/
@[expose] def endpointExpansion : ℕ → List I5C2Pole → List I5C2ScaleTerm
  | 0, _ => []
  | n + 1, w => ofScalars (freezeScaleBase ((scaleEndpointBase w).getD [])) ++
      (scaleEndpointSteps w).flatMap (fun p => prepend p.1 p.2.1 (endpointExpansion n p.2.2))

private theorem period_prod_freeze (ρ : ℂ) (m : List I5C2OuterScalar) :
    ((m.filter (fun a => decide (a ≠ .residueRatio))).map (i5C2ScalePeriods ρ)).prod =
      (m.map (I5C2OuterScalar.value 0)).prod := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    by_cases h : a = .residueRatio
    · subst a
      simpa [I5C2OuterScalar.value] using ih
    · have h' := congrArg (fun z => I5C2OuterScalar.value 0 a * z) ih
      simpa [i5C2ScalePeriods, h] using h'

private theorem baseValue_frozen (ρ : ℂ) (L : List ScaleBaseTerm) :
    baseValue (i5C2ScalePeriods ρ) (ofScalars (freezeScaleBase L)) = evalScaleBase L := by
  rw [baseValue_ofScalars]
  simp only [freezeScaleBase, evalScaleBase, i5C2EvalSum, List.map_map,
    Function.comp_def, period_prod_freeze]

private theorem baseValue_steps (F : I5C2OuterScalar → ℂ) (L : List ScaleStep)
    (E : List I5C2Pole → List I5C2ScaleTerm) :
    baseValue F (L.flatMap (fun p => prepend p.1 p.2.1 (E p.2.2))) = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [List.flatMap_cons, baseValue_append, baseValue_prepend, ih, add_zero]

private theorem hasDerivAt_evalScaleSteps {s : ℝ} (hs : s ∈ Ioo 0 1)
    (F : I5C2OuterScalar → ℂ) (L : List ScaleStep) (E : List I5C2Pole → List I5C2ScaleTerm) :
    HasDerivAt (fun x => eval F x (L.flatMap (fun p => prepend p.1 p.2.1 (E p.2.2))))
      (evalScaleSteps s L (fun w => eval F s (E w))) s := by
  induction L with
  | nil => exact hasDerivAt_const s 0
  | cons p L ih =>
    have h := (hasDerivAt_eval_prepend hs F p.1 p.2.1 (E p.2.2)).fun_add ih
    simp only [evalScaleSteps, List.map_cons, List.sum_cons] at h ⊢
    apply h.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun x => eval_append F x _ _

private theorem scaleEndpointExpansion_base (n : ℕ) {w : List I5C2Pole} {L : List ScaleBaseTerm}
    (ρ : ℂ) (hL : scaleEndpointBase w = some L) :
    baseValue (i5C2ScalePeriods ρ) (endpointExpansion (n + 1) w) = evalScaleBase L := by
  simp only [endpointExpansion, hL, Option.getD_some, baseValue_append, baseValue_frozen,
    baseValue_steps, add_zero]

/-- At fixed scale the deletion expansion equals the original convergent endpoint word. -/
theorem iterated_one_eq_endpointExpansion (n : ℕ) (w : List I5C2Pole) (ρ : ℂ)
    (hw : ∀ u, w ≠ .one :: u) (hr : endpointReady n w = true)
    {s : ℝ} (hs : s ∈ Ioo 0 1) :
    iterated s w 1 = eval (i5C2ScalePeriods ρ) s (endpointExpansion n w) := by
  induction n generalizing w s with
  | zero => simp [endpointReady] at hr
  | succ n ih =>
    simp only [endpointReady, Bool.and_eq_true] at hr
    obtain ⟨hb, hl⟩ := hr
    obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hb
    let F := i5C2ScalePeriods ρ
    obtain ⟨P, eP, hP⟩ := exists_polynomial_iterated_scaleBase hw hL
    obtain ⟨Q, eQ, hQ⟩ := exists_polynomial_eval F (endpointExpansion (n + 1) w)
    have hPQ : P.eval 0 = Q.eval 0 := by
      rw [eP, eQ, scaleEndpointExpansion_base n ρ hL]
    apply i5C2_eq_of_deriv_eq_of_finitePart _ hP hQ hPQ hs
    intro x hx
    have hd := hasDerivAt_iterated_param_one w hx hw
    rw [iteratedOneDerivative_eq_scaleEndpointSteps hx w hw] at hd
    refine ⟨_, hd, ?_⟩
    rw [endpointExpansion, hL, Option.getD_some]
    have hC : (fun y => eval F y (ofScalars (freezeScaleBase L))) =
        (fun _ : ℝ => i5C2EvalSum (fun m => (m.map F).prod) (freezeScaleBase L)) := by
      funext y
      exact eval_ofScalars F y _
    have h' := hasDerivAt_evalScaleSteps hx F (scaleEndpointSteps w) (endpointExpansion n)
    have he : evalScaleSteps x (scaleEndpointSteps w) (fun u => iterated x u 1) =
        evalScaleSteps x (scaleEndpointSteps w) (fun u => eval F x (endpointExpansion n u)) := by
      unfold evalScaleSteps
      congr 1
      apply List.map_congr_left
      intro p hp
      dsimp only
      rw [ih p.2.2 (scaleEndpointSteps_convergent hw hp) (List.all_eq_true.mp hl p hp) hx]
    rw [he]
    apply (h'.const_add (i5C2EvalSum (fun m => (m.map F).prod) (freezeScaleBase L)))
      |>.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun y => by
      dsimp only
      rw [eval_append, congrFun hC y]

end I5C2Pole

end QED.ThreeLoopD
