/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelLiftedMarginReal
public import QED.ChainProof.SetDModelSectorIntegral
public import QED.ChainProof.SetDModelLiftedCoarse

/-!
# Lifted angular majorants on the simplex

The integer-order checker supplies the 25/26 exponent in the real sector
estimate. This gives a common integrability statement for the centered and
shift factors of a lifted word.
-/

public section

open MeasureTheory
open QED.ChainProof.SetDWard
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.TwoLoop (mergeWeights)

namespace QED.ChainProof.SetDModel

/-- A lifted even term has an integrable angular majorant once the rays
of its orientation pass the finite margin test. -/
theorem sdModel_integrableOn_liftedSectorRatio {n : ℕ} (hn : 0 < n)
    (o : Bool) (hcRay : ∀ i : Fin 38, sdModelLiftedRayCheck (sdCertifiedSoftRay o i) = true)
    (g : Fin 3) (j : Fin 4) (bump : Bool) (state : Fin 4 → Fin 3) (open₃ open₄ : Bool)
    (hword : sdModelLiftChoice g j bump state = true)
    (c : Fin (n + 1) → Fin 8) (hc : Function.Surjective c)
    (hrows : List.ofFn c = sdMomentDenom g j bump ++ sdModelLiftExtra g j bump)
    (l : List (Fin 8 × Fin 4)) (hl : l.map Prod.fst = sdModelLiftExtra g j bump)
    (hpar : ((l.filter fun t => t.2 == 3).length % 2 == 1) =
      ((sdMomentCenter g j bump state open₃ open₄).length % 2 == 1))
    (hk : (sdMomentCenter g j bump state open₃ open₄ ++ sdModelLiftCenter l).length ≤ 14)
    (he : (sdMomentCenter g j bump state open₃ open₄ ++ sdModelLiftCenter l).length % 2 = 0) :
    let center := sdMomentCenter g j bump state open₃ open₄ ++ sdModelLiftCenter l
    let shift := sdMomentShift g j bump state ++ sdModelLiftShift l
    IntegrableOn (fun x => sdModelSectorRatio o center shift
      ((center.length : ℝ) + shift.length - 6) (8 - center.length / 2)
      (mergeWeights c (simplexPoint x))) (simplexSet n) := by
  intro center shift
  refine sdModel_integrableOn_sectorRatio hn o c hc center shift
    ((center.length : ℝ) + shift.length - 6) (25 / 26) (by norm_num) (by norm_num)
    (8 - center.length / 2) ?_
  intro i
  rw [hrows]
  exact sdModel_liftedRay_real_bound _ (hcRay i) g j bump state open₃ open₄ hword l hl hpar hk he

private theorem liftCenter_length_le (l : List (Fin 8 × Fin 4)) :
    (sdModelLiftCenter l).length ≤ 2 * l.length := by
  induction l with
  | nil => decide
  | cons t l ih =>
    rcases t with ⟨i, s⟩
    fin_cases s <;> simp [sdModelLiftCenter, List.flatMap_cons] at ih ⊢ <;> omega

private theorem liftCenter_length_mod_two (l : List (Fin 8 × Fin 4)) :
    (sdModelLiftCenter l).length % 2 = (l.filter fun t => t.2 == 3).length % 2 := by
  induction l with
  | nil => decide
  | cons t l ih =>
    rcases t with ⟨i, s⟩
    fin_cases s <;> simp [sdModelLiftCenter, List.flatMap_cons] at ih ⊢ <;> omega

private theorem original_center_length_le (g : Fin 3) (j : Fin 4) (bump : Bool)
    (state : Fin 4 → Fin 3) (open₃ open₄ : Bool) :
    (sdMomentCenter g j bump state open₃ open₄).length ≤
      (sdMomentClosed j bump).length + (if bump then 3 else 2) := by
  have hf := List.length_filter_le (p := fun i => state i == 1) (sdMomentClosed j bump)
  cases open₃ <;> cases open₄ <;> cases bump <;> simp [sdMomentCenter] at hf ⊢ <;> omega

private theorem originalDegree_plus_lift_le (g : Fin 3) (j : Fin 4) (bump : Bool) :
    (sdMomentClosed j bump).length + (if bump then 3 else 2) +
      2 * (sdModelLiftExtra g j bump).length ≤ 15 := by
  fin_cases g <;> fin_cases j <;> cases bump <;> decide +kernel

/-- An even lifted Schwinger moment meets the radial degree and parity
bounds for the angular estimate. -/
theorem sdModel_lifted_even_degree_parity
    (g : Fin 3) (j : Fin 4) (bump : Bool) (state : Fin 4 → Fin 3) (open₃ open₄ : Bool)
    (l : List (Fin 8 × Fin 4)) (hl : l.map Prod.fst = sdModelLiftExtra g j bump)
    (he : (sdMomentCenter g j bump state open₃ open₄ ++ sdModelLiftCenter l).length % 2 = 0) :
    ((sdMomentCenter g j bump state open₃ open₄ ++ sdModelLiftCenter l).length ≤ 14) ∧
      (((l.filter fun t => t.2 == 3).length % 2 == 1) =
        ((sdMomentCenter g j bump state open₃ open₄).length % 2 == 1)) := by
  have h₁ := original_center_length_le g j bump state open₃ open₄
  have h₂ := liftCenter_length_le l
  have h₃ := originalDegree_plus_lift_le g j bump
  have hlen : l.length = (sdModelLiftExtra g j bump).length := by
    simpa only [List.length_map] using congrArg List.length hl
  have hmod := liftCenter_length_mod_two l
  rw [List.length_append] at he ⊢
  constructor
  · omega
  · have hh : (l.filter fun t => t.2 == 3).length % 2 =
        (sdMomentCenter g j bump state open₃ open₄).length % 2 := by omega
    rw [hh]

/-- For an even lifted word the certified sector cover gives an integrable
power-counting majorant on the simplex. -/
theorem sdModel_integrableOn_lifted_even {n : ℕ} (hn : 0 < n)
    (o : Bool) (g : Fin 3) (j : Fin 4) (bump : Bool) (state : Fin 4 → Fin 3) (open₃ open₄ : Bool)
    (hword : sdModelLiftChoice g j bump state = true)
    (c : Fin (n + 1) → Fin 8) (hc : Function.Surjective c)
    (hrows : List.ofFn c = sdMomentDenom g j bump ++ sdModelLiftExtra g j bump)
    (l : List (Fin 8 × Fin 4)) (hl : l.map Prod.fst = sdModelLiftExtra g j bump)
    (he : (sdMomentCenter g j bump state open₃ open₄ ++ sdModelLiftCenter l).length % 2 = 0) :
    let center := sdMomentCenter g j bump state open₃ open₄ ++ sdModelLiftCenter l
    let shift := sdMomentShift g j bump state ++ sdModelLiftShift l
    IntegrableOn (fun x => sdModelSectorRatio o center shift
      ((center.length : ℝ) + shift.length - 6) (8 - center.length / 2)
      (mergeWeights c (simplexPoint x))) (simplexSet n) := by
  obtain ⟨hk, hpar⟩ := sdModel_lifted_even_degree_parity g j bump state open₃ open₄ l hl he
  exact sdModel_integrableOn_liftedSectorRatio hn o (sdModel_certifiedLiftedRay o)
    g j bump state open₃ open₄ hword c hc hrows l hl hpar hk he

end QED.ChainProof.SetDModel
