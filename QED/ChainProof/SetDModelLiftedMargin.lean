/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelLiftedOrder

/-!
# The angular margin at the common model exponents

All eight physical lines occur in a word. The parent has exponents one on
the first five lines and three on the remaining three. The parity minimum
accounts for additions to the closed denominators when lifting to this parent.
-/

public section

open QED.ChainProof.SetDWard
open QED.ChainProof.SetDNest (sdSlots)

namespace QED.ChainProof.SetDModel

/-- The extra closed propagators needed to reach the common endpoint. -/
@[expose] def sdModelLiftExtra (g : Fin 3) (j : Fin 4) (bump : Bool) : List (Fin 8) :=
  [5, 6, 7].flatMap fun i => List.replicate (3 - (sdMomentDenom g j bump).count i) i

/-- The selection condition on the original numerator, before the final
centered parity of the raised kernel has been imposed. -/
@[expose] def sdModelLiftChoice (g : Fin 3) (j : Fin 4) (bump : Bool)
    (state : Fin 4 → Fin 3) : Bool :=
  (sdSlots g j).2 &&
    ((sdMomentClosed j bump).filter (fun k => state k != 0)).length % 2 ==
      (if bump then 0 else 1)

/-- The margin check at the common endpoint; the radial degree is fourteen. -/
@[expose] def sdModelLiftedMarginTest (R : SdSoftRay) (g : Fin 3) (j : Fin 4) (bump : Bool)
    (state : Fin 4 → Fin 3) (open₃ open₄ : Bool) : Bool :=
  let center := sdMomentCenter g j bump state open₃ open₄
  let shift := sdMomentShift g j bump state
  let extra := sdModelLiftExtra g j bump
  let d := sdSoftLineOrder (sdMomentDenom g j bump ++ extra) R.w
  match sdModelLiftOrder R extra (center.length % 2 == 1) with
  | none => true
  | some c =>
    let margin := 2 * (d : ℤ) + 12 * R.u - 16 * R.f + c +
      (center.map (sdModelCenterOrder R)).sum + (shift.map (sdModelShiftOrder R)).sum
    decide ((d : ℤ) ≤ 13 * margin)

/-- Check the finite numerator states for one ray. -/
@[expose] def sdModelLiftedRayCheck (R : SdSoftRay) : Bool :=
  (List.finRange 3).all fun g =>
    (List.finRange 4).all fun j =>
      [false, true].all fun bump =>
        sdMomentStates.all fun state =>
          [false, true].all fun open₃ =>
            [false, true].all fun open₄ =>
              !sdModelLiftChoice g j bump state ||
                sdModelLiftedMarginTest R g j bump state open₃ open₄

private theorem model_momentStates_mem (state : Fin 4 → Fin 3) : state ∈ sdMomentStates := by
  refine List.mem_flatMap.mpr ⟨state 0, List.mem_finRange _, ?_⟩
  refine List.mem_flatMap.mpr ⟨state 1, List.mem_finRange _, ?_⟩
  refine List.mem_flatMap.mpr ⟨state 2, List.mem_finRange _, ?_⟩
  refine List.mem_map.mpr ⟨state 3, List.mem_finRange _, ?_⟩
  funext i
  fin_cases i <;> rfl

/-- The sector check bounds the logarithmic margin of every raised even choice. -/
theorem sdModel_liftedRayCheck_sound (R : SdSoftRay) (hR : sdModelLiftedRayCheck R = true)
    (g : Fin 3) (j : Fin 4) (bump : Bool) (state : Fin 4 → Fin 3) (open₃ open₄ : Bool)
    (hword : sdModelLiftChoice g j bump state = true)
    (l : List (Fin 8 × Fin 4)) (hl : l.map Prod.fst = sdModelLiftExtra g j bump)
    (hpar : ((l.filter fun t => t.2 == 3).length % 2 == 1) =
      ((sdMomentCenter g j bump state open₃ open₄).length % 2 == 1)) :
    let center := sdMomentCenter g j bump state open₃ open₄
    let shift := sdMomentShift g j bump state
    let d := sdSoftLineOrder (sdMomentDenom g j bump ++ sdModelLiftExtra g j bump) R.w
    (d : ℤ) ≤ 13 * (2 * (d : ℤ) + 12 * R.u - 16 * R.f +
      (l.map fun t => sdModelClosedLiftOrder R t.1 t.2).sum +
      (center.map (sdModelCenterOrder R)).sum + (shift.map (sdModelShiftOrder R)).sum) := by
  obtain ⟨c, hc, hcost⟩ := sdModel_liftOrder_le_choices R l
  rw [hl, hpar] at hc
  simp only [sdModelLiftedRayCheck, List.all_eq_true] at hR
  have hb (b : Bool) : b ∈ [false, true] := by cases b <;> simp
  have ht := hR g (List.mem_finRange g) j (List.mem_finRange j) bump (hb bump)
    state (model_momentStates_mem state) open₃ (hb open₃) open₄ (hb open₄)
  simp only [hword, Bool.not_true, Bool.false_or, sdModelLiftedMarginTest, hc,
    decide_eq_true_eq] at ht
  dsimp only
  omega

end QED.ChainProof.SetDModel
