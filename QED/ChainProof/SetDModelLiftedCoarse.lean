/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelLiftedCritical

/-!
# An unconditional ray bound before imposing parity

Most rays have sufficient margin if each factor is allowed to take its least
order independently. Only the rays where this estimate fails need the full
parity test.
-/

public section

open QED.ChainProof.SetDWard
open QED.ChainProof.SetDNest (sdSlots)

namespace QED.ChainProof.SetDModel

private def extraMin (R : SdSoftRay) (i : Fin 8) : ℤ :=
  min 0 (min (2 * sdModelCenterOrder R i) (2 * sdModelShiftOrder R i))

private theorem extraMin_le_liftOrder (R : SdSoftRay) (l : List (Fin 8)) (p : Bool)
    (c : ℤ) (hc : sdModelLiftOrder R l p = some c) :
    (l.map (extraMin R)).sum ≤ c := by
  induction l generalizing p c with
  | nil => cases p <;> simp_all [sdModelLiftOrder]
  | cons i l ih =>
    have hodd : extraMin R i ≤ sdModelClosedLiftOrder R i 3 := by
      have h₁ := (min_le_right (0 : ℤ) _).trans
        (min_le_left (2 * sdModelCenterOrder R i) (2 * sdModelShiftOrder R i))
      have h₂ := (min_le_right (0 : ℤ) _).trans
        (min_le_right (2 * sdModelCenterOrder R i) (2 * sdModelShiftOrder R i))
      change extraMin R i ≤ _ at h₁ h₂
      change extraMin R i ≤ sdModelCenterOrder R i + sdModelShiftOrder R i
      omega
    rw [sdModelLiftOrder] at hc
    cases he : sdModelLiftOrder R l p with
    | none =>
      cases ho : sdModelLiftOrder R l (!p) with
      | none => simp [he, ho, sdModelMinOrder] at hc
      | some o =>
        simp only [he, ho, Option.map_none, Option.map_some, sdModelMinOrder,
          Option.some.injEq] at hc
        rw [← hc]
        exact add_le_add hodd (ih _ _ ho)
    | some e =>
      cases ho : sdModelLiftOrder R l (!p) with
      | none =>
        simp only [he, ho, Option.map_none, Option.map_some, sdModelMinOrder,
          Option.some.injEq] at hc
        rw [← hc]
        exact add_le_add (le_refl _) (ih _ _ he)
      | some o =>
        simp only [he, ho, Option.map_some, sdModelMinOrder, Option.some.injEq] at hc
        rw [← hc]
        exact le_min (add_le_add (le_refl _) (ih _ _ he)) (add_le_add hodd (ih _ _ ho))

private def closedMin (R : SdSoftRay) (i : Fin 8) : ℤ :=
  min 0 (min (sdModelCenterOrder R i) (sdModelShiftOrder R i))

private theorem closedMin_le_choices (R : SdSoftRay) (g : Fin 3)
    (l : List (Fin 4)) (s : Fin 4 → Fin 3) :
    (l.map fun k => closedMin R (sdClosedRow g k)).sum ≤
      ((l.filter fun k => s k == 1).map fun k => sdModelCenterOrder R (sdClosedRow g k)).sum +
      ((l.filter fun k => s k == 2).map fun k => sdModelShiftOrder R (sdClosedRow g k)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have h₀ : closedMin R (sdClosedRow g i) ≤ 0 := min_le_left _ _
    have h₁ : closedMin R (sdClosedRow g i) ≤ sdModelCenterOrder R (sdClosedRow g i) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h₂ : closedMin R (sdClosedRow g i) ≤ sdModelShiftOrder R (sdClosedRow g i) :=
      (min_le_right _ _).trans (min_le_right _ _)
    rcases Fin.eq_zero_or_eq_succ (s i) with h | ⟨k, h⟩
    · simp [h]; omega
    · fin_cases k <;> simp [h] <;> omega

private theorem originalCost_le (R : SdSoftRay) (g : Fin 3) (j : Fin 4)
    (bump : Bool) (state : Fin 4 → Fin 3) (open₃ open₄ : Bool) :
    min 0 (sdModelCenterOrder R 3) + min 0 (sdModelCenterOrder R 4) +
        ((sdMomentClosed j bump).map fun k => closedMin R (sdClosedRow g k)).sum +
        (if bump then sdModelCenterOrder R (sdClosedRow g j) else 0) ≤
      ((sdMomentCenter g j bump state open₃ open₄).map (sdModelCenterOrder R)).sum +
      ((sdMomentShift g j bump state).map (sdModelShiftOrder R)).sum := by
  have hZ := closedMin_le_choices R g (sdMomentClosed j bump) state
  have hOpen (v : Bool) (i : Fin 8) : min 0 (sdModelCenterOrder R i) ≤
      ((if v then [i] else []).map (sdModelCenterOrder R)).sum := by
    cases v
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans_eq (add_zero _).symm
  have hBump : (if bump then sdModelCenterOrder R (sdClosedRow g j) else 0) =
      ((if bump then [sdClosedRow g j] else []).map (sdModelCenterOrder R)).sum := by
    cases bump
    · rfl
    · exact (add_zero _).symm
  simp only [sdMomentCenter, sdMomentShift, List.map_append, List.sum_append,
    List.map_map, Function.comp_def]
  rw [hBump]
  have h₃ := hOpen open₃ 3
  have h₄ := hOpen open₄ 4
  omega

/-- The factorwise check, which need only enumerate the gap and insertion slot. -/
private def sdModelLiftedCoarseCheck (R : SdSoftRay) : Bool :=
  (List.finRange 3).all fun g =>
    (List.finRange 4).all fun j =>
      [false, true].all fun bump =>
        let extra := sdModelLiftExtra g j bump
        let d := sdSoftLineOrder (sdMomentDenom g j bump ++ extra) R.w
        let closed := ((sdMomentClosed j bump).map fun k => closedMin R (sdClosedRow g k)).sum
        let cost := min 0 (sdModelCenterOrder R 3) + min 0 (sdModelCenterOrder R 4) + closed +
          (if bump then sdModelCenterOrder R (sdClosedRow g j) else 0) +
          (extra.map (extraMin R)).sum
        !(sdSlots g j).2 || decide ((d : ℤ) ≤ 13 * (2 * (d : ℤ) + 12 * R.u - 16 * R.f + cost))

/-- The factorwise check suffices for the parity-resolved test. -/
private theorem sdModel_liftedCoarseCheck_sound (R : SdSoftRay)
    (hR : sdModelLiftedCoarseCheck R = true) : sdModelLiftedRayCheck R = true := by
  simp only [sdModelLiftedCoarseCheck, List.all_eq_true] at hR
  simp only [sdModelLiftedRayCheck, List.all_eq_true]
  intro g hg j hj bump hb state _ open₃ _ open₄ _
  by_cases hw : sdModelLiftChoice g j bump state = true
  · have hslot := hw
    simp only [sdModelLiftChoice, Bool.and_eq_true] at hslot
    have hs := hslot.1
    have hh := hR g hg j hj bump hb
    simp only [hs, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hh
    simp only [hw, Bool.not_true, Bool.false_or]
    cases he : sdModelLiftOrder R (sdModelLiftExtra g j bump)
        ((sdMomentCenter g j bump state open₃ open₄).length % 2 == 1) with
    | none => simp only [sdModelLiftedMarginTest, he]
    | some value =>
      simp only [sdModelLiftedMarginTest, he, decide_eq_true_eq]
      have hE := extraMin_le_liftOrder R _ _ value he
      have hZ := originalCost_le R g j bump state open₃ open₄
      omega
  · simp [Bool.eq_false_iff.mpr hw]

private theorem lifted_margin_false_20 :
    sdModelLiftedRayCheck (sdCertifiedSoftRay false 20) = true := by decide +kernel

private theorem lifted_margin_false_37 :
    sdModelLiftedRayCheck (sdCertifiedSoftRay false 37) = true := by decide +kernel

private theorem lifted_margin_true_20 :
    sdModelLiftedRayCheck (sdCertifiedSoftRay true 20) = true := by decide +kernel

private theorem lifted_margin_true_37 :
    sdModelLiftedRayCheck (sdCertifiedSoftRay true 37) = true := by decide +kernel

/-- Every ray of the two soft-sector covers has a certified lifted margin. -/
theorem sdModel_certifiedLiftedRay (o : Bool) (i : Fin 38) :
    sdModelLiftedRayCheck (sdCertifiedSoftRay o i) = true := by
  cases o
  · fin_cases i
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCriticalRayCheck false
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact lifted_margin_false_20
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact lifted_margin_false_37
  · fin_cases i
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCriticalRayCheck true
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact lifted_margin_true_20
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact sdModel_liftedCoarseCheck_sound _ (by decide +kernel)
    · exact lifted_margin_true_37

end QED.ChainProof.SetDModel
