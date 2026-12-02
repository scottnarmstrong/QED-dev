/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimGrouping
public import QED.ChainProof.SetDPhotonLimOrder

/-! # The finite list of even moments in the soft Ward derivative -/

public section

open QED.ChainProof.SetDNest (sdSlots)

namespace QED.ChainProof.SetDWard

/-- Per-index orders for one generating ray of a sector. -/
structure SdSoftRay where
  w : Fin 8 → ℕ
  u : ℕ
  f : ℕ
  h : Fin 8 → ℕ
  s : Fin 8 → ℕ

/-- Read the four lists of polynomial orders directly from the coefficients. -/
@[expose] def sdSoftRayOrderCheck (o : Bool) (R : SdSoftRay) : Bool :=
  R.u == sdSoftOrderAt (sdSoftUTerms o) R.w &&
  R.f == sdSoftOrderAt (sdSoftFTerms o) R.w &&
  (List.finRange 8).all (fun i =>
    R.h i == sdSoftOrderAt (sdSoftHTerms o i) R.w &&
    R.s i == sdSoftOrderAt (sdSoftSTerms o i) R.w)

/-- The closed numerator slots which still contain electron numerators. -/
@[expose] def sdMomentClosed (j : Fin 4) (bump : Bool) : List (Fin 4) :=
  (List.finRange 4).filter (fun i => bump || i != j)

/-- Label a closed numerator slot by its grouped row. -/
@[expose] def sdClosedRow (g : Fin 3) (i : Fin 4) : Fin 8 :=
  (sdSlots g i).1.natAdd 5

/-- The denominator rows with their multiplicities. -/
@[expose] def sdMomentDenom (g : Fin 3) (j : Fin 4) (bump : Bool) : List (Fin 8) :=
  [0, 1, 2, 3, 4] ++ (List.finRange 4).map (sdClosedRow g) ++
    (if bump then [sdClosedRow g j] else [])

/-- Rows of the centered numerator factors. State 0 is a mass, 1 is a
centered line, and 2 is the time shift. -/
@[expose] def sdMomentCenter (g : Fin 3) (j : Fin 4) (bump : Bool)
    (state : Fin 4 → Fin 3) (open₃ open₄ : Bool) : List (Fin 8) :=
  (if open₃ then [3] else []) ++ (if open₄ then [4] else []) ++
    ((sdMomentClosed j bump).filter (fun i => state i == 1)).map (sdClosedRow g) ++
    (if bump then [sdClosedRow g j] else [])

/-- Rows of the closed numerator factors supplied by the time shift. -/
@[expose] def sdMomentShift (g : Fin 3) (j : Fin 4) (bump : Bool)
    (state : Fin 4 → Fin 3) : List (Fin 8) :=
  ((sdMomentClosed j bump).filter (fun i => state i == 2)).map (sdClosedRow g)

/-- Parity constraints on the active-numerator states and centered factors. -/
@[expose] def sdMomentAdmissible (g : Fin 3) (j : Fin 4) (bump : Bool)
    (state : Fin 4 → Fin 3) (open₃ open₄ : Bool) : Bool :=
  (sdSlots g j).2 &&
  ((sdMomentClosed j bump).filter (fun i => state i != 0)).length % 2 ==
    (if bump then 0 else 1) &&
  (sdMomentCenter g j bump state open₃ open₄).length % 2 == 0

/-- The exponent inequality on one ray. It uses twice the power count to
keep the row-variance contributions integral. -/
@[expose] def sdMomentRayGood (R : SdSoftRay) (den center shift : List (Fin 8)) : Bool :=
  let n := den.length
  let k := center.length
  let l := shift.length
  let a := 8 + k + l - n
  let b := n - 6 - k / 2
  (n ≤ 8 + k + l) && (0 < b) &&
  17 * (2 * a * R.u + 2 * b * R.f) ≤
    32 * sdSoftLineOrder den R.w +
      17 * (sdSoftLineOrder center R.h + 2 * sdSoftLineOrder shift R.s)

/-- All assignments of the three states to the four slots. -/
@[expose] def sdMomentStates : List (Fin 4 → Fin 3) :=
  (List.finRange 3).flatMap fun a =>
    (List.finRange 3).flatMap fun b =>
      (List.finRange 3).flatMap fun c =>
        (List.finRange 3).map fun d => ![a, b, c, d]

private theorem sd_momentStates_mem (state : Fin 4 → Fin 3) : state ∈ sdMomentStates := by
  refine List.mem_flatMap.mpr ⟨state 0, List.mem_finRange _, ?_⟩
  refine List.mem_flatMap.mpr ⟨state 1, List.mem_finRange _, ?_⟩
  refine List.mem_flatMap.mpr ⟨state 2, List.mem_finRange _, ?_⟩
  refine List.mem_map.mpr ⟨state 3, List.mem_finRange _, ?_⟩
  funext i
  fin_cases i <;> rfl

/-- Check each numerator pattern permitted by the spin selection and parity. -/
@[expose] def sdSoftRayMarginCheck (R : SdSoftRay) : Bool :=
  (List.finRange 3).all fun g =>
    (List.finRange 4).all fun j =>
      [false, true].all fun bump =>
        sdMomentStates.all fun state =>
          [false, true].all fun open₃ =>
            [false, true].all fun open₄ =>
              !sdMomentAdmissible g j bump state open₃ open₄ ||
                sdMomentRayGood R (sdMomentDenom g j bump)
                  (sdMomentCenter g j bump state open₃ open₄)
                  (sdMomentShift g j bump state)

/-- The kernel-checked ray satisfies the claimed bound for the actual finite
parity choices. -/
theorem sd_softRayMarginCheck_sound (R : SdSoftRay) (h : sdSoftRayMarginCheck R = true)
    (g : Fin 3) (j : Fin 4) (bump : Bool) (state : Fin 4 → Fin 3) (open₃ open₄ : Bool)
    (ha : sdMomentAdmissible g j bump state open₃ open₄ = true) :
    sdMomentRayGood R (sdMomentDenom g j bump)
      (sdMomentCenter g j bump state open₃ open₄) (sdMomentShift g j bump state) = true := by
  simp only [sdSoftRayMarginCheck, List.all_eq_true] at h
  have hb (b : Bool) : b ∈ [false, true] := by cases b <;> simp
  simpa only [ha, Bool.not_true, Bool.false_or] using
    h g (List.mem_finRange g) j (List.mem_finRange j) bump (hb bump)
      state (sd_momentStates_mem state) open₃ (hb open₃) open₄ (hb open₄)

end QED.ChainProof.SetDWard

end
