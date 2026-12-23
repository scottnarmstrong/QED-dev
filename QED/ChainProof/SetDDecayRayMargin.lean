/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimRayData

/-! # Ray margins after absorbing the closed mass insertions

An even number `2 κ` of closed mass insertions is absorbed by `κ` of the radial powers, at the
cost of the inverse power `κ` of the total closed parameter weight. The certified rays keep
the exponent `16/17` for every admissible moment.
-/

public section

namespace QED.ChainProof.SetDDecay

open QED.ChainProof.SetDWard

/-- Order of the total closed parameter weight on an integer ray. -/
@[expose] def closedOrder (w : Fin 8 → ℕ) : ℕ := min (w 5) (min (w 6) (w 7))

/-- The number of closed slots which contribute a mass insertion. -/
@[expose] def momentMass (j : Fin 4) (bump : Bool) (state : Fin 4 → Fin 3) : ℕ :=
  ((sdMomentClosed j bump).filter (fun i => state i == 0)).length

/-- The exponent inequality on one ray after absorption of `2 κ` insertions. -/
@[expose] def decayRayGood (R : SdSoftRay) (den center shift : List (Fin 8)) (κ : ℕ) : Bool :=
  let n := den.length
  let k := center.length
  let l := shift.length
  let a := 8 + k + l - (n - κ)
  let b := (n - κ) - 6 - k / 2
  (n - κ ≤ 8 + k + l) && (0 < b) &&
  17 * (2 * a * R.u + 2 * b * R.f + 2 * κ * closedOrder R.w) ≤
    32 * sdSoftLineOrder den R.w +
      17 * (sdSoftLineOrder center R.h + 2 * sdSoftLineOrder shift R.s)

/-- Check the parity of the insertions and the margin for each admissible pattern. -/
@[expose] def decayRayCheck (R : SdSoftRay) : Bool :=
  (List.finRange 3).all fun g =>
    (List.finRange 4).all fun j =>
      [false, true].all fun bump =>
        sdMomentStates.all fun state =>
          [false, true].all fun open₃ =>
            [false, true].all fun open₄ =>
              !sdMomentAdmissible g j bump state open₃ open₄ ||
                (momentMass j bump state % 2 == 0 &&
                  decayRayGood R (sdMomentDenom g j bump)
                    (sdMomentCenter g j bump state open₃ open₄)
                    (sdMomentShift g j bump state) (momentMass j bump state / 2))

private theorem momentStates_mem (state : Fin 4 → Fin 3) : state ∈ sdMomentStates := by
  refine List.mem_flatMap.mpr ⟨state 0, List.mem_finRange _, ?_⟩
  refine List.mem_flatMap.mpr ⟨state 1, List.mem_finRange _, ?_⟩
  refine List.mem_flatMap.mpr ⟨state 2, List.mem_finRange _, ?_⟩
  refine List.mem_map.mpr ⟨state 3, List.mem_finRange _, ?_⟩
  funext i
  fin_cases i <;> rfl

/-- A checked ray has even insertions and the claimed margin on each admissible moment. -/
theorem decayRayCheck_sound (R : SdSoftRay) (h : decayRayCheck R = true)
    (g : Fin 3) (j : Fin 4) (bump : Bool) (state : Fin 4 → Fin 3) (open₃ open₄ : Bool)
    (ha : sdMomentAdmissible g j bump state open₃ open₄ = true) :
    momentMass j bump state % 2 = 0 ∧ decayRayGood R (sdMomentDenom g j bump)
      (sdMomentCenter g j bump state open₃ open₄) (sdMomentShift g j bump state)
      (momentMass j bump state / 2) = true := by
  simp only [decayRayCheck, List.all_eq_true] at h
  have hb (b : Bool) : b ∈ [false, true] := by cases b <;> simp
  simpa only [ha, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] using
    h g (List.mem_finRange g) j (List.mem_finRange j) bump (hb bump)
      state (momentStates_mem state) open₃ (hb open₃) open₄ (hb open₄)

private theorem ray_false_0 : ∀ i : Fin 38, i.val / 5 = 0 →
    decayRayCheck (sdCertifiedSoftRay false i) = true := by
  decide +kernel

private theorem ray_false_1 : ∀ i : Fin 38, i.val / 5 = 1 →
    decayRayCheck (sdCertifiedSoftRay false i) = true := by
  decide +kernel

private theorem ray_false_2 : ∀ i : Fin 38, i.val / 5 = 2 →
    decayRayCheck (sdCertifiedSoftRay false i) = true := by
  decide +kernel

private theorem ray_false_3 : ∀ i : Fin 38, i.val / 5 = 3 →
    decayRayCheck (sdCertifiedSoftRay false i) = true := by
  decide +kernel

private theorem ray_false_4 : ∀ i : Fin 38, i.val / 5 = 4 →
    decayRayCheck (sdCertifiedSoftRay false i) = true := by
  decide +kernel

private theorem ray_false_5 : ∀ i : Fin 38, i.val / 5 = 5 →
    decayRayCheck (sdCertifiedSoftRay false i) = true := by
  decide +kernel

private theorem ray_false_6 : ∀ i : Fin 38, i.val / 5 = 6 →
    decayRayCheck (sdCertifiedSoftRay false i) = true := by
  decide +kernel

private theorem ray_false_7 : ∀ i : Fin 38, i.val / 5 = 7 →
    decayRayCheck (sdCertifiedSoftRay false i) = true := by
  decide +kernel

private theorem ray_true_0 : ∀ i : Fin 38, i.val / 5 = 0 →
    decayRayCheck (sdCertifiedSoftRay true i) = true := by
  decide +kernel

private theorem ray_true_1 : ∀ i : Fin 38, i.val / 5 = 1 →
    decayRayCheck (sdCertifiedSoftRay true i) = true := by
  decide +kernel

private theorem ray_true_2 : ∀ i : Fin 38, i.val / 5 = 2 →
    decayRayCheck (sdCertifiedSoftRay true i) = true := by
  decide +kernel

private theorem ray_true_3 : ∀ i : Fin 38, i.val / 5 = 3 →
    decayRayCheck (sdCertifiedSoftRay true i) = true := by
  decide +kernel

private theorem ray_true_4 : ∀ i : Fin 38, i.val / 5 = 4 →
    decayRayCheck (sdCertifiedSoftRay true i) = true := by
  decide +kernel

private theorem ray_true_5 : ∀ i : Fin 38, i.val / 5 = 5 →
    decayRayCheck (sdCertifiedSoftRay true i) = true := by
  decide +kernel

private theorem ray_true_6 : ∀ i : Fin 38, i.val / 5 = 6 →
    decayRayCheck (sdCertifiedSoftRay true i) = true := by
  decide +kernel

private theorem ray_true_7 : ∀ i : Fin 38, i.val / 5 = 7 →
    decayRayCheck (sdCertifiedSoftRay true i) = true := by
  decide +kernel

/-- Every certified ray satisfies the margin with the mass insertions absorbed. -/
theorem certifiedRay_decay (o : Bool) (i : Fin 38) :
    decayRayCheck (sdCertifiedSoftRay o i) = true := by
  obtain h | h | h | h | h | h | h | h : i.val / 5 = 0 ∨ i.val / 5 = 1 ∨ i.val / 5 = 2 ∨
      i.val / 5 = 3 ∨ i.val / 5 = 4 ∨ i.val / 5 = 5 ∨ i.val / 5 = 6 ∨ i.val / 5 = 7 := by omega
  · cases o; exacts [ray_false_0 i h, ray_true_0 i h]
  · cases o; exacts [ray_false_1 i h, ray_true_1 i h]
  · cases o; exacts [ray_false_2 i h, ray_true_2 i h]
  · cases o; exacts [ray_false_3 i h, ray_true_3 i h]
  · cases o; exacts [ray_false_4 i h, ray_true_4 i h]
  · cases o; exacts [ray_false_5 i h, ray_true_5 i h]
  · cases o; exacts [ray_false_6 i h, ray_true_6 i h]
  · cases o; exacts [ray_false_7 i h, ray_true_7 i h]

end QED.ChainProof.SetDDecay

end
