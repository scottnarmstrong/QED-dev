/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardPower

/-! # Decay allocations for the Ward words with single-mass photons -/

public section

open QED.ChainProof.SetALinkV
open QED.ChainProof.SetDNest

namespace QED.ChainProof.SetDWard

/-- Single-mass exterior exponents and the base triangle exponents. -/
@[expose] def sdParamBase : Fin 6 → ℕ := ![3, 2, 3, 1, 1, 1]

private theorem sd_paramExponent_swap (j d : Fin 3) :
    (fun x => (sdParamBase + sdWardAdd j 1 + sdWardAdd d 1) x * 3) =
      fun x => (sdParamBase + sdWardAdd d 1 + sdWardAdd j 1) x * 3 := by
  funext x
  simp only [Pi.add_apply]
  rw [add_right_comm]

private def sdParamDecode (code : Fin 6 → ℕ) (x : Fin 6) (p : Fin 3) : ℕ :=
  code x / (100 ^ (2 - p.val)) % 100

private def sdParamAlloc_false00 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![90000, 600, 40500, 9, 3, 201]
  | (0, 1, 4) => ![90000, 600, 40500, 9, 3, 201]
  | (0, 1, 5) => ![90000, 600, 40500, 9, 201, 3]
  | (0, 2, 3) => ![90000, 40200, 900, 9, 3, 201]
  | (0, 2, 4) => ![90000, 40200, 900, 9, 3, 201]
  | (0, 2, 5) => ![90000, 40200, 900, 207, 3, 3]
  | (0, 3, 5) => ![90000, 40101, 9, 900, 300, 3]
  | (0, 4, 5) => ![90000, 105, 40005, 900, 300, 3]
  | (1, 2, 3) => ![70200, 60000, 900, 9, 3, 201]
  | (1, 2, 4) => ![70200, 60000, 900, 207, 3, 3]
  | (1, 2, 5) => ![70200, 60000, 900, 207, 3, 3]
  | (1, 3, 4) => ![405, 60000, 70002, 900, 3, 3]
  | (1, 3, 5) => ![70200, 60000, 207, 900, 3, 3]
  | (2, 3, 4) => ![108, 40002, 90000, 900, 3, 300]
  | (2, 4, 5) => ![40500, 501, 90000, 9, 300, 3]
  | (3, 4, 5) => ![40500, 501, 9, 90000, 300, 3]
  | _ => 0

private theorem sdParamGood_false00 : ∀ t, Sorted3 t →
    triDet (sdWardRows false) t ≠ 0 →
    goodB (sdWardRows false) (fun x => (sdParamBase + sdWardAdd 0 1 + sdWardAdd 0 1) x * 3) 13 t
      (sdParamDecode (sdParamAlloc_false00 t)) = true := by decide +kernel

private def sdParamAlloc_false01 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![90000, 600, 40500, 6, 6, 201]
  | (0, 1, 4) => ![90000, 600, 40500, 6, 6, 201]
  | (0, 1, 5) => ![90000, 600, 40500, 6, 204, 3]
  | (0, 2, 3) => ![90000, 40200, 900, 6, 6, 201]
  | (0, 2, 4) => ![90000, 40200, 900, 6, 6, 201]
  | (0, 2, 5) => ![90000, 40200, 900, 204, 6, 3]
  | (0, 3, 5) => ![90000, 40101, 9, 600, 600, 3]
  | (0, 4, 5) => ![90000, 105, 40005, 600, 600, 3]
  | (1, 2, 3) => ![70200, 60000, 900, 6, 6, 201]
  | (1, 2, 4) => ![70200, 60000, 900, 204, 6, 3]
  | (1, 2, 5) => ![70200, 60000, 900, 204, 6, 3]
  | (1, 3, 4) => ![702, 60000, 70002, 600, 6, 3]
  | (1, 3, 5) => ![70200, 60000, 504, 600, 6, 3]
  | (2, 3, 4) => ![405, 40002, 90000, 600, 6, 300]
  | (2, 4, 5) => ![40500, 204, 90000, 6, 600, 3]
  | (3, 4, 5) => ![70200, 501, 9, 60000, 600, 3]
  | _ => 0

private theorem sdParamGood_false01 : ∀ t, Sorted3 t →
    triDet (sdWardRows false) t ≠ 0 →
    goodB (sdWardRows false) (fun x => (sdParamBase + sdWardAdd 0 1 + sdWardAdd 1 1) x * 3) 13 t
      (sdParamDecode (sdParamAlloc_false01 t)) = true := by decide +kernel

private def sdParamAlloc_false02 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![90000, 600, 40500, 6, 3, 204]
  | (0, 1, 4) => ![90000, 600, 40500, 6, 3, 204]
  | (0, 1, 5) => ![90000, 600, 40500, 6, 201, 6]
  | (0, 2, 3) => ![90000, 40200, 900, 6, 3, 204]
  | (0, 2, 4) => ![90000, 40200, 900, 6, 3, 204]
  | (0, 2, 5) => ![90000, 40200, 900, 204, 3, 6]
  | (0, 3, 5) => ![90000, 40200, 207, 600, 300, 6]
  | (0, 4, 5) => ![90000, 402, 40005, 600, 300, 6]
  | (1, 2, 3) => ![70200, 60000, 900, 6, 3, 204]
  | (1, 2, 4) => ![70200, 60000, 900, 204, 3, 6]
  | (1, 2, 5) => ![70200, 60000, 900, 204, 3, 6]
  | (1, 3, 4) => ![702, 60000, 70002, 600, 3, 6]
  | (1, 3, 5) => ![70200, 60000, 504, 600, 3, 6]
  | (2, 3, 4) => ![108, 40002, 90000, 600, 3, 600]
  | (2, 4, 5) => ![40500, 501, 90000, 6, 300, 6]
  | (3, 4, 5) => ![50400, 600, 20007, 60000, 300, 6]
  | _ => 0

private theorem sdParamGood_false02 : ∀ t, Sorted3 t →
    triDet (sdWardRows false) t ≠ 0 →
    goodB (sdWardRows false) (fun x => (sdParamBase + sdWardAdd 0 1 + sdWardAdd 2 1) x * 3) 13 t
      (sdParamDecode (sdParamAlloc_false02 t)) = true := by decide +kernel

private def sdParamAlloc_false11 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![90000, 600, 40500, 3, 9, 201]
  | (0, 1, 4) => ![90000, 600, 40500, 3, 9, 201]
  | (0, 1, 5) => ![90000, 600, 40500, 3, 207, 3]
  | (0, 2, 3) => ![90000, 40200, 900, 3, 9, 201]
  | (0, 2, 4) => ![90000, 40200, 900, 3, 9, 201]
  | (0, 2, 5) => ![90000, 40200, 900, 201, 9, 3]
  | (0, 3, 5) => ![90000, 40101, 9, 300, 900, 3]
  | (0, 4, 5) => ![90000, 105, 40005, 300, 900, 3]
  | (1, 2, 3) => ![70200, 60000, 900, 3, 9, 201]
  | (1, 2, 4) => ![70200, 60000, 900, 201, 9, 3]
  | (1, 2, 5) => ![70200, 60000, 900, 201, 9, 3]
  | (1, 3, 4) => ![900, 60000, 70101, 300, 9, 3]
  | (1, 3, 5) => ![70200, 60000, 801, 300, 9, 3]
  | (2, 3, 4) => ![702, 40002, 90000, 300, 9, 300]
  | (2, 4, 5) => ![40401, 6, 90000, 3, 900, 3]
  | (3, 4, 5) => ![90000, 402, 10008, 30000, 900, 3]
  | _ => 0

private theorem sdParamGood_false11 : ∀ t, Sorted3 t →
    triDet (sdWardRows false) t ≠ 0 →
    goodB (sdWardRows false) (fun x => (sdParamBase + sdWardAdd 1 1 + sdWardAdd 1 1) x * 3) 13 t
      (sdParamDecode (sdParamAlloc_false11 t)) = true := by decide +kernel

private def sdParamAlloc_false12 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![90000, 600, 40500, 3, 6, 204]
  | (0, 1, 4) => ![90000, 600, 40500, 3, 6, 204]
  | (0, 1, 5) => ![90000, 600, 40500, 3, 204, 6]
  | (0, 2, 3) => ![90000, 40200, 900, 3, 6, 204]
  | (0, 2, 4) => ![90000, 40200, 900, 3, 6, 204]
  | (0, 2, 5) => ![90000, 40200, 900, 201, 6, 6]
  | (0, 3, 5) => ![90000, 40200, 207, 300, 600, 6]
  | (0, 4, 5) => ![90000, 402, 40005, 300, 600, 6]
  | (1, 2, 3) => ![70200, 60000, 900, 3, 6, 204]
  | (1, 2, 4) => ![70200, 60000, 900, 201, 6, 6]
  | (1, 2, 5) => ![70200, 60000, 900, 201, 6, 6]
  | (1, 3, 4) => ![900, 60000, 70101, 300, 6, 6]
  | (1, 3, 5) => ![70200, 60000, 801, 300, 6, 6]
  | (2, 3, 4) => ![405, 40002, 90000, 300, 6, 600]
  | (2, 4, 5) => ![40500, 204, 90000, 3, 600, 6]
  | (3, 4, 5) => ![80100, 600, 20007, 30000, 600, 6]
  | _ => 0

private theorem sdParamGood_false12 : ∀ t, Sorted3 t →
    triDet (sdWardRows false) t ≠ 0 →
    goodB (sdWardRows false) (fun x => (sdParamBase + sdWardAdd 1 1 + sdWardAdd 2 1) x * 3) 13 t
      (sdParamDecode (sdParamAlloc_false12 t)) = true := by decide +kernel

private def sdParamAlloc_false22 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![90000, 600, 40500, 3, 3, 207]
  | (0, 1, 4) => ![90000, 600, 40500, 3, 3, 207]
  | (0, 1, 5) => ![90000, 600, 40500, 3, 201, 9]
  | (0, 2, 3) => ![90000, 40200, 900, 3, 3, 207]
  | (0, 2, 4) => ![90000, 40200, 900, 3, 3, 207]
  | (0, 2, 5) => ![90000, 40200, 900, 201, 3, 9]
  | (0, 3, 5) => ![90000, 40200, 504, 300, 300, 9]
  | (0, 4, 5) => ![90000, 600, 40104, 300, 300, 9]
  | (1, 2, 3) => ![70200, 60000, 900, 3, 3, 207]
  | (1, 2, 4) => ![70200, 60000, 900, 201, 3, 9]
  | (1, 2, 5) => ![70200, 60000, 900, 201, 3, 9]
  | (1, 3, 4) => ![900, 60000, 70101, 300, 3, 9]
  | (1, 3, 5) => ![70200, 60000, 801, 300, 3, 9]
  | (2, 3, 4) => ![108, 40002, 90000, 300, 3, 900]
  | (2, 4, 5) => ![40500, 501, 90000, 3, 300, 9]
  | (3, 4, 5) => ![50400, 600, 50004, 30000, 300, 9]
  | _ => 0

private theorem sdParamGood_false22 : ∀ t, Sorted3 t →
    triDet (sdWardRows false) t ≠ 0 →
    goodB (sdWardRows false) (fun x => (sdParamBase + sdWardAdd 2 1 + sdWardAdd 2 1) x * 3) 13 t
      (sdParamDecode (sdParamAlloc_false22 t)) = true := by decide +kernel

private theorem sdParamUnimodular_false : ∀ t, Sorted3 t →
    triDet (sdWardRows false) t ≠ 0 →
    |triDet (sdWardRows false) t| = 1 := by decide +kernel

private theorem sdParamBasis_false (j d : Fin 3) :
    BasisCrit (sdWardRows false)
      (fun x => (sdParamBase + sdWardAdd j 1 + sdWardAdd d 1) x * 3) 13 := by
  refine ⟨⟨(0, 1, 3), by decide +kernel⟩, fun t hs ht =>
    ⟨sdParamUnimodular_false t hs ht, ?_⟩⟩
  fin_cases j <;> fin_cases d
  · exact (⟨_, goodB_sound (sdParamGood_false00 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows false)
        (fun x => (sdParamBase + sdWardAdd 0 1 + sdWardAdd 0 1) x * 3) 13 t c)
  · exact (⟨_, goodB_sound (sdParamGood_false01 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows false)
        (fun x => (sdParamBase + sdWardAdd 0 1 + sdWardAdd 1 1) x * 3) 13 t c)
  · exact (⟨_, goodB_sound (sdParamGood_false02 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows false)
        (fun x => (sdParamBase + sdWardAdd 0 1 + sdWardAdd 2 1) x * 3) 13 t c)
  · change ∃ c, GoodAlloc _
      (fun x => (sdParamBase + sdWardAdd 1 1 + sdWardAdd 0 1) x * 3) 13 t c
    rw [sd_paramExponent_swap 1 0]
    exact (⟨_, goodB_sound (sdParamGood_false01 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows false)
        (fun x => (sdParamBase + sdWardAdd 0 1 + sdWardAdd 1 1) x * 3) 13 t c)
  · exact (⟨_, goodB_sound (sdParamGood_false11 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows false)
        (fun x => (sdParamBase + sdWardAdd 1 1 + sdWardAdd 1 1) x * 3) 13 t c)
  · exact (⟨_, goodB_sound (sdParamGood_false12 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows false)
        (fun x => (sdParamBase + sdWardAdd 1 1 + sdWardAdd 2 1) x * 3) 13 t c)
  · change ∃ c, GoodAlloc _
      (fun x => (sdParamBase + sdWardAdd 2 1 + sdWardAdd 0 1) x * 3) 13 t c
    rw [sd_paramExponent_swap 2 0]
    exact (⟨_, goodB_sound (sdParamGood_false02 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows false)
        (fun x => (sdParamBase + sdWardAdd 0 1 + sdWardAdd 2 1) x * 3) 13 t c)
  · change ∃ c, GoodAlloc _
      (fun x => (sdParamBase + sdWardAdd 2 1 + sdWardAdd 1 1) x * 3) 13 t c
    rw [sd_paramExponent_swap 2 1]
    exact (⟨_, goodB_sound (sdParamGood_false12 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows false)
        (fun x => (sdParamBase + sdWardAdd 1 1 + sdWardAdd 2 1) x * 3) 13 t c)
  · exact (⟨_, goodB_sound (sdParamGood_false22 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows false)
        (fun x => (sdParamBase + sdWardAdd 2 1 + sdWardAdd 2 1) x * 3) 13 t c)

private def sdParamAlloc_true00 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![90000, 600, 40500, 9, 201, 3]
  | (0, 1, 4) => ![90000, 600, 40500, 207, 3, 3]
  | (0, 1, 5) => ![90000, 600, 40500, 207, 3, 3]
  | (0, 2, 3) => ![90000, 40200, 900, 9, 3, 201]
  | (0, 2, 4) => ![90000, 40200, 900, 207, 3, 3]
  | (0, 2, 5) => ![90000, 40200, 900, 207, 3, 3]
  | (0, 3, 4) => ![90000, 402, 40005, 900, 3, 3]
  | (0, 3, 5) => ![90000, 40200, 207, 900, 3, 3]
  | (1, 2, 3) => ![70200, 60000, 900, 9, 3, 201]
  | (1, 2, 4) => ![70200, 60000, 900, 9, 3, 201]
  | (1, 2, 5) => ![70200, 60000, 900, 207, 3, 3]
  | (1, 3, 5) => ![70101, 60000, 9, 900, 300, 3]
  | (1, 4, 5) => ![108, 60000, 70002, 900, 300, 3]
  | (2, 3, 4) => ![40104, 6, 90000, 900, 3, 300]
  | (2, 4, 5) => ![900, 40101, 90000, 9, 300, 3]
  | (3, 4, 5) => ![801, 40200, 9, 90000, 300, 3]
  | _ => 0

private theorem sdParamGood_true00 : ∀ t, Sorted3 t →
    triDet (sdWardRows true) t ≠ 0 →
    goodB (sdWardRows true) (fun x => (sdParamBase + sdWardAdd 0 1 + sdWardAdd 0 1) x * 3) 13 t
      (sdParamDecode (sdParamAlloc_true00 t)) = true := by decide +kernel

private def sdParamAlloc_true01 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![90000, 600, 40500, 6, 204, 3]
  | (0, 1, 4) => ![90000, 600, 40500, 204, 6, 3]
  | (0, 1, 5) => ![90000, 600, 40500, 204, 6, 3]
  | (0, 2, 3) => ![90000, 40200, 900, 6, 6, 201]
  | (0, 2, 4) => ![90000, 40200, 900, 204, 6, 3]
  | (0, 2, 5) => ![90000, 40200, 900, 204, 6, 3]
  | (0, 3, 4) => ![90000, 600, 40104, 600, 6, 3]
  | (0, 3, 5) => ![90000, 40200, 504, 600, 6, 3]
  | (1, 2, 3) => ![70200, 60000, 900, 6, 6, 201]
  | (1, 2, 4) => ![70200, 60000, 900, 6, 6, 201]
  | (1, 2, 5) => ![70200, 60000, 900, 204, 6, 3]
  | (1, 3, 5) => ![70101, 60000, 9, 600, 600, 3]
  | (1, 4, 5) => ![108, 60000, 70002, 600, 600, 3]
  | (2, 3, 4) => ![40401, 6, 90000, 600, 6, 300]
  | (2, 4, 5) => ![702, 40002, 90000, 6, 600, 3]
  | (3, 4, 5) => ![702, 60000, 10008, 60000, 600, 3]
  | _ => 0

private theorem sdParamGood_true01 : ∀ t, Sorted3 t →
    triDet (sdWardRows true) t ≠ 0 →
    goodB (sdWardRows true) (fun x => (sdParamBase + sdWardAdd 0 1 + sdWardAdd 1 1) x * 3) 13 t
      (sdParamDecode (sdParamAlloc_true01 t)) = true := by decide +kernel

private def sdParamAlloc_true02 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![90000, 600, 40500, 6, 201, 6]
  | (0, 1, 4) => ![90000, 600, 40500, 204, 3, 6]
  | (0, 1, 5) => ![90000, 600, 40500, 204, 3, 6]
  | (0, 2, 3) => ![90000, 40200, 900, 6, 3, 204]
  | (0, 2, 4) => ![90000, 40200, 900, 204, 3, 6]
  | (0, 2, 5) => ![90000, 40200, 900, 204, 3, 6]
  | (0, 3, 4) => ![90000, 600, 40104, 600, 3, 6]
  | (0, 3, 5) => ![90000, 40200, 504, 600, 3, 6]
  | (1, 2, 3) => ![70200, 60000, 900, 6, 3, 204]
  | (1, 2, 4) => ![70200, 60000, 900, 6, 3, 204]
  | (1, 2, 5) => ![70200, 60000, 900, 204, 3, 6]
  | (1, 3, 5) => ![70200, 60000, 207, 600, 300, 6]
  | (1, 4, 5) => ![405, 60000, 70002, 600, 300, 6]
  | (2, 3, 4) => ![40104, 6, 90000, 600, 3, 600]
  | (2, 4, 5) => ![900, 40101, 90000, 6, 300, 6]
  | (3, 4, 5) => ![900, 50100, 20007, 60000, 300, 6]
  | _ => 0

private theorem sdParamGood_true02 : ∀ t, Sorted3 t →
    triDet (sdWardRows true) t ≠ 0 →
    goodB (sdWardRows true) (fun x => (sdParamBase + sdWardAdd 0 1 + sdWardAdd 2 1) x * 3) 13 t
      (sdParamDecode (sdParamAlloc_true02 t)) = true := by decide +kernel

private def sdParamAlloc_true11 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![90000, 600, 40500, 3, 207, 3]
  | (0, 1, 4) => ![90000, 600, 40500, 201, 9, 3]
  | (0, 1, 5) => ![90000, 600, 40500, 201, 9, 3]
  | (0, 2, 3) => ![90000, 40200, 900, 3, 9, 201]
  | (0, 2, 4) => ![90000, 40200, 900, 201, 9, 3]
  | (0, 2, 5) => ![90000, 40200, 900, 201, 9, 3]
  | (0, 3, 4) => ![90000, 600, 40401, 300, 9, 3]
  | (0, 3, 5) => ![90000, 40200, 801, 300, 9, 3]
  | (1, 2, 3) => ![70200, 60000, 900, 3, 9, 201]
  | (1, 2, 4) => ![70200, 60000, 900, 3, 9, 201]
  | (1, 2, 5) => ![70200, 60000, 900, 201, 9, 3]
  | (1, 3, 5) => ![70101, 60000, 9, 300, 900, 3]
  | (1, 4, 5) => ![108, 60000, 70002, 300, 900, 3]
  | (2, 3, 4) => ![40500, 204, 90000, 300, 9, 300]
  | (2, 4, 5) => ![405, 40002, 90000, 3, 900, 3]
  | (3, 4, 5) => ![405, 60000, 40005, 30000, 900, 3]
  | _ => 0

private theorem sdParamGood_true11 : ∀ t, Sorted3 t →
    triDet (sdWardRows true) t ≠ 0 →
    goodB (sdWardRows true) (fun x => (sdParamBase + sdWardAdd 1 1 + sdWardAdd 1 1) x * 3) 13 t
      (sdParamDecode (sdParamAlloc_true11 t)) = true := by decide +kernel

private def sdParamAlloc_true12 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![90000, 600, 40500, 3, 204, 6]
  | (0, 1, 4) => ![90000, 600, 40500, 201, 6, 6]
  | (0, 1, 5) => ![90000, 600, 40500, 201, 6, 6]
  | (0, 2, 3) => ![90000, 40200, 900, 3, 6, 204]
  | (0, 2, 4) => ![90000, 40200, 900, 201, 6, 6]
  | (0, 2, 5) => ![90000, 40200, 900, 201, 6, 6]
  | (0, 3, 4) => ![90000, 600, 40401, 300, 6, 6]
  | (0, 3, 5) => ![90000, 40200, 801, 300, 6, 6]
  | (1, 2, 3) => ![70200, 60000, 900, 3, 6, 204]
  | (1, 2, 4) => ![70200, 60000, 900, 3, 6, 204]
  | (1, 2, 5) => ![70200, 60000, 900, 201, 6, 6]
  | (1, 3, 5) => ![70200, 60000, 207, 300, 600, 6]
  | (1, 4, 5) => ![405, 60000, 70002, 300, 600, 6]
  | (2, 3, 4) => ![40401, 6, 90000, 300, 6, 600]
  | (2, 4, 5) => ![702, 40002, 90000, 3, 600, 6]
  | (3, 4, 5) => ![702, 60000, 40005, 30000, 600, 6]
  | _ => 0

private theorem sdParamGood_true12 : ∀ t, Sorted3 t →
    triDet (sdWardRows true) t ≠ 0 →
    goodB (sdWardRows true) (fun x => (sdParamBase + sdWardAdd 1 1 + sdWardAdd 2 1) x * 3) 13 t
      (sdParamDecode (sdParamAlloc_true12 t)) = true := by decide +kernel

private def sdParamAlloc_true22 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![90000, 600, 40500, 3, 201, 9]
  | (0, 1, 4) => ![90000, 600, 40500, 201, 3, 9]
  | (0, 1, 5) => ![90000, 600, 40500, 201, 3, 9]
  | (0, 2, 3) => ![90000, 40200, 900, 3, 3, 207]
  | (0, 2, 4) => ![90000, 40200, 900, 201, 3, 9]
  | (0, 2, 5) => ![90000, 40200, 900, 201, 3, 9]
  | (0, 3, 4) => ![90000, 600, 40401, 300, 3, 9]
  | (0, 3, 5) => ![90000, 40200, 801, 300, 3, 9]
  | (1, 2, 3) => ![70200, 60000, 900, 3, 3, 207]
  | (1, 2, 4) => ![70200, 60000, 900, 3, 3, 207]
  | (1, 2, 5) => ![70200, 60000, 900, 201, 3, 9]
  | (1, 3, 5) => ![70200, 60000, 504, 300, 300, 9]
  | (1, 4, 5) => ![702, 60000, 70002, 300, 300, 9]
  | (2, 3, 4) => ![40104, 6, 90000, 300, 3, 900]
  | (2, 4, 5) => ![900, 40101, 90000, 3, 300, 9]
  | (3, 4, 5) => ![900, 50100, 50004, 30000, 300, 9]
  | _ => 0

private theorem sdParamGood_true22 : ∀ t, Sorted3 t →
    triDet (sdWardRows true) t ≠ 0 →
    goodB (sdWardRows true) (fun x => (sdParamBase + sdWardAdd 2 1 + sdWardAdd 2 1) x * 3) 13 t
      (sdParamDecode (sdParamAlloc_true22 t)) = true := by decide +kernel

private theorem sdParamUnimodular_true : ∀ t, Sorted3 t →
    triDet (sdWardRows true) t ≠ 0 →
    |triDet (sdWardRows true) t| = 1 := by decide +kernel

private theorem sdParamBasis_true (j d : Fin 3) :
    BasisCrit (sdWardRows true)
      (fun x => (sdParamBase + sdWardAdd j 1 + sdWardAdd d 1) x * 3) 13 := by
  refine ⟨⟨(0, 1, 3), by decide +kernel⟩, fun t hs ht =>
    ⟨sdParamUnimodular_true t hs ht, ?_⟩⟩
  fin_cases j <;> fin_cases d
  · exact (⟨_, goodB_sound (sdParamGood_true00 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows true)
        (fun x => (sdParamBase + sdWardAdd 0 1 + sdWardAdd 0 1) x * 3) 13 t c)
  · exact (⟨_, goodB_sound (sdParamGood_true01 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows true)
        (fun x => (sdParamBase + sdWardAdd 0 1 + sdWardAdd 1 1) x * 3) 13 t c)
  · exact (⟨_, goodB_sound (sdParamGood_true02 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows true)
        (fun x => (sdParamBase + sdWardAdd 0 1 + sdWardAdd 2 1) x * 3) 13 t c)
  · change ∃ c, GoodAlloc _
      (fun x => (sdParamBase + sdWardAdd 1 1 + sdWardAdd 0 1) x * 3) 13 t c
    rw [sd_paramExponent_swap 1 0]
    exact (⟨_, goodB_sound (sdParamGood_true01 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows true)
        (fun x => (sdParamBase + sdWardAdd 0 1 + sdWardAdd 1 1) x * 3) 13 t c)
  · exact (⟨_, goodB_sound (sdParamGood_true11 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows true)
        (fun x => (sdParamBase + sdWardAdd 1 1 + sdWardAdd 1 1) x * 3) 13 t c)
  · exact (⟨_, goodB_sound (sdParamGood_true12 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows true)
        (fun x => (sdParamBase + sdWardAdd 1 1 + sdWardAdd 2 1) x * 3) 13 t c)
  · change ∃ c, GoodAlloc _
      (fun x => (sdParamBase + sdWardAdd 2 1 + sdWardAdd 0 1) x * 3) 13 t c
    rw [sd_paramExponent_swap 2 0]
    exact (⟨_, goodB_sound (sdParamGood_true02 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows true)
        (fun x => (sdParamBase + sdWardAdd 0 1 + sdWardAdd 2 1) x * 3) 13 t c)
  · change ∃ c, GoodAlloc _
      (fun x => (sdParamBase + sdWardAdd 2 1 + sdWardAdd 1 1) x * 3) 13 t c
    rw [sd_paramExponent_swap 2 1]
    exact (⟨_, goodB_sound (sdParamGood_true12 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows true)
        (fun x => (sdParamBase + sdWardAdd 1 1 + sdWardAdd 2 1) x * 3) 13 t c)
  · exact (⟨_, goodB_sound (sdParamGood_true22 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows true)
        (fun x => (sdParamBase + sdWardAdd 2 1 + sdWardAdd 2 1) x * 3) 13 t c)

/-- The derivative insertion gives strictly more than four radial powers in each basis direction. -/
theorem sd_paramBasis_derivative (o : Bool) (g j : Fin 3) :
    BasisCrit (sdWardRows o) (fun x => (sdParamBase + sdWardAdd g 1 + sdWardAdd j 1) x * 3) 13 := by
  cases o
  · exact sdParamBasis_false g j
  · exact sdParamBasis_true g j

end QED.ChainProof.SetDWard

end
