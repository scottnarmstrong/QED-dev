/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetALinkIntVRot

/-!
# Power counting of the anchored Ward terms

The row classes of the exterior factors are the two independent photon momenta and their sum.
The remaining classes are the three slots of the anchored triangle. A box duplicates a slot
and its derivative improves at least one of the slots by one power. The Ward remainder improves
the doubled slot by at least two more powers. The triangle with two mass subtractions improves
by at least four powers.
-/

public section

namespace QED.ChainProof.SetDNest

open QED.ChainProof.SetALinkV

/-- The six affine row classes. The orientation determines which independent photon leaves the
first gap. -/
@[expose] def sdWardRows (orientation : Bool) : Fin 6 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 1],
    (if orientation then ![0, -1, 1] else ![-1, 0, 1]), ![-1, -1, 1]]

/-- Base exponents of the exterior lines and the triangle. -/
@[expose] def sdWardBase : Fin 6 → ℕ := ![5, 4, 5, 1, 1, 1]

/-- Add one or more units to a triangle slot in the merged count. -/
@[expose] def sdWardAdd (j : Fin 3) (amount : ℕ) (c : Fin 6) : ℕ :=
  if c.val = 3 + j.val then amount else 0

-- Decimal digits give the allocation to the three basis positions.
private def sdWardDecode (code : Fin 6 → ℕ) (x : Fin 6) (p : Fin 3) : ℕ :=
  code x / (10 ^ (2 - p.val)) % 10

private def sdWardAlloc_false00 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![500, 40, 410, 3, 1, 1]
  | (0, 1, 4) => ![500, 40, 410, 3, 1, 1]
  | (0, 1, 5) => ![500, 40, 410, 3, 1, 1]
  | (0, 2, 3) => ![500, 400, 50, 3, 1, 1]
  | (0, 2, 4) => ![500, 400, 50, 3, 1, 1]
  | (0, 2, 5) => ![500, 400, 50, 3, 1, 1]
  | (0, 3, 5) => ![500, 400, 14, 30, 10, 1]
  | (0, 4, 5) => ![500, 13, 401, 30, 10, 1]
  | (1, 2, 3) => ![500, 400, 50, 3, 1, 1]
  | (1, 2, 4) => ![500, 400, 50, 3, 1, 1]
  | (1, 2, 5) => ![500, 400, 50, 3, 1, 1]
  | (1, 3, 4) => ![23, 400, 500, 30, 1, 1]
  | (1, 3, 5) => ![500, 400, 23, 30, 1, 1]
  | (2, 3, 4) => ![23, 301, 500, 30, 1, 100]
  | (2, 4, 5) => ![410, 31, 500, 3, 10, 1]
  | (3, 4, 5) => ![500, 40, 104, 300, 10, 1]
  | _ => 0

private theorem sdWardGood_false00 : ∀ t, Sorted3 t →
    triDet (sdWardRows false) t ≠ 0 →
    goodB (sdWardRows false) (sdWardBase + sdWardAdd 0 1 + sdWardAdd 0 1) 5 t
      (sdWardDecode (sdWardAlloc_false00 t)) = true := by decide +kernel

private def sdWardAlloc_false01 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![500, 40, 410, 2, 2, 1]
  | (0, 1, 4) => ![500, 40, 410, 2, 2, 1]
  | (0, 1, 5) => ![500, 40, 410, 2, 2, 1]
  | (0, 2, 3) => ![500, 400, 50, 2, 2, 1]
  | (0, 2, 4) => ![500, 400, 50, 2, 2, 1]
  | (0, 2, 5) => ![500, 400, 50, 2, 2, 1]
  | (0, 3, 5) => ![500, 400, 14, 20, 20, 1]
  | (0, 4, 5) => ![500, 13, 401, 20, 20, 1]
  | (1, 2, 3) => ![500, 400, 50, 2, 2, 1]
  | (1, 2, 4) => ![500, 400, 50, 2, 2, 1]
  | (1, 2, 5) => ![500, 400, 50, 2, 2, 1]
  | (1, 3, 4) => ![32, 400, 500, 20, 2, 1]
  | (1, 3, 5) => ![500, 400, 32, 20, 2, 1]
  | (2, 3, 4) => ![32, 301, 500, 20, 2, 100]
  | (2, 4, 5) => ![410, 22, 500, 2, 20, 1]
  | (3, 4, 5) => ![500, 31, 203, 200, 20, 1]
  | _ => 0

private theorem sdWardGood_false01 : ∀ t, Sorted3 t →
    triDet (sdWardRows false) t ≠ 0 →
    goodB (sdWardRows false) (sdWardBase + sdWardAdd 0 1 + sdWardAdd 1 1) 5 t
      (sdWardDecode (sdWardAlloc_false01 t)) = true := by decide +kernel

private def sdWardAlloc_false02 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![500, 40, 410, 2, 1, 2]
  | (0, 1, 4) => ![500, 40, 410, 2, 1, 2]
  | (0, 1, 5) => ![500, 40, 410, 2, 1, 2]
  | (0, 2, 3) => ![500, 400, 50, 2, 1, 2]
  | (0, 2, 4) => ![500, 400, 50, 2, 1, 2]
  | (0, 2, 5) => ![500, 400, 50, 2, 1, 2]
  | (0, 3, 5) => ![500, 400, 23, 20, 10, 2]
  | (0, 4, 5) => ![500, 22, 401, 20, 10, 2]
  | (1, 2, 3) => ![500, 400, 50, 2, 1, 2]
  | (1, 2, 4) => ![500, 400, 50, 2, 1, 2]
  | (1, 2, 5) => ![500, 400, 50, 2, 1, 2]
  | (1, 3, 4) => ![32, 400, 500, 20, 1, 2]
  | (1, 3, 5) => ![500, 400, 32, 20, 1, 2]
  | (2, 3, 4) => ![32, 202, 500, 20, 1, 200]
  | (2, 4, 5) => ![410, 31, 500, 2, 10, 2]
  | (3, 4, 5) => ![500, 40, 203, 200, 10, 2]
  | _ => 0

private theorem sdWardGood_false02 : ∀ t, Sorted3 t →
    triDet (sdWardRows false) t ≠ 0 →
    goodB (sdWardRows false) (sdWardBase + sdWardAdd 0 1 + sdWardAdd 2 1) 5 t
      (sdWardDecode (sdWardAlloc_false02 t)) = true := by decide +kernel

private def sdWardAlloc_false11 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![500, 40, 410, 1, 3, 1]
  | (0, 1, 4) => ![500, 40, 410, 1, 3, 1]
  | (0, 1, 5) => ![500, 40, 410, 1, 3, 1]
  | (0, 2, 3) => ![500, 400, 50, 1, 3, 1]
  | (0, 2, 4) => ![500, 400, 50, 1, 3, 1]
  | (0, 2, 5) => ![500, 400, 50, 1, 3, 1]
  | (0, 3, 5) => ![500, 400, 14, 10, 30, 1]
  | (0, 4, 5) => ![500, 13, 401, 10, 30, 1]
  | (1, 2, 3) => ![500, 400, 50, 1, 3, 1]
  | (1, 2, 4) => ![500, 400, 50, 1, 3, 1]
  | (1, 2, 5) => ![500, 400, 50, 1, 3, 1]
  | (1, 3, 4) => ![41, 400, 500, 10, 3, 1]
  | (1, 3, 5) => ![500, 400, 41, 10, 3, 1]
  | (2, 3, 4) => ![41, 301, 500, 10, 3, 100]
  | (2, 4, 5) => ![410, 13, 500, 1, 30, 1]
  | (3, 4, 5) => ![500, 22, 302, 100, 30, 1]
  | _ => 0

private theorem sdWardGood_false11 : ∀ t, Sorted3 t →
    triDet (sdWardRows false) t ≠ 0 →
    goodB (sdWardRows false) (sdWardBase + sdWardAdd 1 1 + sdWardAdd 1 1) 5 t
      (sdWardDecode (sdWardAlloc_false11 t)) = true := by decide +kernel

private def sdWardAlloc_false12 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![500, 40, 410, 1, 2, 2]
  | (0, 1, 4) => ![500, 40, 410, 1, 2, 2]
  | (0, 1, 5) => ![500, 40, 410, 1, 2, 2]
  | (0, 2, 3) => ![500, 400, 50, 1, 2, 2]
  | (0, 2, 4) => ![500, 400, 50, 1, 2, 2]
  | (0, 2, 5) => ![500, 400, 50, 1, 2, 2]
  | (0, 3, 5) => ![500, 400, 23, 10, 20, 2]
  | (0, 4, 5) => ![500, 22, 401, 10, 20, 2]
  | (1, 2, 3) => ![500, 400, 50, 1, 2, 2]
  | (1, 2, 4) => ![500, 400, 50, 1, 2, 2]
  | (1, 2, 5) => ![500, 400, 50, 1, 2, 2]
  | (1, 3, 4) => ![41, 400, 500, 10, 2, 2]
  | (1, 3, 5) => ![500, 400, 41, 10, 2, 2]
  | (2, 3, 4) => ![41, 202, 500, 10, 2, 200]
  | (2, 4, 5) => ![410, 22, 500, 1, 20, 2]
  | (3, 4, 5) => ![500, 31, 302, 100, 20, 2]
  | _ => 0

private theorem sdWardGood_false12 : ∀ t, Sorted3 t →
    triDet (sdWardRows false) t ≠ 0 →
    goodB (sdWardRows false) (sdWardBase + sdWardAdd 1 1 + sdWardAdd 2 1) 5 t
      (sdWardDecode (sdWardAlloc_false12 t)) = true := by decide +kernel

private def sdWardAlloc_false22 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![500, 40, 410, 1, 1, 3]
  | (0, 1, 4) => ![500, 40, 410, 1, 1, 3]
  | (0, 1, 5) => ![500, 40, 410, 1, 1, 3]
  | (0, 2, 3) => ![500, 400, 50, 1, 1, 3]
  | (0, 2, 4) => ![500, 400, 50, 1, 1, 3]
  | (0, 2, 5) => ![500, 400, 50, 1, 1, 3]
  | (0, 3, 5) => ![500, 400, 32, 10, 10, 3]
  | (0, 4, 5) => ![500, 31, 401, 10, 10, 3]
  | (1, 2, 3) => ![500, 400, 50, 1, 1, 3]
  | (1, 2, 4) => ![500, 400, 50, 1, 1, 3]
  | (1, 2, 5) => ![500, 400, 50, 1, 1, 3]
  | (1, 3, 4) => ![41, 400, 500, 10, 1, 3]
  | (1, 3, 5) => ![500, 400, 41, 10, 1, 3]
  | (2, 3, 4) => ![41, 103, 500, 10, 1, 300]
  | (2, 4, 5) => ![410, 31, 500, 1, 10, 3]
  | (3, 4, 5) => ![500, 40, 302, 100, 10, 3]
  | _ => 0

private theorem sdWardGood_false22 : ∀ t, Sorted3 t →
    triDet (sdWardRows false) t ≠ 0 →
    goodB (sdWardRows false) (sdWardBase + sdWardAdd 2 1 + sdWardAdd 2 1) 5 t
      (sdWardDecode (sdWardAlloc_false22 t)) = true := by decide +kernel

private theorem sdWardUnimodular_false : ∀ t, Sorted3 t →
    triDet (sdWardRows false) t ≠ 0 →
    |triDet (sdWardRows false) t| = 1 := by decide +kernel

private theorem sdBasisDerivative_false (j d : Fin 3) :
    BasisCrit (sdWardRows false)
      (sdWardBase + sdWardAdd j 1 + sdWardAdd d 1) 5 := by
  refine ⟨⟨(0, 1, 3), by decide +kernel⟩, fun t hs ht =>
    ⟨sdWardUnimodular_false t hs ht, ?_⟩⟩
  fin_cases j <;> fin_cases d
  · exact (⟨_, goodB_sound (sdWardGood_false00 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows false)
        (sdWardBase + sdWardAdd 0 1 + sdWardAdd 0 1) 5 t c)
  · exact (⟨_, goodB_sound (sdWardGood_false01 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows false)
        (sdWardBase + sdWardAdd 0 1 + sdWardAdd 1 1) 5 t c)
  · exact (⟨_, goodB_sound (sdWardGood_false02 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows false)
        (sdWardBase + sdWardAdd 0 1 + sdWardAdd 2 1) 5 t c)
  · rw [add_right_comm sdWardBase]
    exact (⟨_, goodB_sound (sdWardGood_false01 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows false)
        (sdWardBase + sdWardAdd 0 1 + sdWardAdd 1 1) 5 t c)
  · exact (⟨_, goodB_sound (sdWardGood_false11 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows false)
        (sdWardBase + sdWardAdd 1 1 + sdWardAdd 1 1) 5 t c)
  · exact (⟨_, goodB_sound (sdWardGood_false12 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows false)
        (sdWardBase + sdWardAdd 1 1 + sdWardAdd 2 1) 5 t c)
  · rw [add_right_comm sdWardBase]
    exact (⟨_, goodB_sound (sdWardGood_false02 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows false)
        (sdWardBase + sdWardAdd 0 1 + sdWardAdd 2 1) 5 t c)
  · rw [add_right_comm sdWardBase]
    exact (⟨_, goodB_sound (sdWardGood_false12 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows false)
        (sdWardBase + sdWardAdd 1 1 + sdWardAdd 2 1) 5 t c)
  · exact (⟨_, goodB_sound (sdWardGood_false22 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows false)
        (sdWardBase + sdWardAdd 2 1 + sdWardAdd 2 1) 5 t c)

private def sdWardAlloc_true00 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![500, 40, 410, 3, 1, 1]
  | (0, 1, 4) => ![500, 40, 410, 3, 1, 1]
  | (0, 1, 5) => ![500, 40, 410, 3, 1, 1]
  | (0, 2, 3) => ![500, 400, 50, 3, 1, 1]
  | (0, 2, 4) => ![500, 400, 50, 3, 1, 1]
  | (0, 2, 5) => ![500, 400, 50, 3, 1, 1]
  | (0, 3, 4) => ![500, 22, 401, 30, 1, 1]
  | (0, 3, 5) => ![500, 400, 23, 30, 1, 1]
  | (1, 2, 3) => ![500, 400, 50, 3, 1, 1]
  | (1, 2, 4) => ![500, 400, 50, 3, 1, 1]
  | (1, 2, 5) => ![500, 400, 50, 3, 1, 1]
  | (1, 3, 5) => ![500, 400, 14, 30, 10, 1]
  | (1, 4, 5) => ![14, 400, 500, 30, 10, 1]
  | (2, 3, 4) => ![320, 4, 500, 30, 1, 100]
  | (2, 4, 5) => ![41, 400, 500, 3, 10, 1]
  | (3, 4, 5) => ![41, 400, 203, 300, 10, 1]
  | _ => 0

private theorem sdWardGood_true00 : ∀ t, Sorted3 t →
    triDet (sdWardRows true) t ≠ 0 →
    goodB (sdWardRows true) (sdWardBase + sdWardAdd 0 1 + sdWardAdd 0 1) 5 t
      (sdWardDecode (sdWardAlloc_true00 t)) = true := by decide +kernel

private def sdWardAlloc_true01 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![500, 40, 410, 2, 2, 1]
  | (0, 1, 4) => ![500, 40, 410, 2, 2, 1]
  | (0, 1, 5) => ![500, 40, 410, 2, 2, 1]
  | (0, 2, 3) => ![500, 400, 50, 2, 2, 1]
  | (0, 2, 4) => ![500, 400, 50, 2, 2, 1]
  | (0, 2, 5) => ![500, 400, 50, 2, 2, 1]
  | (0, 3, 4) => ![500, 31, 401, 20, 2, 1]
  | (0, 3, 5) => ![500, 400, 32, 20, 2, 1]
  | (1, 2, 3) => ![500, 400, 50, 2, 2, 1]
  | (1, 2, 4) => ![500, 400, 50, 2, 2, 1]
  | (1, 2, 5) => ![500, 400, 50, 2, 2, 1]
  | (1, 3, 5) => ![500, 400, 14, 20, 20, 1]
  | (1, 4, 5) => ![14, 400, 500, 20, 20, 1]
  | (2, 3, 4) => ![320, 13, 500, 20, 2, 100]
  | (2, 4, 5) => ![32, 400, 500, 2, 20, 1]
  | (3, 4, 5) => ![32, 400, 302, 200, 20, 1]
  | _ => 0

private theorem sdWardGood_true01 : ∀ t, Sorted3 t →
    triDet (sdWardRows true) t ≠ 0 →
    goodB (sdWardRows true) (sdWardBase + sdWardAdd 0 1 + sdWardAdd 1 1) 5 t
      (sdWardDecode (sdWardAlloc_true01 t)) = true := by decide +kernel

private def sdWardAlloc_true02 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![500, 40, 410, 2, 1, 2]
  | (0, 1, 4) => ![500, 40, 410, 2, 1, 2]
  | (0, 1, 5) => ![500, 40, 410, 2, 1, 2]
  | (0, 2, 3) => ![500, 400, 50, 2, 1, 2]
  | (0, 2, 4) => ![500, 400, 50, 2, 1, 2]
  | (0, 2, 5) => ![500, 400, 50, 2, 1, 2]
  | (0, 3, 4) => ![500, 31, 401, 20, 1, 2]
  | (0, 3, 5) => ![500, 400, 32, 20, 1, 2]
  | (1, 2, 3) => ![500, 400, 50, 2, 1, 2]
  | (1, 2, 4) => ![500, 400, 50, 2, 1, 2]
  | (1, 2, 5) => ![500, 400, 50, 2, 1, 2]
  | (1, 3, 5) => ![500, 400, 23, 20, 10, 2]
  | (1, 4, 5) => ![23, 400, 500, 20, 10, 2]
  | (2, 3, 4) => ![230, 4, 500, 20, 1, 200]
  | (2, 4, 5) => ![41, 400, 500, 2, 10, 2]
  | (3, 4, 5) => ![41, 400, 302, 200, 10, 2]
  | _ => 0

private theorem sdWardGood_true02 : ∀ t, Sorted3 t →
    triDet (sdWardRows true) t ≠ 0 →
    goodB (sdWardRows true) (sdWardBase + sdWardAdd 0 1 + sdWardAdd 2 1) 5 t
      (sdWardDecode (sdWardAlloc_true02 t)) = true := by decide +kernel

private def sdWardAlloc_true11 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![500, 40, 410, 1, 3, 1]
  | (0, 1, 4) => ![500, 40, 410, 1, 3, 1]
  | (0, 1, 5) => ![500, 40, 410, 1, 3, 1]
  | (0, 2, 3) => ![500, 400, 50, 1, 3, 1]
  | (0, 2, 4) => ![500, 400, 50, 1, 3, 1]
  | (0, 2, 5) => ![500, 400, 50, 1, 3, 1]
  | (0, 3, 4) => ![500, 40, 401, 10, 3, 1]
  | (0, 3, 5) => ![500, 400, 41, 10, 3, 1]
  | (1, 2, 3) => ![500, 400, 50, 1, 3, 1]
  | (1, 2, 4) => ![500, 400, 50, 1, 3, 1]
  | (1, 2, 5) => ![500, 400, 50, 1, 3, 1]
  | (1, 3, 5) => ![500, 400, 14, 10, 30, 1]
  | (1, 4, 5) => ![14, 400, 500, 10, 30, 1]
  | (2, 3, 4) => ![320, 22, 500, 10, 3, 100]
  | (2, 4, 5) => ![23, 400, 500, 1, 30, 1]
  | (3, 4, 5) => ![23, 400, 401, 100, 30, 1]
  | _ => 0

private theorem sdWardGood_true11 : ∀ t, Sorted3 t →
    triDet (sdWardRows true) t ≠ 0 →
    goodB (sdWardRows true) (sdWardBase + sdWardAdd 1 1 + sdWardAdd 1 1) 5 t
      (sdWardDecode (sdWardAlloc_true11 t)) = true := by decide +kernel

private def sdWardAlloc_true12 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![500, 40, 410, 1, 2, 2]
  | (0, 1, 4) => ![500, 40, 410, 1, 2, 2]
  | (0, 1, 5) => ![500, 40, 410, 1, 2, 2]
  | (0, 2, 3) => ![500, 400, 50, 1, 2, 2]
  | (0, 2, 4) => ![500, 400, 50, 1, 2, 2]
  | (0, 2, 5) => ![500, 400, 50, 1, 2, 2]
  | (0, 3, 4) => ![500, 40, 401, 10, 2, 2]
  | (0, 3, 5) => ![500, 400, 41, 10, 2, 2]
  | (1, 2, 3) => ![500, 400, 50, 1, 2, 2]
  | (1, 2, 4) => ![500, 400, 50, 1, 2, 2]
  | (1, 2, 5) => ![500, 400, 50, 1, 2, 2]
  | (1, 3, 5) => ![500, 400, 23, 10, 20, 2]
  | (1, 4, 5) => ![23, 400, 500, 10, 20, 2]
  | (2, 3, 4) => ![230, 13, 500, 10, 2, 200]
  | (2, 4, 5) => ![32, 400, 500, 1, 20, 2]
  | (3, 4, 5) => ![32, 400, 401, 100, 20, 2]
  | _ => 0

private theorem sdWardGood_true12 : ∀ t, Sorted3 t →
    triDet (sdWardRows true) t ≠ 0 →
    goodB (sdWardRows true) (sdWardBase + sdWardAdd 1 1 + sdWardAdd 2 1) 5 t
      (sdWardDecode (sdWardAlloc_true12 t)) = true := by decide +kernel

private def sdWardAlloc_true22 : Tri 6 → Fin 6 → ℕ
  | (0, 1, 3) => ![500, 40, 410, 1, 1, 3]
  | (0, 1, 4) => ![500, 40, 410, 1, 1, 3]
  | (0, 1, 5) => ![500, 40, 410, 1, 1, 3]
  | (0, 2, 3) => ![500, 400, 50, 1, 1, 3]
  | (0, 2, 4) => ![500, 400, 50, 1, 1, 3]
  | (0, 2, 5) => ![500, 400, 50, 1, 1, 3]
  | (0, 3, 4) => ![500, 40, 401, 10, 1, 3]
  | (0, 3, 5) => ![500, 400, 41, 10, 1, 3]
  | (1, 2, 3) => ![500, 400, 50, 1, 1, 3]
  | (1, 2, 4) => ![500, 400, 50, 1, 1, 3]
  | (1, 2, 5) => ![500, 400, 50, 1, 1, 3]
  | (1, 3, 5) => ![500, 400, 32, 10, 10, 3]
  | (1, 4, 5) => ![32, 400, 500, 10, 10, 3]
  | (2, 3, 4) => ![140, 4, 500, 10, 1, 300]
  | (2, 4, 5) => ![41, 400, 500, 1, 10, 3]
  | (3, 4, 5) => ![41, 400, 401, 100, 10, 3]
  | _ => 0

private theorem sdWardGood_true22 : ∀ t, Sorted3 t →
    triDet (sdWardRows true) t ≠ 0 →
    goodB (sdWardRows true) (sdWardBase + sdWardAdd 2 1 + sdWardAdd 2 1) 5 t
      (sdWardDecode (sdWardAlloc_true22 t)) = true := by decide +kernel

private theorem sdWardUnimodular_true : ∀ t, Sorted3 t →
    triDet (sdWardRows true) t ≠ 0 →
    |triDet (sdWardRows true) t| = 1 := by decide +kernel

private theorem sdBasisDerivative_true (j d : Fin 3) :
    BasisCrit (sdWardRows true)
      (sdWardBase + sdWardAdd j 1 + sdWardAdd d 1) 5 := by
  refine ⟨⟨(0, 1, 3), by decide +kernel⟩, fun t hs ht =>
    ⟨sdWardUnimodular_true t hs ht, ?_⟩⟩
  fin_cases j <;> fin_cases d
  · exact (⟨_, goodB_sound (sdWardGood_true00 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows true)
        (sdWardBase + sdWardAdd 0 1 + sdWardAdd 0 1) 5 t c)
  · exact (⟨_, goodB_sound (sdWardGood_true01 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows true)
        (sdWardBase + sdWardAdd 0 1 + sdWardAdd 1 1) 5 t c)
  · exact (⟨_, goodB_sound (sdWardGood_true02 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows true)
        (sdWardBase + sdWardAdd 0 1 + sdWardAdd 2 1) 5 t c)
  · rw [add_right_comm sdWardBase]
    exact (⟨_, goodB_sound (sdWardGood_true01 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows true)
        (sdWardBase + sdWardAdd 0 1 + sdWardAdd 1 1) 5 t c)
  · exact (⟨_, goodB_sound (sdWardGood_true11 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows true)
        (sdWardBase + sdWardAdd 1 1 + sdWardAdd 1 1) 5 t c)
  · exact (⟨_, goodB_sound (sdWardGood_true12 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows true)
        (sdWardBase + sdWardAdd 1 1 + sdWardAdd 2 1) 5 t c)
  · rw [add_right_comm sdWardBase]
    exact (⟨_, goodB_sound (sdWardGood_true02 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows true)
        (sdWardBase + sdWardAdd 0 1 + sdWardAdd 2 1) 5 t c)
  · rw [add_right_comm sdWardBase]
    exact (⟨_, goodB_sound (sdWardGood_true12 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows true)
        (sdWardBase + sdWardAdd 1 1 + sdWardAdd 2 1) 5 t c)
  · exact (⟨_, goodB_sound (sdWardGood_true22 t hs ht)⟩ :
      ∃ c, GoodAlloc (sdWardRows true)
        (sdWardBase + sdWardAdd 2 1 + sdWardAdd 2 1) 5 t c)

/-- Each differentiated box passes the basis criterion at threshold five. -/
theorem sd_basis_derivative (orientation : Bool) (gap differentiated : Fin 3) :
    BasisCrit (sdWardRows orientation)
      (sdWardBase + sdWardAdd gap 1 + sdWardAdd differentiated 1) 5 := by
  cases orientation
  · exact sdBasisDerivative_false gap differentiated
  · exact sdBasisDerivative_true gap differentiated

/-- The Ward remainder passes the basis criterion even before differentiating it. -/
theorem sd_basis_remainder (orientation : Bool) (gap : Fin 3) :
    BasisCrit (sdWardRows orientation) (sdWardBase + sdWardAdd gap 3) 5 := by
  refine (sd_basis_derivative orientation gap gap).mono_e fun c => ?_
  simp only [Pi.add_apply, sdWardAdd]
  split_ifs <;> omega

/-- A triangle term with both mass subtractions on one slot passes the basis criterion. -/
theorem sd_basis_triangle_double (orientation : Bool) (j : Fin 3) :
    BasisCrit (sdWardRows orientation) (sdWardBase + sdWardAdd j 4) 5 := by
  refine (sd_basis_remainder orientation j).mono_e fun c => ?_
  simp only [Pi.add_apply, sdWardAdd]
  split_ifs <;> omega

/-- A triangle term with its two mass subtractions on distinct slots passes the basis criterion. -/
theorem sd_basis_triangle_split (orientation : Bool) (j d : Fin 3) :
    BasisCrit (sdWardRows orientation) (sdWardBase + sdWardAdd j 2 + sdWardAdd d 2) 5 := by
  have h := sd_basis_derivative orientation j d
  refine h.mono_e fun c => ?_
  simp only [Pi.add_apply, sdWardAdd]
  split_ifs <;> omega

end QED.ChainProof.SetDNest

end
