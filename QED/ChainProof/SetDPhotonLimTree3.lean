/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimRayData

/-! # The soft-sector certificate on simplex patch 3 -/

public section

namespace QED.ChainProof.SetDWard

private def sdSoftTree3 : Bool → SdPhotonSector 8 SdSoftLeafData
  | false => .split [5, 6, 7] fun
      | 5 => .split [1, 2, 4, 7] fun
        | 1 => .leaf (14, 32, [21, 11, 9, 0, 5, 4, 2, 1])
        | 2 => .leaf (22, 58, [21, 10, 11, 0, 5, 4, 2, 1])
        | 4 => .leaf (27, 72, [21, 10, 9, 0, 11, 4, 2, 1])
        | 7 => .split [1, 2, 4, 5] fun
          | 1 => .leaf (14, 32, [21, 13, 9, 0, 5, 4, 2, 11])
          | 2 => .leaf (22, 58, [21, 10, 13, 0, 5, 4, 2, 11])
          | 4 => .leaf (27, 72, [21, 10, 9, 0, 13, 4, 2, 11])
          | 5 => .leaf (30, 75, [21, 10, 9, 0, 5, 13, 2, 11])
          | _ => .leaf (0, 0, [])
        | _ => .leaf (0, 0, [])
      | 6 => .split [1, 2, 4, 7] fun
        | 1 => .leaf (15, 33, [21, 11, 9, 0, 5, 3, 4, 1])
        | 2 => .leaf (23, 59, [21, 10, 11, 0, 5, 3, 4, 1])
        | 4 => .leaf (28, 73, [21, 10, 9, 0, 11, 3, 4, 1])
        | 7 => .split [1, 2, 4, 6] fun
          | 1 => .leaf (15, 33, [21, 13, 9, 0, 5, 3, 4, 11])
          | 2 => .leaf (23, 59, [21, 10, 13, 0, 5, 3, 4, 11])
          | 4 => .leaf (28, 73, [21, 10, 9, 0, 13, 3, 4, 11])
          | 6 => .leaf (31, 76, [21, 10, 9, 0, 5, 3, 13, 11])
          | _ => .leaf (0, 0, [])
        | _ => .leaf (0, 0, [])
      | 7 => .split [1, 2, 4, 7] fun
        | 1 => .leaf (16, 34, [21, 13, 9, 0, 5, 3, 2, 4])
        | 2 => .leaf (24, 60, [21, 10, 13, 0, 5, 3, 2, 4])
        | 4 => .leaf (29, 74, [21, 10, 9, 0, 13, 3, 2, 4])
        | 7 => .split [1, 2, 4, 5, 6] fun
          | 1 => .leaf (16, 34, [21, 12, 9, 0, 5, 3, 2, 13])
          | 2 => .leaf (24, 60, [21, 10, 12, 0, 5, 3, 2, 13])
          | 4 => .leaf (29, 74, [21, 10, 9, 0, 12, 3, 2, 13])
          | 5 => .leaf (30, 75, [21, 10, 9, 0, 5, 12, 2, 13])
          | 6 => .leaf (31, 76, [21, 10, 9, 0, 5, 3, 12, 13])
          | _ => .leaf (0, 0, [])
        | _ => .leaf (0, 0, [])
      | _ => .leaf (0, 0, [])
  | true => .split [5, 6, 7] fun
      | 5 => .split [1, 2, 4, 5] fun
        | 1 => .leaf (14, 32, [21, 13, 9, 0, 5, 4, 2, 1])
        | 2 => .leaf (22, 58, [21, 10, 13, 0, 5, 4, 2, 1])
        | 4 => .leaf (27, 72, [21, 10, 9, 0, 13, 4, 2, 1])
        | 5 => .split [1, 2, 4, 6, 7] fun
          | 1 => .leaf (14, 32, [21, 11, 9, 0, 5, 13, 2, 1])
          | 2 => .leaf (22, 58, [21, 10, 11, 0, 5, 13, 2, 1])
          | 4 => .leaf (27, 72, [21, 10, 9, 0, 11, 13, 2, 1])
          | 6 => .leaf (30, 75, [21, 10, 9, 0, 5, 13, 11, 1])
          | 7 => .leaf (31, 76, [21, 10, 9, 0, 5, 13, 2, 11])
          | _ => .leaf (0, 0, [])
        | _ => .leaf (0, 0, [])
      | 6 => .split [1, 2, 4, 5] fun
        | 1 => .leaf (15, 33, [21, 12, 9, 0, 5, 3, 4, 1])
        | 2 => .leaf (23, 59, [21, 10, 12, 0, 5, 3, 4, 1])
        | 4 => .leaf (28, 73, [21, 10, 9, 0, 12, 3, 4, 1])
        | 5 => .split [1, 2, 4, 6] fun
          | 1 => .leaf (15, 33, [21, 13, 9, 0, 5, 12, 4, 1])
          | 2 => .leaf (23, 59, [21, 10, 13, 0, 5, 12, 4, 1])
          | 4 => .leaf (28, 73, [21, 10, 9, 0, 13, 12, 4, 1])
          | 6 => .leaf (30, 75, [21, 10, 9, 0, 5, 12, 13, 1])
          | _ => .leaf (0, 0, [])
        | _ => .leaf (0, 0, [])
      | 7 => .split [1, 2, 4, 5] fun
        | 1 => .leaf (16, 34, [21, 12, 9, 0, 5, 3, 2, 4])
        | 2 => .leaf (24, 60, [21, 10, 12, 0, 5, 3, 2, 4])
        | 4 => .leaf (29, 74, [21, 10, 9, 0, 12, 3, 2, 4])
        | 5 => .split [1, 2, 4, 7] fun
          | 1 => .leaf (16, 34, [21, 13, 9, 0, 5, 12, 2, 4])
          | 2 => .leaf (24, 60, [21, 10, 13, 0, 5, 12, 2, 4])
          | 4 => .leaf (29, 74, [21, 10, 9, 0, 13, 12, 2, 4])
          | 7 => .leaf (31, 76, [21, 10, 9, 0, 5, 12, 2, 13])
          | _ => .leaf (0, 0, [])
        | _ => .leaf (0, 0, [])
      | _ => .leaf (0, 0, [])

/-- The checker verifies the minimizing monomials on this patch. -/
theorem sd_softTreeCheck3 (o : Bool) :
    ∃ tr : SdPhotonSector 8 SdSoftLeafData,
      tr.check (sdSoftLeafCheck o (sdCertifiedSoftRay o)) (sdSoftInitialRays 3) = true := by
  refine ⟨sdSoftTree3 o, ?_⟩
  cases o <;> decide +kernel

end QED.ChainProof.SetDWard

end
