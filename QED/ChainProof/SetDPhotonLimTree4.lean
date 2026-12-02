/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimRayData

/-! # The soft-sector certificate on simplex patch 4 -/

public section

namespace QED.ChainProof.SetDWard

private def sdSoftTree4 : Bool → SdPhotonSector 8 SdSoftLeafData
  | false => .split [5, 6, 7] fun
      | 5 => .split [0, 1, 3, 6] fun
        | 0 => .leaf (6, 12, [25, 10, 9, 6, 0, 4, 2, 1])
        | 1 => .leaf (17, 44, [21, 25, 9, 6, 0, 4, 2, 1])
        | 3 => .leaf (27, 77, [21, 10, 9, 25, 0, 4, 2, 1])
        | 6 => .split [0, 1, 3, 5] fun
          | 0 => .leaf (6, 12, [27, 10, 9, 6, 0, 4, 25, 1])
          | 1 => .leaf (17, 44, [21, 27, 9, 6, 0, 4, 25, 1])
          | 3 => .leaf (27, 77, [21, 10, 9, 27, 0, 4, 25, 1])
          | 5 => .leaf (32, 91, [21, 10, 9, 6, 0, 27, 25, 1])
          | _ => .leaf (0, 0, [])
        | _ => .leaf (0, 0, [])
      | 6 => .split [0, 1, 3, 6] fun
        | 0 => .leaf (7, 13, [27, 10, 9, 6, 0, 3, 4, 1])
        | 1 => .leaf (18, 45, [21, 27, 9, 6, 0, 3, 4, 1])
        | 3 => .leaf (28, 78, [21, 10, 9, 27, 0, 3, 4, 1])
        | 6 => .split [0, 1, 3, 5, 7] fun
          | 0 => .leaf (7, 13, [26, 10, 9, 6, 0, 3, 27, 1])
          | 1 => .leaf (18, 45, [21, 26, 9, 6, 0, 3, 27, 1])
          | 3 => .leaf (28, 78, [21, 10, 9, 26, 0, 3, 27, 1])
          | 5 => .leaf (32, 91, [21, 10, 9, 6, 0, 26, 27, 1])
          | 7 => .leaf (33, 92, [21, 10, 9, 6, 0, 3, 27, 26])
          | _ => .leaf (0, 0, [])
        | _ => .leaf (0, 0, [])
      | 7 => .split [0, 1, 3, 6] fun
        | 0 => .leaf (8, 14, [25, 10, 9, 6, 0, 3, 2, 4])
        | 1 => .leaf (19, 46, [21, 25, 9, 6, 0, 3, 2, 4])
        | 3 => .leaf (29, 79, [21, 10, 9, 25, 0, 3, 2, 4])
        | 6 => .split [0, 1, 3, 7] fun
          | 0 => .leaf (8, 14, [27, 10, 9, 6, 0, 3, 25, 4])
          | 1 => .leaf (19, 46, [21, 27, 9, 6, 0, 3, 25, 4])
          | 3 => .leaf (29, 79, [21, 10, 9, 27, 0, 3, 25, 4])
          | 7 => .leaf (33, 92, [21, 10, 9, 6, 0, 3, 25, 27])
          | _ => .leaf (0, 0, [])
        | _ => .leaf (0, 0, [])
      | _ => .leaf (0, 0, [])
  | true => .split [5, 6, 7] fun
      | 5 => .split [0, 1, 3, 6] fun
        | 0 => .leaf (6, 12, [25, 10, 9, 6, 0, 4, 2, 1])
        | 1 => .leaf (17, 44, [21, 25, 9, 6, 0, 4, 2, 1])
        | 3 => .leaf (27, 77, [21, 10, 9, 25, 0, 4, 2, 1])
        | 6 => .split [0, 1, 3, 5] fun
          | 0 => .leaf (6, 12, [27, 10, 9, 6, 0, 4, 25, 1])
          | 1 => .leaf (17, 44, [21, 27, 9, 6, 0, 4, 25, 1])
          | 3 => .leaf (27, 77, [21, 10, 9, 27, 0, 4, 25, 1])
          | 5 => .leaf (32, 91, [21, 10, 9, 6, 0, 27, 25, 1])
          | _ => .leaf (0, 0, [])
        | _ => .leaf (0, 0, [])
      | 6 => .split [0, 1, 3, 6] fun
        | 0 => .leaf (7, 13, [27, 10, 9, 6, 0, 3, 4, 1])
        | 1 => .leaf (18, 45, [21, 27, 9, 6, 0, 3, 4, 1])
        | 3 => .leaf (28, 78, [21, 10, 9, 27, 0, 3, 4, 1])
        | 6 => .split [0, 1, 3, 5, 7] fun
          | 0 => .leaf (7, 13, [26, 10, 9, 6, 0, 3, 27, 1])
          | 1 => .leaf (18, 45, [21, 26, 9, 6, 0, 3, 27, 1])
          | 3 => .leaf (28, 78, [21, 10, 9, 26, 0, 3, 27, 1])
          | 5 => .leaf (32, 91, [21, 10, 9, 6, 0, 26, 27, 1])
          | 7 => .leaf (33, 92, [21, 10, 9, 6, 0, 3, 27, 26])
          | _ => .leaf (0, 0, [])
        | _ => .leaf (0, 0, [])
      | 7 => .split [0, 1, 3, 6] fun
        | 0 => .leaf (8, 14, [25, 10, 9, 6, 0, 3, 2, 4])
        | 1 => .leaf (19, 46, [21, 25, 9, 6, 0, 3, 2, 4])
        | 3 => .leaf (29, 79, [21, 10, 9, 25, 0, 3, 2, 4])
        | 6 => .split [0, 1, 3, 7] fun
          | 0 => .leaf (8, 14, [27, 10, 9, 6, 0, 3, 25, 4])
          | 1 => .leaf (19, 46, [21, 27, 9, 6, 0, 3, 25, 4])
          | 3 => .leaf (29, 79, [21, 10, 9, 27, 0, 3, 25, 4])
          | 7 => .leaf (33, 92, [21, 10, 9, 6, 0, 3, 25, 27])
          | _ => .leaf (0, 0, [])
        | _ => .leaf (0, 0, [])
      | _ => .leaf (0, 0, [])

/-- The checker verifies the minimizing monomials on this patch. -/
theorem sd_softTreeCheck4 (o : Bool) :
    ∃ tr : SdPhotonSector 8 SdSoftLeafData,
      tr.check (sdSoftLeafCheck o (sdCertifiedSoftRay o)) (sdSoftInitialRays 4) = true := by
  refine ⟨sdSoftTree4 o, ?_⟩
  cases o <;> decide +kernel

end QED.ChainProof.SetDWard

end
