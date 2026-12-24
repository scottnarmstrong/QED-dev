/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

import QED.ThreeLoopE.SetEF3iRV0
import QED.ThreeLoopE.SetEF3iRV1
import QED.ThreeLoopE.SetEF3iRV2
import QED.ThreeLoopE.SetEF3iRV3
import QED.ThreeLoopE.SetEF3iRV4
import QED.ThreeLoopE.SetEF3iRV5
import QED.ThreeLoopE.SetEF3iRTreeChk
import QED.ThreeLoopE.SetEF3iRConeChk
public import QED.ThreeLoopE.SetEF3iRTree
import QED.ThreeLoopE.SetEThmRElabTree
public import QED.ThreeLoopE.SetEThmRSound

/-!
# The data of f3i are dominated near `d = 4`

`data_le`: for `‖d - 4‖ ≤ 1 / 8` the density of the data is bounded by a constant times the
integrable function `pMaj (3 / 136)`, by Theorem R and the kernel checks of the certificate.
-/

public section

namespace QED.ThreeLoopE.SetEF3i.R

open ThmR ThmR.El

theorem rayV_all : rays.all data.rayV = true :=
    all_app v0 <| all_app v1 <| all_app v2 <| all_app v3 <| all_app v4 <| all_app v5 <|
    all_app v6 <| all_app v7 <| all_app v8 <| all_app v9 <| all_app v10 <| all_app v11 <|
    all_app v12 <| all_app v13 <| all_app v14 <| all_app v15 <| all_app v16 <| all_app v17 <|
    all_app v18 <| all_app v19 <| all_app v20 <| all_app v21 <| all_app v22 <| all_app v23 <|
    all_app v24 <| all_app v25 <| all_app v26 <| all_app v27 <| all_app v28 <| all_app v29 <|
    all_app v30 <| all_app v31 <| all_app v32 <| all_app v33 <| all_app v34 <| all_app v35 <|
    all_app v36 <| all_app v37 <| all_app v38 <| all_app v39 <| all_app v40 <| all_app v41 <|
    all_app v42 <| all_app v43 <| all_app v44 <| all_app v45 <| all_app v46 <| all_app v47 <| rfl

/-- **The density of the data of f3i is dominated**, with one constant for all `d` near `4`. -/
theorem data_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℂ, ‖d - 4‖ ≤ 1 / 8 → ∀ α : Fin 7 → ℝ, (∀ i, 0 < α i) →
    ‖data.dens d α‖ ≤ K * SetEPC.pMaj (3 / 136) α := by
  have h := ThmR.dominated wf rayF rayV_all (by norm_num) (by norm_num) marg len cone_ok
    vs_eq (by rw [cones, cs, List.map_map]; rfl) tree_ok
  simpa only [Nat.cast_one, Nat.cast_ofNat] using h

end QED.ThreeLoopE.SetEF3i.R
