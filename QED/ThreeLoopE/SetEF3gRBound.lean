/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3gRV0
public import QED.ThreeLoopE.SetEF3gRV1
public import QED.ThreeLoopE.SetEF3gRV2
public import QED.ThreeLoopE.SetEF3gRV3
public import QED.ThreeLoopE.SetEF3gRV4
public import QED.ThreeLoopE.SetEF3gRTreeChk
public import QED.ThreeLoopE.SetEF3gRConeChk
import QED.ThreeLoopE.SetEThmRElabTree
public import QED.ThreeLoopE.SetEThmRSound

/-!
# The bound for the data of f3g by Theorem R

`ray_ok`: (V) holds on all 196 rays. `data_le`: the density of the data is dominated by an
integrable function, uniformly for `‖d - 4‖ ≤ 1 / 8`.
-/

public section

namespace QED.ThreeLoopE.SetEF3g.R

open ThmR ThmR.El ThmR.Fast

/-- **(V) on all rays.** -/
theorem ray_ok : rays.all data.rayV = true := by
  have h : rays.all (rayVF data) = true :=
    all_app v0 <| all_app v1 <| all_app v2 <| all_app v3 <| all_app v4 <| all_app v5 <|
      all_app v6 <| all_app v7 <| all_app v8 <| all_app v9 <| all_app v10 <| all_app v11 <|
      all_app v12 <| all_app v13 <| all_app v14 <| all_app v15 <| all_app v16 <| all_app v17 <|
      all_app v18 <| all_app v19 <| all_app v20 <| all_app v21 <| all_app v22 <| all_app v23 <|
      all_app v24 <| all_app v25 <| all_app v26 <| all_app v27 <| all_app v28 <| all_app v29 <|
      all_app v30 <| all_app v31 <| all_app v32 <| all_app v33 <| all_app v34 <| all_app v35 <|
      all_app v36 <| all_app v37 <| all_app v38 <| all_app v39 <| rfl
  exact List.all_eq_true.2 fun r hr => rayV_of_rayVF (List.all_eq_true.1 h r hr)

theorem rays_v : rays.map Ray.v = vs := by decide +kernel

theorem cones_rs : cones.map Cone.rs = cs := by
  simp only [cones, cs, List.map_map]
  rfl

/-- **The bound for the data of f3g**, for `‖d - 4‖ ≤ 1 / 8` and all positive parameters. -/
theorem data_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℂ, ‖d - 4‖ ≤ ((1 : ℕ) / (8 : ℕ) : ℝ) → ∀ α : Fin 7 → ℝ,
    (∀ i, 0 < α i) → ‖data.dens d α‖ ≤ K * SetEPC.pMaj ((3 : ℕ) / (128 : ℕ)) α :=
  dominated wf rayF ray_ok (by simp) (by simp) marg len cone_ok rays_v cones_rs tree_ok

end QED.ThreeLoopE.SetEF3g.R
