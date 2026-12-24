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
public import QED.ThreeLoopE.SetEThmRSound

/-!
# The bound for the data of f3g by Theorem R

`ray_ok`: (V) holds on all 196 rays. `data_le`: the density of the data is dominated by an
integrable function, uniformly for `‖d - 4‖ ≤ 1 / 8`.
-/

public section

namespace QED.ThreeLoopE.SetEF3g.R

open ThmR ThmR.Fast

/-- **(V) on all rays.** -/
theorem ray_ok : rays.all data.rayV = true := by
  have h : rays.all (rayVF data) = true := by
    change (rays.all (rayVF data)) = true
    unfold rays
    simp only [List.all_append, List.all_nil, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11,
      v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29,
      v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, Bool.and_self]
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
