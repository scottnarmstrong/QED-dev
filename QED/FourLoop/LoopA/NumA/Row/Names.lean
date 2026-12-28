/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.NumA.Row.MatrixOk
public import QED.FourLoop.LoopA.NumA.Row.Total
public import QED.FourLoop.LoopA.NumA.Row.Res00
public import QED.FourLoop.LoopA.NumA.Row.Res01
public import QED.FourLoop.LoopA.NumA.Row.Res02
public import QED.FourLoop.LoopA.NumA.Row.Res03
public import QED.FourLoop.LoopA.NumA.Row.Res04
public import QED.FourLoop.LoopA.NumA.Row.Res05
public import QED.FourLoop.LoopA.NumA.Row.Res06
public import QED.FourLoop.LoopA.NumA.Row.Res07
public import QED.FourLoop.LoopA.NumA.Row.Res08
public import QED.FourLoop.LoopA.NumA.Row.Res09

/-!
# The row and its checks
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.LoopB.Passage

noncomputable section

/-- The row. -/
abbrev W : RowData (Ord fun _ : Fin N => 0) := stored.row N

theorem W_mono : ∀ k < W.K, W.p k < W.p (k + 1) := Stored.ends_mono pts_ok

theorem incr_sys : incrs stored.sys = true := by
  have h := incr_ok
  rwa [withCols_eq] at h

theorem eqLead_ne (i : Fin N) (x : ℝ) (h : 0 < x) (hb : x ∉ Stored.badSet badList) :
    evp (eqLead stored.sys i) x ≠ 0 :=
  leadTests_sound lead_ok i x h hb

theorem testSing01 :
    Packed.SingTest Sing01.full N stored.sys (Packed.rows 275 3 rowsOfSing01) := by
  have h := Sing01.test
  rw [show Sing01.sys = stored.sys from congrArg (cols 1) colsSing01] at h
  exact h

theorem joint1 : W.JointOk (eqE stored.sys) (eqM stored.sys) 1 :=
  Stored.joint_sing (D := stored) (R := 1) (R' := 1) incr_sys eqLead_ne testSing01 rfl sum_ok
    W_mono (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) res1 res2 rfl rfl
    (by have h := headSing01L; rwa [headCode_eq] at h)
    (by have h := headSing01R; rwa [headCode_eq] at h) sing1_err

theorem testSing03 :
    Packed.SingTest Sing03.full N stored.sys (Packed.rows 449 11 rowsOfSing03) := by
  have h := Sing03.test
  rw [show Sing03.sys = stored.sys from congrArg (cols 1) colsSing03] at h
  exact h

theorem joint3 : W.JointOk (eqE stored.sys) (eqM stored.sys) 3 :=
  Stored.joint_sing (D := stored) (R := 1) (R' := 1) incr_sys eqLead_ne testSing03 rfl sum_ok
    W_mono (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) res3 res4 rfl rfl
    (by have h := headSing03L; rwa [headCode_eq] at h)
    (by have h := headSing03R; rwa [headCode_eq] at h) sing3_err

theorem testSing06 :
    Packed.SingTest Sing06.full N stored.sys (Packed.rows 273 4 rowsOfSing06) := by
  have h := Sing06.test
  rw [show Sing06.sys = stored.sys from congrArg (cols 1) colsSing06] at h
  exact h

theorem joint6 : W.JointOk (eqE stored.sys) (eqM stored.sys) 6 :=
  Stored.joint_sing (D := stored) (R := 7) (R' := 6) incr_sys eqLead_ne testSing06 rfl sum_ok
    W_mono (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) res6 res7 rfl rfl
    (by have h := headSing06L; rwa [headCode_eq] at h)
    (by have h := headSing06R; rwa [headCode_eq] at h) sing6_err

theorem joint0 : W.JointOk (eqE stored.sys) (eqM stored.sys) 0 :=
  Stored.joint_fin (D := stored) W_mono (by decide) joint0_test joint0_err

theorem joint2 : W.JointOk (eqE stored.sys) (eqM stored.sys) 2 :=
  Stored.joint_fin (D := stored) W_mono (by decide) joint2_test joint2_err

theorem joint4 : W.JointOk (eqE stored.sys) (eqM stored.sys) 4 :=
  Stored.joint_fin (D := stored) W_mono (by decide) joint4_test joint4_err

theorem joint5 : W.JointOk (eqE stored.sys) (eqM stored.sys) 5 :=
  Stored.joint_fin (D := stored) W_mono (by decide) joint5_test joint5_err

theorem joint7 : W.JointOk (eqE stored.sys) (eqM stored.sys) 7 :=
  Stored.joint_fin (D := stored) W_mono (by decide) joint7_test joint7_err

theorem joint8 : W.JointOk (eqE stored.sys) (eqM stored.sys) 8 :=
  Stored.joint_far (D := stored) rfl joint8_test joint8_err

/-- **The joints.** -/
theorem joints_ok : ∀ k < stored.K, W.JointOk (eqE stored.sys) (eqM stored.sys) k := by
  intro k hk
  match k, hk with
  | 0, _ => exact joint0
  | 1, _ => exact joint1
  | 2, _ => exact joint2
  | 3, _ => exact joint3
  | 4, _ => exact joint4
  | 5, _ => exact joint5
  | 6, _ => exact joint6
  | 7, _ => exact joint7
  | 8, _ => exact joint8
  | n + 9, h => exact absurd h (by change ¬ n + 9 < 9; omega)

/-- The checks of the legs at finite `T`. -/
theorem legs_res : ∀ k < stored.K, Stored.FinChecks N stored.cs (stored.leg k) := by
  intro k hk
  match k, hk with
  | 0, _ => exact res0
  | 1, _ => exact res1
  | 2, _ => exact res2
  | 3, _ => exact res3
  | 4, _ => exact res4
  | 5, _ => exact res5
  | 6, _ => exact res6
  | 7, _ => exact res7
  | 8, _ => exact res8
  | n + 9, h => exact absurd h (by change ¬ n + 9 < 9; omega)

/-- The residuals and the places of the blocks. -/
theorem legs_ok : ∀ k < stored.K, stored.legTest k = true := by
  intro k hk
  match k, hk with
  | 0, _ => exact leg0_ok
  | 1, _ => exact leg1_ok
  | 2, _ => exact leg2_ok
  | 3, _ => exact leg3_ok
  | 4, _ => exact leg4_ok
  | 5, _ => exact leg5_ok
  | 6, _ => exact leg6_ok
  | 7, _ => exact leg7_ok
  | 8, _ => exact leg8_ok
  | n + 9, h => exact absurd h (by change ¬ n + 9 < 9; omega)

/-- **All finite checks of the row.** -/
theorem checked : Checked W (eqE stored.sys) (eqM stored.sys) :=
  Stored.checked pts_ok incr_sys eqLead_ne legs_res legs_ok res9 far_ok joints_ok

/-- **The sum of the errors of the row.** -/
theorem total_le : totalLegs W ≤ radius :=
  Stored.totalLegs_le total_ok

end

end QED.FourLoop.LoopA.NumA.Row
