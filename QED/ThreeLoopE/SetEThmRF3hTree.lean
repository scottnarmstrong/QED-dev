/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRSound
public import QED.ThreeLoopE.SetEThmRF3hChk
public meta import QED.ThreeLoopE.SetEThmRF3hSrc
import Mathlib.Tactic.Eval

/-!
# The bound for the data of f3h: the parts of the tree and their joining
-/

public section

namespace QED.ThreeLoopE.SetEF3h.R

open ThmR

/-- A part of the tree gives the bound on its region. -/
theorem cut {p : List (List ℤ)} {T : Tree} {C : List Cone} (hC : C.all (data.coneOK ray) = true)
    (hT : treeOK 6 vs (C.map Cone.rs) p T = true) : Bd data 6 1 8 6 240 p :=
  part wf rayF (fun r hr => by
    have h := all_split 0 28 V0 (all_split 28 1 V1 (all_split 29 32 V2 (all_split 61 5 V3 V4)))
    have := List.all_eq_true.1 h r hr
    simp only [chk, Bool.or_eq_true] at this
    exact this.imp_right fun h => ⟨_, h⟩) ray_v (by simp) (by simp) marg len hC hT

theorem t0 : Bd data 6 1 8 6 240 (eval% (cutD 0).1) := cut (T := eval% (cutD 0).2.1)
  (C := eval% (cutD 0).2.2) (by decide +kernel) (by decide +kernel)

theorem t1 : Bd data 6 1 8 6 240 (eval% (cutD 1).1) := cut (T := eval% (cutD 1).2.1)
  (C := eval% (cutD 1).2.2) (by decide +kernel) (by decide +kernel)

theorem t2 : Bd data 6 1 8 6 240 (eval% (cutD 2).1) := cut (T := eval% (cutD 2).2.1)
  (C := eval% (cutD 2).2.2) (by decide +kernel) (by decide +kernel)

theorem t3 : Bd data 6 1 8 6 240 (eval% (cutD 3).1) := cut (T := eval% (cutD 3).2.1)
  (C := eval% (cutD 3).2.2) (by decide +kernel) (by decide +kernel)

theorem t4 : Bd data 6 1 8 6 240 (eval% (cutD 4).1) := cut (T := eval% (cutD 4).2.1)
  (C := eval% (cutD 4).2.2) (by decide +kernel) (by decide +kernel)

theorem t5 : Bd data 6 1 8 6 240 (eval% (cutD 5).1) := cut (T := eval% (cutD 5).2.1)
  (C := eval% (cutD 5).2.2) (by decide +kernel) (by decide +kernel)

theorem t6 : Bd data 6 1 8 6 240 (eval% (cutD 6).1) := cut (T := eval% (cutD 6).2.1)
  (C := eval% (cutD 6).2.2) (by decide +kernel) (by decide +kernel)

/-- **The bound for the data of f3h**, for `‖d - 4‖ ≤ 1 / 8` and all positive parameters. -/
theorem data_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℂ, ‖d - 4‖ ≤ ((1 : ℕ) / (8 : ℕ) : ℝ) → ∀ α : Fin 6 → ℝ,
    (∀ i, 0 < α i) → ‖data.dens d α‖ ≤ K * SetEPC.pMaj ((6 : ℕ) / (240 : ℕ)) α :=
  Bd.all (.node _ (.node _ t0 t1) (.node _ (.node _ t2 (.node _ t3 t4)) (.node _ t5 t6)))

end QED.ThreeLoopE.SetEF3h.R
