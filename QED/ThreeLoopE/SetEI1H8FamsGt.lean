/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordFamilyLimits
public import QED.ThreeLoopE.SetEI1BUGtGFam
public import QED.ThreeLoopE.SetEI1BUGtSFam
public import QED.ThreeLoopE.SetEI1H8ValueGt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The families of letters of H8, chart `gt`

* `famsGt`: the letters of the two steps are families of moving letters on the box
  `(0, 1/2) × (0, 1)`.
* `kerSGt_data`, `kerGGt_data`: the kernels of these families at the letters of the tables.
-/

public section

open Set QED.Polylog

namespace QED.ThreeLoopE.H8

theorem limGt_le : ∀ i < i1BUGgt.tab.lead.length, (i1BUGgt.tab.leadOf i).2 < 4 := by
  decide +kernel

theorem limGt_eq (l : ℕ) (h : l < 4) : i1Lam l = i1BUGgt.data.Λ 1 l := by
  match l with
  | 0 | 1 | 2 | 3 => simp [i1Lam, BiData.Λ, i1BUGgt.data, i1BUGgt.lims, IPoly.ev]

/-- **The families of letters, chart `gt`.** -/
theorem famsGt : Fams i1BUSgt.tab i1BUGgt.tab (1 / 2) 1 i1Lam i1BUSgt.letL
    (fun n g => i1BUGgt.data.c 1 n g) i1BUSgt.data.K (i1BUGgt.data.K 1) where
  fst g hg := ⟨0, i1BUSgt.data.c' g, by
    have h := i1BUSgt.family hg.1 hg.2 0
    rwa [funext fun l => i1BUGgt.limit_eq l g] at h⟩
  snd := ⟨0, i1BUGgt.data.c' 1, (i1BUGgt.family 0).congr_limit rfl rfl
    fun i _ hi => limGt_eq _ (limGt_le i hi)⟩

/-- **The kernels in `s`, chart `gt`.** -/
theorem kerSGt_data : KerSGt i1BUSgt.data.K := by
  intro g hg a t
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | n + 8 =>
    refine (BiData.K_linear rfl ?_ t).trans (congrArg (fun r => (t + r)⁻¹) ?_)
    · simp only [IPoly.ev]
      push_cast
      positivity
    · simp only [IPoly.ev, i1BSGt]
      push_cast
      field_simp
      try ring

/-- **The kernels in `g`, chart `gt`.** -/
theorem kerGGt_data : KerGGt (i1BUGgt.data.K 1) := by
  intro a t
  match a with
  | 0 | 1 | n + 2 =>
    refine (BiData.K_linear rfl ?_ t).trans (congrArg (fun r => (t + r)⁻¹) ?_)
    · norm_num [IPoly.ev]
    · norm_num [IPoly.ev, i1WB2GGt]

end QED.ThreeLoopE.H8

end
