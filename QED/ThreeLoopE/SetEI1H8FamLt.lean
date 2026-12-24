/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BULtSLet
public import QED.ThreeLoopE.SetEI1BULtSFam
public import QED.ThreeLoopE.SetEI1BULtGFam
public import QED.ThreeLoopE.SetEI1H8ValueLt
import QED.Polylog.MovingWordFamilyLimits

/-!
# The families of letters for `ValueLt`

`famsLt`, `kerSLt_data`, `kerGLt_data`: the hypotheses `Fams`, `KerSLt`, `KerGLt` of `valueLt_of`
for the letters `i1BUSlt.letL` and the kernels of the two steps.
-/

public section

open Set QED.Polylog

namespace QED.ThreeLoopE.H8

theorem i1BUGlt_lead : ∀ i < i1BUGlt.tab.lead.length, (i1BUGlt.tab.leadOf i).2 ≤ 3 := by
  decide +kernel

theorem i1BUGlt_lim {l : ℕ} (h : l ≤ 3) : i1Lam l = i1BUGlt.data.Λ 1 l := by
  interval_cases l <;> simp [i1Lam, BiData.Λ, i1BUGlt.data, i1BUGlt.lims, IPoly.ev]

/-- **The families of letters, chart `lt`.** -/
theorem famsLt : Fams i1BUSlt.tab i1BUGlt.tab 1 1 i1Lam i1BUSlt.letL
    (fun n g => i1BUGlt.data.c 1 n g) (fun g => i1BUSlt.data.K g) (i1BUGlt.data.K 1) where
  fst g hg := by
    refine ⟨0, i1BUSlt.data.c' g, ?_⟩
    have h := i1BUSlt.family hg.1 hg.2 0
    rwa [show i1BUSlt.data.Λ g = fun n => i1BUGlt.data.c 1 n g from
      funext fun l => i1BUGlt.limit_eq l g] at h
  snd := ⟨0, i1BUGlt.data.c' 1, (i1BUGlt.family 0).congr_limit rfl rfl fun i _ hl =>
    i1BUGlt_lim (i1BUGlt_lead i hl)⟩

/-- **The kernels in `s`.** -/
theorem kerSLt_data : KerSLt fun g => i1BUSlt.data.K g := by
  intro g hg a t
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | n + 8 =>
    refine (BiData.K_linear (by rfl) (by simp only [IPoly.ev]; push_cast; positivity) t).trans ?_
    simp only [IPoly.ev, i1BSLt]
    push_cast
    congr 2
    field_simp
    try ring

/-- **The kernels in `g`.** -/
theorem kerGLt_data : KerGLt (i1BUGlt.data.K 1) := by
  intro a t
  match a with
  | 0 | 1 | n + 2 =>
    refine (BiData.K_linear (by rfl) (by simp [IPoly.ev]) t).trans ?_
    simp [IPoly.ev, i1WB2GLt]

end QED.ThreeLoopE.H8

end
