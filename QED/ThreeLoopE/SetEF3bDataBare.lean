/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3bDataVal
import QED.ThreeLoopE.SetEF3bDataChkB
import QED.ThreeLoopE.SetEF3bDataChkE
import Mathlib.Tactic.IntervalCases

/-!
# The first term of the data of f3b is the unsubtracted density

`bare_eq`: the first term of `SetEF3b.R.data` is `4 * bTerm .one false d α`, for every `d` and all
positive parameters.
-/

public section

namespace QED.ThreeLoopE.SetEF3b.R

open MvPolynomial SetEGauss ThmR SetEF3b

variable {α : Fin 7 → ℝ}

private theorem mn_ok : ∀ p ∈ prt, mOK us tab 4 p.1 p.2 = true := by
  simp only [prt, List.forall_mem_cons]
  exact ⟨mn_ok_0, mn_ok_1, mn_ok_2, mn_ok_3, mn_ok_4, mn_ok_5, mn_ok_6, mn_ok_7, mn_ok_8, mn_ok_9,
    mn_ok_10, mn_ok_11, mn_ok_12, mn_ok_13, mn_ok_14, mn_ok_15, mn_ok_16, mn_ok_17, mn_ok_18,
    mn_ok_19, mn_ok_20, mn_ok_21, mn_ok_22, mn_ok_23, fun _ h => by cases h⟩

private theorem ex_ok : ∀ j < 6,
    eOK (eDensS bLine bExt bA bw) bLiftSign bNuL bLabels evs intg j = true := by
  intro j hj
  interval_cases j
  exacts [ex_ok_0, ex_ok_1, ex_ok_2, ex_ok_3, ex_ok_4, ex_ok_5]

/-- **The first numerator of the data** is four times the Gaussian mean of the labels. -/
theorem num_eq (d : ℂ) (h : ∀ i, 0 < α i) :
    (n0.map fun m => evC m.1 d * data.evA m.2 (ext α)).sum =
      4 * aeval (zD d α) (gE (gShE bw (gPhi bA (gScal bLine bExt bLiftSign (gPow bNuL)
        bLabels)))) := by
  let A : ℕ → ℂ := fun a => ev (data.at a).1 (ext α) / ev (data.p (data.at a).2) (ext α)
  have hA : ∀ a t, tab.lookup a = some t → A a = t.2 * zD d α (Fin.ofNat 10 t.1) := by
    intro a t ht
    have ha : a < 9 := by
      by_contra hc
      have : ∀ p ∈ tab, a ≠ p.1 := fun p hp => by
        have : p.1 < 9 := (by decide : ∀ p ∈ tab, p.1 < 9) p hp
        omega
      rw [List.lookup_eq_none_iff.2 fun p hp => by simpa using this p hp] at ht
      cases ht
    refine (at_val h d ha).trans ?_
    interval_cases a <;> cases ht <;> rfl
  have h1 := lit_sound (eDensS_getD bLine bExt bA bw) hA (z := 4) (n := (prt.map Prod.snd).flatten)
    (R := intg) (Rs := prt) rfl (List.flatMap_def ..) deg_ok ex_ok mn_ok
  have h2 : lVal A (zD d α 9) (prt.map Prod.snd).flatten = lVal A d n0 := by
    rw [n0_eq]
    exact ((sortK_perm key 5 _).symm.map _).sum_eq
  rw [h2, ← gShE_gScal] at h1
  rw [Int.cast_ofNat] at h1
  exact h1.symm

/-- **The first term of the data of f3b is four times the unsubtracted density.** -/
theorem bare_eq (d : ℂ) (h : ∀ i, 0 < α i) :
    (∏ i : Fin 7, (α i : ℂ) ^ (data.nu.getD i 0 - 1)) * data.tval (data.tm 0) d (ext α) =
      4 * bTerm .one false d α :=
  bare_of_num d h (num_eq d h)

end QED.ThreeLoopE.SetEF3b.R
