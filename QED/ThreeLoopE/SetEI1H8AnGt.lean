/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H8An
public import QED.ThreeLoopE.SetEI1H8ValueGt

/-!
# Analyticity of the two sides of `H8.ValueGt`

* `anSep_wb2Gt`: the table `i1WB2Gt` is analytic in `s` and in `g`.
* `anSep_inGt`: so is the sum over the inputs of the units `unitsGt`, for analytic letters `c` and
  kernels that belong to the letters of `WB1`.
-/

public section

open QED.Polylog

namespace QED.ThreeLoopE.H8

theorem letOk_WB2SGt : LetOk i1WB2SGt := by
  intro g hg a
  match a with
  | 0 => exact ⟨le_rfl, anLetter_zero⟩
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | n + 8 =>
    simp only [i1WB2SGt]
    exact ⟨by positivity, .inr ⟨by fun_prop (disch := positivity), by positivity⟩⟩

theorem letOk_BSGt : LetOk i1BSGt := by
  intro g hg a
  match a with
  | 0 => exact ⟨le_rfl, anLetter_zero⟩
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | n + 8 =>
    simp only [i1BSGt]
    exact ⟨by positivity, .inr ⟨by fun_prop (disch := positivity), by positivity⟩⟩

theorem wb2GGt_nonneg (a : ℕ) : 0 ≤ i1WB2GGt a := by
  match a with
  | 0 | 1 | n + 2 => simp [i1WB2GGt]

/-- **The table `i1WB2Gt` is analytic in each variable.** -/
theorem anSep_wb2Gt : AnSep i1WB2Gt := by
  have h (T : List I1TabTerm) := anSep_tabSum letOk_WB2SGt wb2GGt_nonneg T
  unfold i1WB2Gt
  refine ((((AnSep.add ?_ ?_).add ?_).add ?_).add ?_).add ?_ <;>
    refine AnSep.mul ?_ (h _) <;> anSep_ratio

theorem preOk_unitsGt : PreOk unitsGt := by
  simp only [PreOk, unitsGt, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold preGt1; anSep_ratio
  · unfold preGt3; anSep_ratio
  · unfold preGt4; anSep_ratio
  · unfold preGt5; anSep_ratio
  · unfold preGt7; anSep_ratio

theorem usOk_unitsGt : usOk ((List.range 9).map kerGt) unitsGt := by
  simp only [usOk, unitsGt, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  and_intros <;> decide +kernel

/-- **The sum over the inputs is analytic in each variable**, chart `gt`. -/
theorem anSep_inGt {c : ℕ → ℝ → ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    (hc : ∀ s > 0, ∀ g > 0, ∀ i, AnLetter (c i · g) s ∧ AnLetter (c i s) g) (hK : KerSGt K) :
    AnSep fun s g => inVal i1BUSgt.b1 unitsGt (fun n => c n s g) (kWord (K g) s) s g :=
  anSep_inVal preOk_unitsGt hc letOk_BSGt (fun _ hg => kerGt_zero hg) hK usOk_unitsGt

end QED.ThreeLoopE.H8

end
