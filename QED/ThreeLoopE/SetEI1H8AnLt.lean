/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H8An
public import QED.ThreeLoopE.SetEI1H8ValueLt

/-!
# Analyticity in each variable, chart `lt`

* `anSep_wb2Lt`: the table `i1WB2Lt` is analytic in `s` and in `g` separately on the quadrant.
* `anSep_inLt`: so is the sum over the inputs of the units, if the letters of the first step are
  analytic letters in each variable and the kernels belong to the letters of `WB1` (`KerSLt`).
-/

@[expose] public section

open QED.Polylog QED.Polylog.MwordPacked

namespace QED.ThreeLoopE.H8

/-! ### The letters -/

/-- The letters in `s` of `WB2`. -/
theorem letOk_wb2SLt : LetOk i1WB2SLt := by
  intro g hg a
  match a with
  | 0 => exact ⟨le_rfl, .inl (.of_forall fun _ => rfl)⟩
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | n + 8 =>
    refine ⟨le_of_lt ?_, .inr ⟨?_, ?_⟩⟩ <;> simp only [i1WB2SLt] <;>
      first | positivity | fun_prop (disch := positivity)

/-- The letters in `s` of `WB1`. -/
theorem letOk_bSLt : LetOk i1BSLt := by
  intro g hg a
  match a with
  | 0 => exact ⟨le_rfl, .inl (.of_forall fun _ => rfl)⟩
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | n + 8 =>
    refine ⟨le_of_lt ?_, .inr ⟨?_, ?_⟩⟩ <;> simp only [i1BSLt] <;>
      first | positivity | fun_prop (disch := positivity)

theorem wb2GLt_nonneg (a : ℕ) : 0 ≤ i1WB2GLt a := by
  match a with
  | 0 => exact le_rfl
  | 1 | n + 2 => simp only [i1WB2GLt]; norm_num

/-! ### The table -/

/-- **The table `WB2` in the chart `lt` is analytic in each variable.** -/
theorem anSep_wb2Lt : AnSep i1WB2Lt := by
  have h := anSep_tabSum letOk_wb2SLt wb2GLt_nonneg
  unfold i1WB2Lt
  refine ((((AnSep.mul ?_ (h _)).add (.mul ?_ (h _))).add (.mul ?_ (h _))).add
    (.mul ?_ (h _))).add (.mul ?_ (h _))
  all_goals anSep_ratio

/-! ### The inputs -/

/-- The prefactors are analytic in each variable. -/
theorem preOk_unitsLt : PreOk unitsLt := by
  simp only [PreOk, unitsLt, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold preLt1; anSep_ratio
  · unfold preLt2; anSep_ratio
  · unfold preLt3; anSep_ratio
  · unfold preLt4; anSep_ratio
  · unfold preLt5; anSep_ratio

/-- The words of the inputs have only kernels of the letters of `WB1`. -/
theorem usOk_unitsLt : usOk ((List.range 9).map kerLt) unitsLt := by
  simp only [usOk, unitsLt, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> decide +kernel

/-- **The sum over the inputs in the chart `lt` is analytic in each variable.** -/
theorem anSep_inLt {c : ℕ → ℝ → ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ} (hK : KerSLt K)
    (hc : ∀ s > 0, ∀ g > 0, ∀ n, AnLetter (c n · g) s ∧ AnLetter (c n s) g) :
    AnSep fun s g => inVal i1BUSlt.b1 unitsLt (fun n => c n s g) (kWord (K g) s) s g :=
  anSep_inVal preOk_unitsLt hc letOk_bSLt (fun _ hg => kerLt_zero hg) hK usOk_unitsLt

end QED.ThreeLoopE.H8

end
