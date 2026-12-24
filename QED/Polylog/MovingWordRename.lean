/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordValue

/-!
# Renaming of a sum of words

`MwordSum.ren ρ σ S` renames the letters of the words in the current variable by `ρ` and the limit
letters in the atoms by `σ`. The value does not change if the values of the letters agree
(`MwordSum.value_ren`). With the comparison `MwordSum.equal` in the kernel this compares the
fibrations of a word in two tables (`MwordSum.value_of_ren`).
-/

@[expose] public section

namespace QED.Polylog.MwordSum

/-- Rename the words in the current variable by `ρ` and the atoms by `σ`; the atoms are sorted. -/
def ren (ρ σ : ℕ → ℕ) (S : MwordSum) : MwordSum :=
  S.map fun p => ((p.1.headD []).map ρ :: p.1.tail.foldr (fun a => insAtom (a.map σ)) [], p.2)

variable {ρ σ : ℕ → ℕ} {S T : MwordSum} {s : ℝ} {Λ Λ' : ℕ → ℝ} {Y Y' : List ℕ → ℝ}

theorem foldr_insAtom_prod (F : List ℕ → ℝ) (l : List (List ℕ)) :
    ((l.foldr (fun a => insAtom (a.map σ)) []).map F).prod =
      (l.map fun a => F (a.map σ)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, insAtom_prod, ih, List.map_cons, List.prod_cons]

/-- **The value of a renamed sum.** The hypotheses concern only the letters that occur. -/
theorem value_ren (hY : ∀ p ∈ S, Y' ((p.1.headD []).map ρ) = Y (p.1.headD []))
    (hΛ : ∀ p ∈ S, ∀ a ∈ p.1.tail, ∀ i ∈ a, Λ' (σ i) = Λ i) :
    (ren ρ σ S).value s Λ' Y' = S.value s Λ Y := by
  rw [value, value, ren, List.map_map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  simp only [Function.comp_apply, keyValue, List.headD_cons, List.tail_cons, hY p hp,
    foldr_insAtom_prod]
  congr 3
  refine List.map_congr_left fun a ha => ?_
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun i hi => hΛ p hp a ha i hi

/-- **Two sums that agree after renaming have the same value.** -/
theorem value_of_ren (h : equal (ren ρ σ S) T = true) (hY : ∀ v, Y' (v.map ρ) = Y v)
    (hΛ : ∀ i, Λ' (σ i) = Λ i) : S.value s Λ Y = T.value s Λ' Y' := by
  rw [← value_eq_of_equal h, value_ren (fun _ _ => hY _) fun _ _ _ _ i _ => hΛ i]

end QED.Polylog.MwordSum

end
