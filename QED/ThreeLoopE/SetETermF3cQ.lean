/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETermF3cP
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The subtraction term `Q` of f3c as a term of `ThmR.Data`

`f3cQd` is the mirror image of the data `f3c` under the reflection `cSwap` of the electron line. The
polynomials, the atoms and the term `f3cP` keep their numbers. `f3cQ_letter`: the letter is
`4 * cTermSharpQ`.
-/

@[expose] public section

namespace QED.ThreeLoopE.TermEq

open SetEF3c ThmR

/-- The mirror image of a monomial. -/
def mirM : List ℕ → List ℕ
  | [a, b, c, d, e, f, g, h] => [c, b, a, h, g, f, e, d]
  | m => m

/-- The mirror image of a polynomial. -/
def mirP (p : ThmR.Poly) : ThmR.Poly := p.map fun m => (mirM m.1, m.2)

/-- **The mirror image of the data `f3c`.** Its atoms are those of `f3c` for the block `Q`: `2 c₂₂`,
`2 c₂₃`, `2 c₃₃` with `k₂, k₁` in place of `k₂, k₃`, and the mean of the outer block `{2, 7}`. -/
def f3cQd : ThmR.Data :=
  ⟨f3c.P.map mirP, f3c.atoms.map fun a => (mirP a.1, a.2), f3c.nu, []⟩

theorem ev_mirP {p : ThmR.Poly} (hp : ∀ m ∈ p, m.1.length = 8) (α : Fin 8 → ℝ) :
    ev (mirP p) (ThmR.ext α) = ev p (ThmR.ext (cSwap α)) := by
  rw [ev, ev, mirP, List.map_map]
  refine congrArg _ (List.map_congr_left fun m hm => ?_)
  have h := hp m hm
  obtain ⟨m, z⟩ := m
  match m, h with
  | [a, b, c, d, e, f, g, h], _ =>
    simp [mirM, evM, ThmR.ext, cSwap]
    exact Or.inl (by ring)

theorem f3cQd_p (k : ℕ) (α : Fin 8 → ℝ) :
    ev (f3cQd.p k) (ThmR.ext α) = ev (f3c.p k) (ThmR.ext (cSwap α)) := by
  by_cases hk : k < 6
  · have h : f3cQd.p k = mirP (f3c.p k) := by interval_cases k <;> rfl
    rw [h]
    exact ev_mirP ((by decide : ∀ k < 6, ∀ m ∈ f3c.p k, m.1.length = 8) k hk) α
  · have h1 : f3c.p k = [] := List.getD_eq_default _ _ (not_lt.1 hk)
    have h2 : f3cQd.p k = [] := List.getD_eq_default _ _ (not_lt.1 hk)
    rw [h1, h2]; rfl

theorem f3cQd_at (a : ℕ) (α : Fin 8 → ℝ) : (f3cQd.at a).2 = (f3c.at a).2 ∧
    ev (f3cQd.at a).1 (ThmR.ext α) = ev (f3c.at a).1 (ThmR.ext (cSwap α)) := by
  by_cases ha : a < 4
  · have h : f3cQd.at a = (mirP (f3c.at a).1, (f3c.at a).2) := by interval_cases a <;> rfl
    rw [h]
    exact ⟨rfl, ev_mirP ((by decide : ∀ a < 4, ∀ m ∈ (f3c.at a).1, m.1.length = 8) a ha) α⟩
  · have h1 : f3c.at a = ([], 0) := List.getD_eq_default _ _ (not_lt.1 ha)
    have h2 : f3cQd.at a = ([], 0) := List.getD_eq_default _ _ (not_lt.1 ha)
    rw [h1, h2]; exact ⟨rfl, rfl⟩

/-- The letters of the mirror image are those of `f3c` at the reflected point. -/
theorem f3cQd_letter (X : ThmR.Term) (d : ℂ) (α : Fin 8 → ℝ) :
    f3cQd.letter X d α = f3c.letter X d (cSwap α) := by
  have hn : (∏ i : Fin 8, (α i : ℂ) ^ (f3cQd.nu.getD i 0 - 1)) =
      ∏ i : Fin 8, (cSwap α i : ℂ) ^ (f3c.nu.getD i 0 - 1) := by
    simp [f3cQd, f3c, cSwap, Fin.prod_univ_succ]; ring
  have hA (m) : f3cQd.evA m (ThmR.ext α) = f3c.evA m (ThmR.ext (cSwap α)) := by
    simp only [Data.evA, f3cQd_p, (f3cQd_at _ α).1, (f3cQd_at _ α).2]
  rw [Data.letter, Data.letter, hn, Data.tval, Data.tval]
  simp only [hA, f3cQd_p]

/-- **The term `Q` of f3c**: its letter is four times the landed subtraction term. -/
theorem f3cQ_letter (d : ℂ) {α : Fin 8 → ℝ} (h : ∀ i, 0 < α i) :
    f3cQd.letter f3cP d α = 4 * cTermSharpQ d α := by
  rw [f3cQd_letter, f3cP_letter d (cSwap_pos h), cTermSharpQ]

end QED.ThreeLoopE.TermEq
