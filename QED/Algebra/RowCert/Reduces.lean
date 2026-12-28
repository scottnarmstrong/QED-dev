/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Used
public import Mathlib.Basic.Complex.Basic

/-!
# What a certificate proves, without its rows and states

`Reduces P S l m` says that the blocks `l i` with `i < m` add up to `y^E` times one combination of
values with polynomial coefficients, for all complex values for which the relations of the system
`S` hold. The labels of this combination are accepted as seeds by `S`, or they are labels of the
blocks (`RemS`). Neither the rows nor the states of a certificate occur in the statement, so it can
be the conclusion of every form of the check.

* `Checks.reduces`: a certificate by rows proves it.
-/

@[expose] public section

namespace QED.Algebra.RowCert

variable {P : Box} {S : Sys} {l : ℕ → List (ℕ × Side)} {m n : ℕ} {r : ℕ → List (List Row)}
  {s : ℕ → R}

/-- The labels which can be in the remainder: the seeds which a relation of the system accepts and
where it has a coefficient that contains `y`, and the labels of the blocks. -/
def RemS (S : Sys) (l : ℕ → List (ℕ × Side)) (m : ℕ) (L : ℕ) : Prop :=
  (∃ o, S.ok o L = true ∧ (S.T o L).HasY) ∨ ∃ i < m, ∃ b ∈ l i, ∃ u ∈ b.2, u.1 = L

theorem Rem.remS {L : ℕ} (h : Rem S l m r L) : RemS S l m L :=
  h.imp (fun ⟨o, _, h1, h2⟩ => ⟨o, h1, h2⟩) id

/-- **The blocks are reduced to zero modulo `y^E`**, with one remainder for all values. -/
def Reduces (P : Box) (S : Sys) (l : ℕ → List (ℕ × Side)) (m : ℕ) : Prop :=
  ∀ G : ℕ → Prop, S.FitsAt P G → (∀ i < m, ∀ b ∈ l i, ∀ u ∈ b.2, G u.1) →
    ∃ f : ℕ →₀ Pol2, (∀ L ∈ f.support, RemS S l m L) ∧
      ∀ (I : ℕ → ℂ) (x y : ℂ), S.Sound G I x y →
        ∑ i ∈ Finset.range m, sidesVal P I x y (l i) =
          y ^ P.E * f.sum fun L p => ev x y p * I L

/-- **The blocks are reduced to zero modulo `y^E`**, and each label of the remainder satisfies `C`.
With `C = RemS S l m` this is `Reduces`. -/
def ReducesIn (P : Box) (S : Sys) (C : ℕ → Prop) (l : ℕ → List (ℕ × Side)) (m : ℕ) : Prop :=
  ∀ G : ℕ → Prop, S.FitsAt P G → (∀ i < m, ∀ b ∈ l i, ∀ u ∈ b.2, G u.1) →
    ∃ f : ℕ →₀ Pol2, (∀ L ∈ f.support, C L) ∧
      ∀ (I : ℕ → ℂ) (x y : ℂ), S.Sound G I x y →
        ∑ i ∈ Finset.range m, sidesVal P I x y (l i) =
          y ^ P.E * f.sum fun L p => ev x y p * I L

theorem ReducesIn.mono {C C' : ℕ → Prop} (h : ReducesIn P S C l m) (hC : ∀ L, C L → C' L) :
    ReducesIn P S C' l m := fun G hF hG =>
  let ⟨f, h1, h2⟩ := h G hF hG
  ⟨f, fun L hL => hC L (h1 L hL), h2⟩

theorem ReducesIn.reduces {C : ℕ → Prop} (h : ReducesIn P S C l m)
    (hC : ∀ L, C L → RemS S l m L) : Reduces P S l m := h.mono hC

/-- **A certificate by rows proves the reduction.** -/
theorem Checks.reduces (h : Checks P S l m n r s) : Reduces P S l m := by
  intro G hF hG
  obtain ⟨f, h1, h2⟩ := h.reduction_seeds hF hG
    (Ω := {w : (ℕ → ℂ) × ℂ × ℂ // S.Sound G w.1 w.2.1 w.2.2}) (I := fun w => w.1.1)
    (x := fun w => w.1.2.1) (y := fun w => w.1.2.2) fun w => w.2
  exact ⟨f, fun L hL => (h1 L hL).remS, fun I x y hS => h2 ⟨(I, x, y), hS⟩⟩

end QED.Algebra.RowCert
