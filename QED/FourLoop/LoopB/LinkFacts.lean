/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkShell
public import QED.DimReg.GaussLines
public import QED.DimReg.DimLimit
public import QED.DimReg.PathGram

/-!
# Group IV(b): facts on the lines

* `onShellX`, `lineX`, `symmX`: the twelve lines and the three numerators as a `GaussForm`;
* `powers_off`, `exists_base`: the powers of a product are zero at the numerators, and the lines
  with positive power contain a base;
* `isTerm_sub`, `isTerm_mass`: the products of the integrand.
-/

@[expose] public section

open MeasureTheory Set Matrix
open QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace QED.DimReg.LineCone

namespace QED.FourLoop.LoopB.Link

variable {E : Fin 3} {w : Fin 27} {n : Fin 15 → ℕ} {s : List (Factor Mom)}

/-- The vectors of the twelve lines. -/
def vecX (E : Fin 3) (i : Fin 12) : Fin 5 → ℝ := ((secX E).var i).vec 4

theorem onShellX (E : Fin 3) (M : ℝ) : OnShell (vecX E) fun i => (formX E M).m (linesX i) :=
  match E with
  | 0 => shellX0.shell.onShell (sq_nonneg M)
  | 1 => shellX1.shell.onShell (sq_nonneg M)
  | 2 => shellX2.shell.onShell (sq_nonneg M)

theorem lineX (E : Fin 3) (M : ℝ) (i : Fin 12) :
    (formX E M).B (linesX i) = vecMulVec (vecX E i) (vecX E i) :=
  match E with
  | 0 => shellX0.shell.form_eq i
  | 1 => shellX1.shell.form_eq i
  | 2 => shellX2.shell.form_eq i

theorem symmX (E : Fin 3) (M : ℝ) (h : Fin 15) : ((formX E M).B h).IsSymm :=
  (secX E).form_symm 4 (M ^ 2) h

/-- The powers are zero at the three numerators. -/
theorem powers_off (h : IsTerm E w n s) : ∀ a ∉ range linesX, n a = 0 := by
  have key : ∀ a : Fin 15, a ∉ range linesX → 12 ≤ a.val := by
    intro a ha
    by_contra h1
    exact ha ⟨⟨a, by omega⟩, rfl⟩
  have hl : ∀ (E : Fin 3) (a : ℕ), 12 ≤ a → ∀ i, lineNo E i ≠ a := by
    intro E a ha i
    have : lineNo E i ≤ 10 := by revert E i; decide
    omega
  intro a ha
  have h1 := key a ha
  rcases h with ⟨p, -, -, rfl⟩ | ⟨rfl, p, -, -, rfl⟩
  · simp [powersX, loopPower, hl E a h1, show ¬ a.val < 6 by omega, show a.val ≠ 11 by omega]
  · simp [powersMassX, loopPower, hl 0 a h1, show ¬ a.val < 6 by omega, show a.val ≠ 11 by omega,
      show a.val ≠ 3 by omega]

/-- The products of the subtracted loop. -/
theorem isTerm_sub {p : Place} (hp : p ∈ places) {t : ℤ × List (Factor Mom)}
    (ht : t ∈ subWords E w p) : IsTerm E w (powersX E t.2) t.2 :=
  .inl ⟨p, hp, List.mem_map_of_mem ht, rfl⟩

/-- The loop with a mass insertion. -/
theorem isTerm_mass {p : MassPlace} (hp : p ∈ massPlaces) :
    IsTerm 0 w (powersMassX (massWord w p)) (massWord w p) := .inr ⟨rfl, p, hp, rfl, rfl⟩

end QED.FourLoop.LoopB.Link

end
