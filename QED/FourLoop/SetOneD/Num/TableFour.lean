/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronPieces

/-!
# Two tables with the same density at `d = 4`

The coefficients of a table are polynomials in the dimension `d` with integer coefficients. If two
tables have the same polynomials, atoms and powers, and their terms agree after `d = 4` is put into
the coefficients and the monomials with coefficient zero are left out, then their densities at
`d = 4` are equal (`dens_four`), and also the densities of single terms (`dens_four_only`). The
comparison `frame` is a finite computation with integers.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR

namespace QED.FourLoop.QuenchedLoop.Electron.InD

/-- The value of a coefficient at `d = 4`. -/
def atFour (c : List ℤ) : ℤ := c.foldr (fun a r => a + 4 * r) 0

/-- The monomials of a numerator with their coefficients at `d = 4`, without the zeros. -/
def values (l : List (List ℤ × List (ℕ × ℕ))) : List (ℤ × List (ℕ × ℕ)) :=
  (l.map fun m => (atFour m.1, m.2)).filter fun m => m.1 != 0

/-- A term with its numerator at `d = 4`. -/
def frame (X : Term) : ℕ × List (ℕ × ℕ) × List (ℤ × List (ℕ × ℕ)) := (X.u, X.ex, values X.num)

theorem evC_four (c : List ℤ) : evC c 4 = (atFour c : ℂ) := by
  induction c with
  | nil => simp [evC, atFour]
  | cons a c ih => simp [evC, ih, atFour]

/-- The numerator at `d = 4` depends only on `values`. -/
theorem num_four (f : List (ℕ × ℕ) → ℂ) (l : List (List ℤ × List (ℕ × ℕ))) :
    (l.map fun m => evC m.1 4 * f m.2).sum = ((values l).map fun m => (m.1 : ℂ) * f m.2).sum := by
  induction l with
  | nil => simp [values]
  | cons m l ih =>
    rw [List.map_cons, List.sum_cons, ih, evC_four]
    by_cases h : atFour m.1 = 0 <;> simp [h, values]

variable {S T : Data}

theorem tval_four (hP : S.P = T.P) (hA : S.atoms = T.atoms) {X Y : Term} (h : frame X = frame Y)
    (x : ℕ → ℂ) : S.tval X 4 x = T.tval Y 4 x := by
  obtain ⟨P, A, nu, terms⟩ := S
  obtain ⟨P', A', nu', terms'⟩ := T
  obtain rfl : P = P' := hP
  obtain rfl : A = A' := hA
  obtain ⟨u, ex, n⟩ := X
  obtain ⟨u', ex', n'⟩ := Y
  simp only [frame, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, h⟩ := h
  have e : (n.map fun m => evC m.1 4 * Data.evA ⟨P, A, nu, terms⟩ m.2 x).sum =
      (n'.map fun m => evC m.1 4 * Data.evA ⟨P, A, nu, terms⟩ m.2 x).sum := by
    rw [num_four fun m => Data.evA _ m x, num_four fun m => Data.evA _ m x, h]
  exact congrArg (fun z => z * _ * _) e

theorem terms_four (hP : S.P = T.P) (hA : S.atoms = T.atoms) (x : ℕ → ℂ) :
    ∀ l l' : List Term, l.map frame = l'.map frame →
      (l.map fun X => S.tval X 4 x) = l'.map fun X => T.tval X 4 x
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | X :: l, Y :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    exact ⟨tval_four hP hA h.1 x, terms_four hP hA x l l' h.2⟩

/-- **Two tables that agree at `d = 4` have the same density at `d = 4`.** -/
theorem dens_four (hP : S.P = T.P) (hA : S.atoms = T.atoms) (hn : S.nu = T.nu)
    (h : S.terms.map frame = T.terms.map frame) {n : ℕ} (α : Fin n → ℝ) :
    S.dens 4 α = T.dens 4 α := by
  rw [Data.dens, Data.dens, hn, terms_four hP hA _ _ _ h]

/-- The same for the tables with one term alone. -/
theorem dens_four_only (hP : S.P = T.P) (hA : S.atoms = T.atoms) (hn : S.nu = T.nu)
    (h : S.terms.map frame = T.terms.map frame) (i : ℕ) {n : ℕ} (α : Fin n → ℝ) :
    (only S i).dens 4 α = (only T i).dens 4 α := by
  refine dens_four (S := only S i) (T := only T i) hP hA hn ?_ α
  have e (l : List Term) (d : Term) : (l.map frame).getD i (frame d) = frame (l.getD i d) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map]
  simp only [only, List.map_cons, List.map_nil, Data.tm, ← e, h]

end QED.FourLoop.QuenchedLoop.Electron.InD
end
