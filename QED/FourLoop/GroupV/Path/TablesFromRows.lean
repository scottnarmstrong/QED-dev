/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.PathTables

/-!
# The tables along the path from the rows

The rows have the numbers `0, …, N + n - 1` (`functionOrSlope`): first the `N` functions, the last
of them may be the empty combination, whose rows are the relations among the columns; then the
slopes of the first `n` functions. `HasProducts` has the limits of the products with a change of
columns, and `PathTables.ofRows` gives the tables along the path from the rows and these limits.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open Filter Topology Polynomial
open QED.Algebra.RowCert (Side)

/-- The row with the number `i` along the path: for `i < N` the function `F i`, then the slopes of
the first `n` functions. -/
def functionOrSlope {n N : ℕ} (hn : n ≤ N) (F : Fin N → Side) (i : ℕ) : Side :=
  if h : i < N then F ⟨i, h⟩ else
    if h : i - N < n then slope (F (Fin.castLE hn ⟨i - N, h⟩)) else []

/-- **The limits of the products** of the table `B` with the change of columns `V`. The rows of `B`
have the numbers of `functionOrSlope`. The fields are those of `PathTables`. -/
structure HasProducts (l : Filter ℝ) {n N : ℕ} (hn : n ≤ N) (F : Fin N → Side) (den : Fin n → ℕ)
    (e : Fin n → ℤ[X]) (m : Fin n → Fin n → ℤ[X]) (B : ℕ → Fin N → ℝ → ℝ → ℂ)
    (V : Fin N → Fin N → ℝ → ℝ → ℂ) (p : Fin N → ℤ[X]) : Prop where
  /-- The diagonal of the limit is not zero. -/
  p_ne : ∀ i, p i ≠ 0
  /-- The product with the rows of the functions is diagonal in the limit. -/
  prod : ∀ i k : Fin N, GenZ fun z => Tendsto (fun d => ∑ j : Fin N, B i j d z * V j k d z) l
    (𝓝 (if i = k then (p i).aeval (z : ℂ) else 0))
  /-- The product of a slope with a column of the system of equations. -/
  prodD : ∀ i k : Fin n, GenZ fun z => Tendsto (fun d =>
      ((den k : ℂ) * (e i).aeval (1 - z : ℂ)) *
        ∑ j : Fin N, B (N + i) j d z * V j (Fin.castLE hn k) d z) l
    (𝓝 (-2 * z * den i * (m i k).aeval (1 - z : ℂ) * (p (Fin.castLE hn k)).aeval (z : ℂ)))
  /-- The product of a slope with another column: zero, or any number for the empty function. -/
  prodD' : ∀ i : Fin n, ∀ k : Fin N, n ≤ k → GenZ fun z => ∃ L : ℂ, (F k = [] ∨ L = 0) ∧
    Tendsto (fun d => ∑ j : Fin N, B (N + i) j d z * V j k d z) l (𝓝 L)

/-- **The tables along the path from the rows.** The columns `u` and the entries `B` can be any
functions; the rows of `B` have the numbers of `functionOrSlope`. -/
noncomputable def PathTables.ofRows {l : Filter ℝ} {n N : ℕ} {hn : n ≤ N} {F : Fin N → Side}
    {den : Fin n → ℕ} {e : Fin n → ℤ[X]} {m : Fin n → Fin n → ℤ[X]}
    {B : ℕ → Fin N → ℝ → ℝ → ℂ} {u : Fin N → ℝ → ℝ → ℂ}
    {V : Fin N → Fin N → ℝ → ℝ → ℂ} {p : Fin N → ℤ[X]}
    (hB : ∀ i < N + n, Gen l fun d z =>
      sideVal (functionOrSlope hn F i) d z = ∑ j : Fin N, B i j d z * u j d z)
    (hP : HasProducts l hn F den e m B V p) : PathTables l hn F den e m where
  u := u
  T i := B i
  D i := B (N + i)
  V := V
  p := p
  rows i := by
    have h := hB i (by omega)
    rwa [functionOrSlope, dite_eq_left i.2] at h
  slopes i := by
    have h := hB (N + i) (by omega)
    simp only [functionOrSlope, dite_eq_right (show ¬ N + (i : ℕ) < N by omega),
      Nat.add_sub_cancel_left, dite_eq_left i.2] at h
    exact h
  p_ne := hP.p_ne
  prod := hP.prod
  prodD := hP.prodD
  prodD' := hP.prodD'

end QED.FourLoop.GroupV.Path

end
