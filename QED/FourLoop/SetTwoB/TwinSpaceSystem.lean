/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceSystemData
public import QED.FourLoop.SetTwoB.TwinSpaceTeleTotal
public import QED.FourLoop.SetTwoB.TwinSpaceForms
public import QED.FourLoop.SetTwoB.TwinSpaceEdgeSystem
public import QED.FourLoop.SetTwoB.TwinSpaceDecay
import Mathlib.Tactic.Ring

/-!
# The system of fifty-four functions for the coefficient of group II(b)

The coefficient is an integral over `0 < s < t`. For a fixed `s` the integral over `t` is a
combination of the finite parts of forty integrals over `t > s` and of fourteen functions which
belong to `t = s`. These fifty-four functions satisfy a linear system of differential equations of
the first order in `s`. All coefficients are rational functions of `x = root s`, where
`s = (1-x)²/x` and `0 < x < 1`.

This file contains the functions, the matrix, and the statements, as definitions. The statements
are proved in `TwinSpaceSystemProof` and `TwinSpaceReadOut`, except `StartStatement`.
-/

@[expose] public section

open Real Set MeasureTheory
namespace QED.ChainPilot.Twin.Space.Sys
noncomputable section
open Tele (Coef root)

/-! ### The functions -/

/-- The finite part of the integral of form `k` over `t > s`. The counterterms are
`residue k s * log (t - s)` at `t = s` and `tailVal (headA k) (headB k) s (t - s)` at infinity, see
`Forms.Finite`; a convergent integral has no counterterms. For `s ≤ 0` the value is zero. -/
def part (k : Fin 40) (s : ℝ) : ℝ :=
  if h : 0 < s then (Forms.finite_exists h k).choose else 0

/-- The value `part k s` is the finite part. -/
theorem part_finite (k : Fin 40) (s : ℝ) (hs : 0 < s) : Forms.Finite k s (part k s) := by
  rw [part, dite_eq_left hs]
  exact (Forms.finite_exists hs k).choose_spec

/-- The fourteen functions at `t = s`: the seven functions `edge` and their products with
`2 arsinh (√s / 2)`. -/
def rim (s : ℝ) : Fin 14 → ℝ :=
  Fin.append (m := 7) (n := 7) (fun k => Edge.edge k s) fun k => 2 * arsinh (√s / 2) * Edge.edge k s

/-- **The fifty-four functions**: the forty finite parts, then the fourteen functions at `t = s`. -/
def outer (s : ℝ) : Fin 54 → ℝ := Fin.append (m := 40) (n := 14) (fun k => part k s) (rim s)

/-! ### The coefficients -/

/-- The sum of the entries with number `j` in a list of coefficients, at `x`. -/
def entryOf {n : ℕ} (l : List (Fin n × Coef)) (j : Fin n) (x : ℝ) : ℝ :=
  match l with
  | [] => 0
  | r :: l => (if r.1 = j then r.2.val x else 0) + entryOf l j x

/-- A combination of the forty finite parts and of the fourteen functions at `t = s`. -/
def joinRow (l : List (Fin 40 × Coef)) (m : List (Fin 14 × Coef)) : List (Fin 54 × Coef) :=
  l.map (fun r => (Fin.castAdd 14 r.1, r.2)) ++ m.map fun r => (Fin.natAdd 40 r.1, r.2)

/-- The rows of the system. In the first forty rows are the coefficients of the relations between
the forms and the boundary terms, in the last fourteen rows the system at `t = s`. -/
def sysRow : Fin 54 → List (Fin 54 × Coef) :=
  Fin.append (m := 40) (n := 14) (fun k => joinRow (Tele.row k) (bound k))
    fun k => joinRow [] (edgeTable k)

/-- **The matrix of the system.** -/
def sysMatrix (k l : Fin 54) (s : ℝ) : ℝ := entryOf (sysRow k) l (root s)

/-- The coefficients of the integrand. -/
def readRow : List (Fin 54 × Coef) := joinRow Tele.rowTotal boundTotal

/-- **The coefficients of the inner integral.** The first forty are `Tele.total`; the last fourteen
are the boundary values of the certificate `Tele.tailTotal`. -/
def readOut (l : Fin 54) (s : ℝ) : ℝ := entryOf readRow l (root s)

/-- The integrand of the integral over `s`. -/
def integrand (s : ℝ) : ℝ := dressing s * ∑ l, readOut l s * outer s l

/-! ### The statements -/

/-- **The first order system** (proved as `systemStatement`). -/
def SystemStatement : Prop := ∀ s : ℝ, 0 < s → ∀ k,
  HasDerivAt (fun s => outer s k) (∑ l, sysMatrix k l s * outer s l) s

/-- **The coefficient of the group as an integral over one variable** (proved as
`readOutStatement`). The left side is the value in `Decay.coefficient_exact`. The factor `1/4`
is `1/8` times the factor `2` from the symmetry in `s` and `t`. -/
def ReadOutStatement : Prop :=
  (∫ z in quadrant, rho z.1 z.2 * (dressing z.1 * dressing z.2)) / 8 =
    (∫ s in Ioi (0 : ℝ), integrand s) / 4

/-- **The two ends** (proved as `endStatement`): the integrand is integrable up to `s = 0` and
up to infinity. Together with the system this is all that the treatment of the two singular end
points needs; no bound of a single function is needed. -/
def EndStatement : Prop := IntegrableOn integrand (Ioi 0)

/-- **The first point**: at `s = 4/3`, where `root s = 1/3`, the functions have the values `c` up
to the errors `e`. `Start.start_number` proves this for explicit numbers. -/
def StartStatement (c e : Fin 54 → ℝ) : Prop := ∀ k, |outer (4 / 3) k - c k| ≤ e k

end
end QED.ChainPilot.Twin.Space.Sys
end
