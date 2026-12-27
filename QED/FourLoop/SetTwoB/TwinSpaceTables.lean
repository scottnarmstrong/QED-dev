/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceBoundary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Tables for the boundary terms

The expansions of the functions at `t = s` and at infinity as lists of rational functions of
`root s`, for the check of the forty relations by integer arithmetic.
-/

@[expose] public section

open Real Set
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace Ends
open Forms
set_option linter.unusedSimpArgs false

variable {s : ℝ}

/-- The expansion of function 0 at `t = s`. -/
def tabUnit : Fin 4 → List (Fin 14 × Tele.Coef) :=
  ![[(0, ⟨[1], 1, ![0, 0, 0, 0, 0, 0]⟩)],
    [],
    [],
    []]

/-- The expansion of function 3 at `t = s`. -/
def tabArc : Fin 4 → List (Fin 14 × Tele.Coef) :=
  ![[(7, ⟨[1, 0, -1], 1, ![1, 0, 0, 0, 0, 0]⟩)],
    [(0, ⟨[1], 1, ![0, 0, 0, 0, 0, 0]⟩), (7, ⟨[1, 0, 1], 1, ![0, 1, 1, 0, 0, 0]⟩)],
    [],
    [(0, ⟨[0, 1, 0, 1], 2, ![0, 2, 2, 0, 0, 0]⟩), (7, ⟨[0, 0, 0, -2], 1, ![0, 3, 3, 0, 0, 0]⟩)]]

/-- The expansion of function 4 at `t = s`. -/
def tabOne : Fin 4 → List (Fin 14 × Tele.Coef) :=
  ![[(0, ⟨[3, -4, 3], 1, ![0, 2, 0, 0, 0, 0]⟩), (1, ⟨[-4, 4, -4], 1, ![1, 0, 0, 0, 0, 0]⟩), (2,
      ⟨[-3], 1, ![0, 0, 0, 0, 0, 0]⟩)],
    [(0, ⟨[0, 0, -1], 2, ![0, 4, 0, 0, 0, 0]⟩), (1, ⟨[0, 1], 1, ![0, 2, 0, 0, 0, 0]⟩)],
    [(0, ⟨[0, 0, 6, -9, 6], 16, ![0, 6, 0, 0, 0, 0]⟩), (1, ⟨[0, -3, 3, -3], 8, ![0, 4, 0, 0, 0,
      0]⟩),
      (2, ⟨[0, 0, -3], 8, ![0, 4, 0, 0, 0, 0]⟩)],
    [(6, ⟨[1], 1, ![0, 0, 0, 0, 0, 0]⟩)]]

/-- The expansion of function 5 at `t = s`. -/
def tabTwo : Fin 4 → List (Fin 14 × Tele.Coef) :=
  ![[(1, ⟨[1], 1, ![0, 0, 0, 0, 0, 0]⟩)],
    [(0, ⟨[0, 0, -8, 13, -8], 8, ![0, 4, 0, 0, 1, 0]⟩), (1, ⟨[0, 1, -3, 1], 4, ![0, 2, 0, 0, 1,
      0]⟩),
      (2, ⟨[0, 0, 3], 4, ![0, 2, 0, 0, 1, 0]⟩)],
    [(0, ⟨[0, 0, -6, 9, -6], 64, ![0, 6, 0, 0, 0, 0]⟩), (1, ⟨[0, 3, -3, 3], 32, ![0, 4, 0, 0, 0,
      0]⟩), (2, ⟨[0, 0, 3], 32, ![0, 4, 0, 0, 0, 0]⟩)],
    [(0, ⟨[0, 0, 6, 51, -82, 51, 6], 64, ![0, 6, 0, 0, 1, 0]⟩), (1, ⟨[0, -3, -13, -3], 32, ![0, 2,
      0,
      0, 1, 0]⟩), (2, ⟨[0, 0, -3, -18, -3], 32, ![0, 4, 0, 0, 1, 0]⟩), (6, ⟨[-1], 4, ![0, 0, 0,
      0, 0, 0]⟩)]]

/-- The expansion of function 6 at `t = s`. -/
def tabRight : Fin 4 → List (Fin 14 × Tele.Coef) :=
  ![[(2, ⟨[1], 1, ![0, 0, 0, 0, 0, 0]⟩)],
    [(0, ⟨[0, 3], 2, ![0, 2, 0, 0, 0, 0]⟩), (1, ⟨[-1], 1, ![0, 0, 0, 0, 0, 0]⟩), (2, ⟨[0, -1], 1,
      ![0, 2, 0, 0, 0, 0]⟩)],
    [(0, ⟨[0, 6, -9, 6], 16, ![0, 4, 0, 0, 0, 0]⟩), (1, ⟨[-3, 3, -3], 8, ![0, 2, 0, 0, 0, 0]⟩), (2,
      ⟨[0, -3], 8, ![0, 2, 0, 0, 0, 0]⟩)],
    [(0, ⟨[0, 0, -8, 3, -8], 8, ![0, 4, 0, 0, 1, 0]⟩), (1, ⟨[0, 3, -1, 3], 4, ![0, 2, 0, 0, 1, 0]⟩),
      (2, ⟨[0, 0, 1, 2, 1], 4, ![0, 4, 0, 0, 1, 0]⟩), (6, ⟨[1, -2, 1], 1, ![1, 0, 0, 0, 0, 0]⟩)]]

/-- The expansion of function 10 at `t = s`. -/
def tabOneArc : Fin 4 → List (Fin 14 × Tele.Coef) :=
  ![[(7, ⟨[3, -1, -1, 3], 1, ![1, 1, 0, 0, 0, 0]⟩), (8, ⟨[-4, 4, 0, -4, 4], 1, ![2, 0, 0, 0, 0,
      0]⟩),
      (9, ⟨[-3, 0, 3], 1, ![1, 0, 0, 0, 0, 0]⟩)],
    [(0, ⟨[3, -4, 3], 1, ![0, 2, 0, 0, 0, 0]⟩), (1, ⟨[-4, 4, -4], 1, ![1, 0, 0, 0, 0, 0]⟩), (2,
      ⟨[-3], 1, ![0, 0, 0, 0, 0, 0]⟩), (7, ⟨[6, -9, 10, -9, 6], 2, ![0, 3, 1, 0, 0, 0]⟩), (8,
      ⟨[-4, 5, -6, 5, -4], 1, ![1, 1, 1, 0, 0, 0]⟩), (9, ⟨[-3, 0, -3], 1, ![0, 1, 1, 0, 0, 0]⟩)],
    [(7, ⟨[0, 6, -3, -3, 6], 16, ![0, 5, 0, 0, 0, 0]⟩), (8, ⟨[-3, 0, 0, -3], 8, ![0, 3, 0, 0, 0,
      0]⟩), (9, ⟨[0, -3, -3], 8, ![0, 3, 0, 0, 0, 0]⟩)],
    [(0, ⟨[0, 3, 1, 3], 2, ![0, 2, 2, 0, 0, 0]⟩), (1, ⟨[-2, -1, -2], 1, ![0, 0, 2, 0, 0, 0]⟩), (2,
      ⟨[0, -3, 0, -3], 2, ![0, 2, 2, 0, 0, 0]⟩), (7, ⟨[0, 0, -1, -14, 14, -14, -1], 2, ![0, 5, 3,
      0, 0, 0]⟩), (8, ⟨[0, 1, 10, -6, 10, 1], 1, ![0, 3, 3, 0, 0, 0]⟩), (9, ⟨[0, 0, 0, 6], 1,
      ![0, 3, 3, 0, 0, 0]⟩), (13, ⟨[1, 0, -1], 1, ![1, 0, 0, 0, 0, 0]⟩)]]

/-- The expansion of function 11 at `t = s`. -/
def tabTwoArc : Fin 4 → List (Fin 14 × Tele.Coef) :=
  ![[(8, ⟨[1, 0, -1], 1, ![1, 0, 0, 0, 0, 0]⟩)],
    [(1, ⟨[1], 1, ![0, 0, 0, 0, 0, 0]⟩), (7, ⟨[0, -8, 5, 5, -8], 8, ![0, 3, 0, 0, 1, 0]⟩), (8, ⟨[5,
      -5, 4, -5, 5], 4, ![0, 1, 1, 0, 1, 0]⟩), (9, ⟨[0, 3, 3], 4, ![0, 1, 0, 0, 1, 0]⟩)],
    [(7, ⟨[0, -6, 3, 3, -6], 64, ![0, 5, 0, 0, 0, 0]⟩), (8, ⟨[3, 0, 0, 3], 32, ![0, 3, 0, 0, 0,
      0]⟩),
      (9, ⟨[0, 3, 3], 32, ![0, 3, 0, 0, 0, 0]⟩)],
    [(0, ⟨[0, 0, -8, 13, -8], 8, ![0, 4, 0, 0, 1, 0]⟩), (1, ⟨[0, 3, 3, 3], 4, ![0, 0, 2, 0, 1, 0]⟩),
      (2, ⟨[0, 0, 3], 4, ![0, 2, 0, 0, 1, 0]⟩), (7, ⟨[0, 6, -1, 130, -190, 130, -1, 6], 64, ![0,
      5, 1, 0, 1, 0]⟩), (8, ⟨[-3, -11, -34, -69, 106, -69, -34, -11, -3], 32, ![0, 3, 3, 0, 1,
      0]⟩), (9, ⟨[0, -3, 0, -42, 0, -3], 32, ![0, 3, 1, 0, 1, 0]⟩), (13, ⟨[-1, 0, 1], 4, ![1, 0,
      0, 0, 0, 0]⟩)]]

/-- The expansion of function 12 at `t = s`. -/
def tabRightArc : Fin 4 → List (Fin 14 × Tele.Coef) :=
  ![[(9, ⟨[1, 0, -1], 1, ![1, 0, 0, 0, 0, 0]⟩)],
    [(2, ⟨[1], 1, ![0, 0, 0, 0, 0, 0]⟩), (7, ⟨[3, 3], 2, ![0, 1, 0, 0, 0, 0]⟩), (8, ⟨[-1, 0, 1], 1,
      ![1, 0, 0, 0, 0, 0]⟩), (9, ⟨[0, -2], 1, ![0, 1, 1, 0, 0, 0]⟩)],
    [(7, ⟨[6, -3, -3, 6], 16, ![0, 3, 0, 0, 0, 0]⟩), (8, ⟨[-3, 0, 0, -3], 8, ![1, 1, 0, 0, 0, 0]⟩),
      (9, ⟨[-3, -3], 8, ![0, 1, 0, 0, 0, 0]⟩)],
    [(0, ⟨[0, 3], 2, ![0, 2, 0, 0, 0, 0]⟩), (1, ⟨[-1], 1, ![0, 0, 0, 0, 0, 0]⟩), (2, ⟨[0, -1, -4,
      -1], 2, ![0, 2, 2, 0, 0, 0]⟩), (7, ⟨[0, 4, -25, 14, -25, 4], 8, ![0, 3, 1, 0, 1, 0]⟩), (8,
      ⟨[-1, 9, -4, 9, -1], 4, ![0, 1, 1, 0, 1, 0]⟩), (9, ⟨[0, -3, 2, 3, 20, 3, 2, -3], 4, ![0, 3,
      3, 0, 1, 0]⟩), (13, ⟨[1, -2, 0, 2, -1], 1, ![2, 0, 0, 0, 0, 0]⟩)]]

/-- The expansions of the functions which occur with a pole. -/
def jetTab : Fin 16 → Fin 4 → List (Fin 14 × Tele.Coef) :=
  ![tabUnit, fun _ => [], fun _ => [], tabArc, tabOne, tabTwo, tabRight, fun _ => [], fun _ =>
    [], fun _ => [], tabOneArc, tabTwoArc, tabRightArc, fun _ => [], fun _ => [], fun _ => []]

/-- The values of the functions at `t = s`. -/
def wholeTab : Fin 16 → List (Fin 14 × Tele.Coef) :=
  ![[(0, ⟨[1], 1, ![0, 0, 0, 0, 0, 0]⟩)],
    [(0, ⟨[1, 0, -1], 1, ![1, 0, 0, 0, 0, 0]⟩)],
    [(7, ⟨[1], 1, ![0, 0, 0, 0, 0, 0]⟩)],
    [(7, ⟨[1, 0, -1], 1, ![1, 0, 0, 0, 0, 0]⟩)],
    [(0, ⟨[3, -4, 3], 1, ![0, 2, 0, 0, 0, 0]⟩), (1, ⟨[-4, 4, -4], 1, ![1, 0, 0, 0, 0, 0]⟩), (2,
      ⟨[-3], 1, ![0, 0, 0, 0, 0, 0]⟩)],
    [(1, ⟨[1], 1, ![0, 0, 0, 0, 0, 0]⟩)],
    [(2, ⟨[1], 1, ![0, 0, 0, 0, 0, 0]⟩)],
    [(3, ⟨[1], 1, ![0, 0, 0, 0, 0, 0]⟩)],
    [(4, ⟨[1], 1, ![0, 0, 0, 0, 0, 0]⟩)],
    [(5, ⟨[1], 1, ![0, 0, 0, 0, 0, 0]⟩)],
    [(7, ⟨[3, -1, -1, 3], 1, ![1, 1, 0, 0, 0, 0]⟩), (8, ⟨[-4, 4, 0, -4, 4], 1, ![2, 0, 0, 0, 0,
      0]⟩),
      (9, ⟨[-3, 0, 3], 1, ![1, 0, 0, 0, 0, 0]⟩)],
    [(8, ⟨[1, 0, -1], 1, ![1, 0, 0, 0, 0, 0]⟩)],
    [(9, ⟨[1, 0, -1], 1, ![1, 0, 0, 0, 0, 0]⟩)],
    [(10, ⟨[1, 0, -1], 1, ![1, 0, 0, 0, 0, 0]⟩)],
    [(11, ⟨[1, 0, -1], 1, ![1, 0, 0, 0, 0, 0]⟩)],
    [(12, ⟨[1, 0, -1], 1, ![1, 0, 0, 0, 0, 0]⟩)]]

/-- The derivatives of the values, for the functions which occur with a pole. -/
def wholeTabD : Fin 16 → List (Fin 14 × Tele.Coef) :=
  ![[],
    [],
    [],
    [(0, ⟨[1], 1, ![0, 0, 0, 0, 0, 0]⟩), (7, ⟨[1, 0, 1], 1, ![0, 1, 1, 0, 0, 0]⟩)],
    [(0, ⟨[0, 0, -1], 1, ![0, 4, 0, 0, 0, 0]⟩), (1, ⟨[0, 2], 1, ![0, 2, 0, 0, 0, 0]⟩)],
    [(0, ⟨[0, 0, -6, 11, -6], 4, ![0, 4, 0, 0, 1, 0]⟩), (1, ⟨[0, 1, -3, 1], 2, ![0, 2, 0, 0, 1,
      0]⟩),
      (2, ⟨[0, 0, 3], 2, ![0, 2, 0, 0, 1, 0]⟩)],
    [(0, ⟨[0, 2], 1, ![0, 2, 0, 0, 0, 0]⟩), (1, ⟨[-2], 1, ![0, 0, 0, 0, 0, 0]⟩), (2, ⟨[0, -2], 1,
      ![0, 2, 0, 0, 0, 0]⟩)],
    [],
    [],
    [],
    [(0, ⟨[3, -4, 3], 1, ![0, 2, 0, 0, 0, 0]⟩), (1, ⟨[-4, 4, -4], 1, ![1, 0, 0, 0, 0, 0]⟩), (2,
      ⟨[-3], 1, ![0, 0, 0, 0, 0, 0]⟩), (7, ⟨[3, 1, 3], 1, ![0, 1, 1, 0, 0, 0]⟩), (8, ⟨[-4, 2, -2,
      4], 1, ![1, 0, 1, 0, 0, 0]⟩), (9, ⟨[-3, 0, -3], 1, ![0, 1, 1, 0, 0, 0]⟩)],
    [(1, ⟨[1], 1, ![0, 0, 0, 0, 0, 0]⟩), (7, ⟨[0, -6, 5, 5, -6], 4, ![0, 3, 0, 0, 1, 0]⟩), (8, ⟨[3,
      0, 0, -3], 2, ![0, 0, 1, 0, 1, 0]⟩), (9, ⟨[0, 3, 3], 2, ![0, 1, 0, 0, 1, 0]⟩)],
    [(2, ⟨[1], 1, ![0, 0, 0, 0, 0, 0]⟩), (7, ⟨[2, 2], 1, ![0, 1, 0, 0, 0, 0]⟩), (8, ⟨[-2, 0, 2], 1,
      ![1, 0, 0, 0, 0, 0]⟩), (9, ⟨[-1, -4, -1], 1, ![0, 1, 1, 0, 0, 0]⟩)],
    [],
    [],
    []]

/-- The first ten powers at `t = s`. -/
def powTab : Fin 12 → Tele.Coef :=
  ![⟨[1], 1, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨[1, -2, 1], 1, ![1, 0, 0, 0, 0, 0]⟩,
    ⟨[1, -4, 6, -4, 1], 1, ![2, 0, 0, 0, 0, 0]⟩,
    ⟨[1, -6, 15, -20, 15, -6, 1], 1, ![3, 0, 0, 0, 0, 0]⟩,
    ⟨[0, 1], 1, ![0, 2, 0, 0, 0, 0]⟩,
    ⟨[0, 0, 1], 1, ![0, 4, 0, 0, 0, 0]⟩,
    ⟨[0, 0, 0, 1], 1, ![0, 6, 0, 0, 0, 0]⟩,
    ⟨[0, 1], 1, ![0, 0, 2, 0, 0, 0]⟩,
    ⟨[0, 0, 1], 1, ![0, 0, 4, 0, 0, 0]⟩,
    ⟨[0, 1], 2, ![0, 0, 0, 1, 0, 0]⟩,
    ⟨[0], 1, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨[0], 1, ![0, 0, 0, 0, 0, 0]⟩]

/-- Zero and one. -/
def c₀ : Tele.Coef := ⟨[], 1, ![0, 0, 0, 0, 0, 0]⟩
@[inherit_doc c₀]
def c₁ : Tele.Coef := ⟨[1], 1, ![0, 0, 0, 0, 0, 0]⟩

/-- The table for `endPole`. -/
def endPoleTab : Fin 16 → Fin 5 → Tele.Coef :=
  ![fun _ => c₀, ![c₀, c₀, c₀, c₀, c₁], fun _ => c₀, ![c₀, c₀, c₀, c₁, c₀], fun _ => c₀, fun _ =>
    c₀, fun _ => c₀, fun _ => c₀, fun _ => c₀, fun _ => c₀, fun _ => c₀, fun _ => c₀, ![c₀, c₀,
    c₀, c₁, c₀], fun _ => c₀, fun _ => c₀, fun _ => c₀]

/-- The table for `endOne`. -/
def endOneTab : Fin 16 → Fin 5 → Tele.Coef :=
  ![![c₀, c₀, c₀, c₀, c₁], ![c₁, c₀, c₀, c₀, ⟨[2], 1, ![0, 0, 0, 0, 0, 0]⟩], ![c₀, c₀, c₀, c₁,
    c₀], ![c₀, c₁, c₀, ⟨[2], 1, ![0, 0, 0, 0, 0, 0]⟩, ⟨[2], 1, ![0, 0, 0, 0, 0, 0]⟩], fun _ =>
    c₀, fun _ => c₀, ![c₀, c₀, c₀, c₀, c₁], fun _ => c₀, fun _ => c₀, fun _ => c₀, ![c₀, c₀, c₀,
    c₁, c₀], fun _ => c₀, ![c₀, c₁, c₀, ⟨[2], 1, ![0, 0, 0, 0, 0, 0]⟩, ⟨[2], 1, ![0, 0, 0, 0, 0,
    0]⟩], ![c₀, c₀, c₀, ⟨[0, 1], 1, ![0, 1, 0, 0, 0, 0]⟩, c₀], fun _ => c₀, fun _ => c₀]

/-- The table for `endTimes`. -/
def endTimesTab : Fin 16 → Fin 5 → Tele.Coef :=
  ![![c₁, c₀, c₀, c₀, c₀], fun _ => c₀, ![c₀, c₁, c₀, c₀, ⟨[2], 1, ![0, 0, 0, 0, 0, 0]⟩], fun _
    => c₀, ![c₀, c₀, c₀, c₀, c₁], fun _ => c₀, ![c₁, c₀, c₀, c₀, c₀], ![c₀, c₀, c₀, c₀, ⟨[0, 1],
    1, ![0, 1, 0, 0, 0, 0]⟩], fun _ => c₀, fun _ => c₀, ![c₀, c₁, c₀, c₁, ⟨[2], 1, ![0, 0, 0, 0,
    0, 0]⟩], ![c₀, c₀, c₀, c₁, c₀], fun _ => c₀, fun _ => c₀, fun _ => c₀, fun _ => c₀]

/-- The table for `countVal`. -/
def countTab : Fin 40 → Fin 5 → Tele.Coef :=
  ![![c₀, c₀, c₀, c₁, c₀], ![c₀, c₀, c₀, c₁, c₀], ![c₀, c₀, c₀, c₁, c₀], ![c₀, c₀, c₀, c₁, c₀],
    ![c₁, c₀, c₀, ⟨[-1, 0, -1], 1, ![1, 0, 0, 0, 0, 0]⟩, c₀], ![c₀, c₀, ⟨[1], 2, ![0, 0, 0, 0, 0,
    0]⟩, c₀, c₀], ![c₀, c₀, ⟨[1], 2, ![0, 0, 0, 0, 0, 0]⟩, c₀, c₀], ![c₀, c₀, ⟨[1], 2, ![0, 0, 0,
    0, 0, 0]⟩, c₀, c₀], ![⟨[-1], 1, ![0, 0, 0, 0, 0, 0]⟩, c₁, c₁, ⟨[2], 1, ![0, 0, 0, 0, 0, 0]⟩,
    c₀], ![⟨[-1], 1, ![0, 0, 0, 0, 0, 0]⟩, c₁, ⟨[-1, 0, -1], 2, ![1, 0, 0, 0, 0, 0]⟩, ⟨[2], 1,
    ![0, 0, 0, 0, 0, 0]⟩, c₀], ![⟨[-1], 1, ![0, 0, 0, 0, 0, 0]⟩, c₁, ⟨[1, 0, 1], 2, ![1, 0, 0, 0,
    0, 0]⟩, ⟨[2], 1, ![0, 0, 0, 0, 0, 0]⟩, c₀], fun _ => c₀, fun _ => c₀, fun _ => c₀, fun _ =>
    c₀, fun _ => c₀, fun _ => c₀, fun _ => c₀, ![c₀, c₀, c₀, c₁, c₀], ![c₀, c₀, c₀, c₁, c₀],
    ![c₀, c₀, c₀, c₁, c₀], fun _ => c₀, fun _ => c₀, fun _ => c₀, ![c₀, c₀, ⟨[1], 2, ![0, 0, 0,
    0, 0, 0]⟩, c₀, c₀], ![c₀, c₀, ⟨[1], 2, ![0, 0, 0, 0, 0, 0]⟩, c₀, c₀], ![⟨[-1], 1, ![0, 0, 0,
    0, 0, 0]⟩, c₁, ⟨[1], 2, ![0, 0, 0, 0, 0, 0]⟩, ⟨[2], 1, ![0, 0, 0, 0, 0, 0]⟩, c₀], ![c₀, c₀,
    ⟨[1], 2, ![0, 0, 0, 0, 0, 0]⟩, c₀, c₀], ![c₀, c₀, ⟨[1], 2, ![0, 0, 0, 0, 0, 0]⟩, c₀, c₀], fun
    _ => c₀, fun _ => c₀, ![⟨[-1], 1, ![0, 0, 0, 0, 0, 0]⟩, c₁, ⟨[-1, 0, -1], 2, ![1, 0, 0, 0, 0,
    0]⟩, ⟨[2], 1, ![0, 0, 0, 0, 0, 0]⟩, c₀], ![⟨[-1], 1, ![0, 0, 0, 0, 0, 0]⟩, c₁, ⟨[1, 0, 1], 2,
    ![1, 0, 0, 0, 0, 0]⟩, ⟨[2], 1, ![0, 0, 0, 0, 0, 0]⟩, c₀], ![c₀, c₀, ⟨[0, 1], 2, ![0, 1, 0, 0,
    0, 0]⟩, c₀, c₀], fun _ => c₀, ![c₀, c₀, ⟨[0, 1], 2, ![0, 1, 0, 0, 0, 0]⟩, c₀, c₀], fun _ =>
    c₀, fun _ => c₀, fun _ => c₀, fun _ => c₀]

/-- The table for `countDs`. -/
def countTabD : Fin 40 → Fin 5 → Tele.Coef :=
  ![fun _ => c₀, fun _ => c₀, fun _ => c₀, fun _ => c₀, ![c₀, c₀, c₀, ⟨[-1], 1, ![0, 0, 0, 0, 0,
    0]⟩, c₁], fun _ => c₀, fun _ => c₀, fun _ => c₀, ![c₀, c₀, c₀, c₁, c₀], ![c₀, c₀, ⟨[-1], 2,
    ![0, 0, 0, 0, 0, 0]⟩, c₁, c₀], ![c₀, c₀, ⟨[1], 2, ![0, 0, 0, 0, 0, 0]⟩, c₁, c₀], fun _ => c₀,
    fun _ => c₀, fun _ => c₀, fun _ => c₀, fun _ => c₀, fun _ => c₀, fun _ => c₀, fun _ => c₀,
    fun _ => c₀, fun _ => c₀, fun _ => c₀, fun _ => c₀, fun _ => c₀, fun _ => c₀, fun _ => c₀,
    ![c₀, c₀, c₀, c₁, c₀], fun _ => c₀, fun _ => c₀, fun _ => c₀, fun _ => c₀, ![c₀, c₀, ⟨[-1],
    2, ![0, 0, 0, 0, 0, 0]⟩, c₁, c₀], ![c₀, c₀, ⟨[1], 2, ![0, 0, 0, 0, 0, 0]⟩, c₁, c₀], ![c₀, c₀,
    ⟨[0, 0, -1], 2, ![0, 3, 1, 0, 0, 0]⟩, c₀, c₀], fun _ => c₀, ![c₀, c₀, ⟨[0, 0, -1], 2, ![0, 3,
    1, 0, 0, 0]⟩, c₀, c₀], fun _ => c₀, fun _ => c₀, fun _ => c₀, fun _ => c₀]

theorem jets_unit (hs : 0 < s) (i : Fin 4) : boundVal s (jetTab 0 i) = jet 0 s i := by
  have o := one_edge hs
  simp only [Edge.twoAt, Edge.rightAt] at o
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  fin_cases i <;>
  simp [jetTab, tabUnit, tabArc, tabOne, tabTwo, tabRight, tabOneArc, tabTwoArc, tabRightArc,
    wholeTab, wholeTabD, boundVal, edges, jet, jetArc, jetOne, jetTwo, jetRight, withArc, whole,
    wholeD, glide, arcD, arcDD, Tele.Coef.val, Rows.val₁, Tele.arc, Tele.slope, Edge.bendTwo,
    Edge.bendRight, Edge.gamma, Edge.tiltOne, Edge.tiltTwo, Edge.tiltRight, Edge.twoAt,
    Edge.rightAt, o, p, q, e₁, e₂, e₃, e₄] <;>
    generalize Diag.joined 1 s s = a at * <;> generalize Diag.joined 3 s s = b at * <;>
    generalize Diag.joined 4 s s = c at * <;> generalize Diag.joined 5 s s = d at * <;>
    generalize Diag.joined 6 s s = e at * <;> generalize Edge.bend s = f at * <;>
    generalize Tele.angle s = l at * <;> generalize Tele.root s = x at * <;>
    (try rw [e₀]) <;> (try field_simp) <;> first | ring1 | exact .inl (by ring1)

theorem jets_arc (hs : 0 < s) (i : Fin 4) : boundVal s (jetTab 3 i) = jet 3 s i := by
  have o := one_edge hs
  simp only [Edge.twoAt, Edge.rightAt] at o
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  fin_cases i <;>
  simp [jetTab, tabUnit, tabArc, tabOne, tabTwo, tabRight, tabOneArc, tabTwoArc, tabRightArc,
    wholeTab, wholeTabD, boundVal, edges, jet, jetArc, jetOne, jetTwo, jetRight, withArc, whole,
    wholeD, glide, arcD, arcDD, Tele.Coef.val, Rows.val₁, Tele.arc, Tele.slope, Edge.bendTwo,
    Edge.bendRight, Edge.gamma, Edge.tiltOne, Edge.tiltTwo, Edge.tiltRight, Edge.twoAt,
    Edge.rightAt, o, p, q, e₁, e₂, e₃, e₄] <;>
    generalize Diag.joined 1 s s = a at * <;> generalize Diag.joined 3 s s = b at * <;>
    generalize Diag.joined 4 s s = c at * <;> generalize Diag.joined 5 s s = d at * <;>
    generalize Diag.joined 6 s s = e at * <;> generalize Edge.bend s = f at * <;>
    generalize Tele.angle s = l at * <;> generalize Tele.root s = x at * <;>
    (try rw [e₀]) <;> (try field_simp) <;> first | ring1 | exact .inl (by ring1)

theorem jets_one (hs : 0 < s) (i : Fin 4) : boundVal s (jetTab 4 i) = jet 4 s i := by
  have o := one_edge hs
  simp only [Edge.twoAt, Edge.rightAt] at o
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  fin_cases i <;>
  simp [jetTab, tabUnit, tabArc, tabOne, tabTwo, tabRight, tabOneArc, tabTwoArc, tabRightArc,
    wholeTab, wholeTabD, boundVal, edges, jet, jetArc, jetOne, jetTwo, jetRight, withArc, whole,
    wholeD, glide, arcD, arcDD, Tele.Coef.val, Rows.val₁, Tele.arc, Tele.slope, Edge.bendTwo,
    Edge.bendRight, Edge.gamma, Edge.tiltOne, Edge.tiltTwo, Edge.tiltRight, Edge.twoAt,
    Edge.rightAt, o, p, q, e₁, e₂, e₃, e₄] <;>
    generalize Diag.joined 1 s s = a at * <;> generalize Diag.joined 3 s s = b at * <;>
    generalize Diag.joined 4 s s = c at * <;> generalize Diag.joined 5 s s = d at * <;>
    generalize Diag.joined 6 s s = e at * <;> generalize Edge.bend s = f at * <;>
    generalize Tele.angle s = l at * <;> generalize Tele.root s = x at * <;>
    (try rw [e₀]) <;> (try field_simp) <;> first | ring1 | exact .inl (by ring1)

theorem jets_two (hs : 0 < s) (i : Fin 4) : boundVal s (jetTab 5 i) = jet 5 s i := by
  have o := one_edge hs
  simp only [Edge.twoAt, Edge.rightAt] at o
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  fin_cases i <;>
  simp [jetTab, tabUnit, tabArc, tabOne, tabTwo, tabRight, tabOneArc, tabTwoArc, tabRightArc,
    wholeTab, wholeTabD, boundVal, edges, jet, jetArc, jetOne, jetTwo, jetRight, withArc, whole,
    wholeD, glide, arcD, arcDD, Tele.Coef.val, Rows.val₁, Tele.arc, Tele.slope, Edge.bendTwo,
    Edge.bendRight, Edge.gamma, Edge.tiltOne, Edge.tiltTwo, Edge.tiltRight, Edge.twoAt,
    Edge.rightAt, o, p, q, e₁, e₂, e₃, e₄] <;>
    generalize Diag.joined 1 s s = a at * <;> generalize Diag.joined 3 s s = b at * <;>
    generalize Diag.joined 4 s s = c at * <;> generalize Diag.joined 5 s s = d at * <;>
    generalize Diag.joined 6 s s = e at * <;> generalize Edge.bend s = f at * <;>
    generalize Tele.angle s = l at * <;> generalize Tele.root s = x at * <;>
    (try rw [e₀]) <;> (try field_simp) <;> first | ring1 | exact .inl (by ring1)

theorem jets_right (hs : 0 < s) (i : Fin 4) : boundVal s (jetTab 6 i) = jet 6 s i := by
  have o := one_edge hs
  simp only [Edge.twoAt, Edge.rightAt] at o
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  fin_cases i <;>
  simp [jetTab, tabUnit, tabArc, tabOne, tabTwo, tabRight, tabOneArc, tabTwoArc, tabRightArc,
    wholeTab, wholeTabD, boundVal, edges, jet, jetArc, jetOne, jetTwo, jetRight, withArc, whole,
    wholeD, glide, arcD, arcDD, Tele.Coef.val, Rows.val₁, Tele.arc, Tele.slope, Edge.bendTwo,
    Edge.bendRight, Edge.gamma, Edge.tiltOne, Edge.tiltTwo, Edge.tiltRight, Edge.twoAt,
    Edge.rightAt, o, p, q, e₁, e₂, e₃, e₄] <;>
    generalize Diag.joined 1 s s = a at * <;> generalize Diag.joined 3 s s = b at * <;>
    generalize Diag.joined 4 s s = c at * <;> generalize Diag.joined 5 s s = d at * <;>
    generalize Diag.joined 6 s s = e at * <;> generalize Edge.bend s = f at * <;>
    generalize Tele.angle s = l at * <;> generalize Tele.root s = x at * <;>
    (try rw [e₀]) <;> (try field_simp) <;> first | ring1 | exact .inl (by ring1)

theorem jets_oneArc (hs : 0 < s) (i : Fin 4) : boundVal s (jetTab 10 i) = jet 10 s i := by
  have o := one_edge hs
  simp only [Edge.twoAt, Edge.rightAt] at o
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  fin_cases i <;>
  simp [jetTab, tabUnit, tabArc, tabOne, tabTwo, tabRight, tabOneArc, tabTwoArc, tabRightArc,
    wholeTab, wholeTabD, boundVal, edges, jet, jetArc, jetOne, jetTwo, jetRight, withArc, whole,
    wholeD, glide, arcD, arcDD, Tele.Coef.val, Rows.val₁, Tele.arc, Tele.slope, Edge.bendTwo,
    Edge.bendRight, Edge.gamma, Edge.tiltOne, Edge.tiltTwo, Edge.tiltRight, Edge.twoAt,
    Edge.rightAt, o, p, q, e₁, e₂, e₃, e₄] <;>
    generalize Diag.joined 1 s s = a at * <;> generalize Diag.joined 3 s s = b at * <;>
    generalize Diag.joined 4 s s = c at * <;> generalize Diag.joined 5 s s = d at * <;>
    generalize Diag.joined 6 s s = e at * <;> generalize Edge.bend s = f at * <;>
    generalize Tele.angle s = l at * <;> generalize Tele.root s = x at * <;>
    (try rw [e₀]) <;> (try field_simp) <;> first | ring1 | exact .inl (by ring1)

theorem jets_twoArc (hs : 0 < s) (i : Fin 4) : boundVal s (jetTab 11 i) = jet 11 s i := by
  have o := one_edge hs
  simp only [Edge.twoAt, Edge.rightAt] at o
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  fin_cases i <;>
  simp [jetTab, tabUnit, tabArc, tabOne, tabTwo, tabRight, tabOneArc, tabTwoArc, tabRightArc,
    wholeTab, wholeTabD, boundVal, edges, jet, jetArc, jetOne, jetTwo, jetRight, withArc, whole,
    wholeD, glide, arcD, arcDD, Tele.Coef.val, Rows.val₁, Tele.arc, Tele.slope, Edge.bendTwo,
    Edge.bendRight, Edge.gamma, Edge.tiltOne, Edge.tiltTwo, Edge.tiltRight, Edge.twoAt,
    Edge.rightAt, o, p, q, e₁, e₂, e₃, e₄] <;>
    generalize Diag.joined 1 s s = a at * <;> generalize Diag.joined 3 s s = b at * <;>
    generalize Diag.joined 4 s s = c at * <;> generalize Diag.joined 5 s s = d at * <;>
    generalize Diag.joined 6 s s = e at * <;> generalize Edge.bend s = f at * <;>
    generalize Tele.angle s = l at * <;> generalize Tele.root s = x at * <;>
    (try rw [e₀]) <;> (try field_simp) <;> first | ring1 | exact .inl (by ring1)

theorem jets_rightArc (hs : 0 < s) (i : Fin 4) : boundVal s (jetTab 12 i) = jet 12 s i := by
  have o := one_edge hs
  simp only [Edge.twoAt, Edge.rightAt] at o
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  fin_cases i <;>
  simp [jetTab, tabUnit, tabArc, tabOne, tabTwo, tabRight, tabOneArc, tabTwoArc, tabRightArc,
    wholeTab, wholeTabD, boundVal, edges, jet, jetArc, jetOne, jetTwo, jetRight, withArc, whole,
    wholeD, glide, arcD, arcDD, Tele.Coef.val, Rows.val₁, Tele.arc, Tele.slope, Edge.bendTwo,
    Edge.bendRight, Edge.gamma, Edge.tiltOne, Edge.tiltTwo, Edge.tiltRight, Edge.twoAt,
    Edge.rightAt, o, p, q, e₁, e₂, e₃, e₄] <;>
    generalize Diag.joined 1 s s = a at * <;> generalize Diag.joined 3 s s = b at * <;>
    generalize Diag.joined 4 s s = c at * <;> generalize Diag.joined 5 s s = d at * <;>
    generalize Diag.joined 6 s s = e at * <;> generalize Edge.bend s = f at * <;>
    generalize Tele.angle s = l at * <;> generalize Tele.root s = x at * <;>
    (try rw [e₀]) <;> (try field_simp) <;> first | ring1 | exact .inl (by ring1)

theorem jet_tab (hs : 0 < s) (c : Fin 16) (hc : poled c = true) (i : Fin 4) :
    boundVal s (jetTab c i) = jet c s i := by
  have hc' : c = 0 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 10 ∨ c = 11 ∨ c = 12 := by
    revert c; decide
  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact jets_unit hs i
  · exact jets_arc hs i
  · exact jets_one hs i
  · exact jets_two hs i
  · exact jets_right hs i
  · exact jets_oneArc hs i
  · exact jets_twoArc hs i
  · exact jets_rightArc hs i

theorem whole_tab (hs : 0 < s) (c : Fin 16) : boundVal s (wholeTab c) = whole c s s := by
  have o := one_edge hs
  simp only [Edge.twoAt, Edge.rightAt] at o
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  fin_cases c <;>
  simp [jetTab, tabUnit, tabArc, tabOne, tabTwo, tabRight, tabOneArc, tabTwoArc, tabRightArc,
    wholeTab, wholeTabD, boundVal, edges, jet, jetArc, jetOne, jetTwo, jetRight, withArc, whole,
    wholeD, glide, arcD, arcDD, Tele.Coef.val, Rows.val₁, Tele.arc, Tele.slope, Edge.bendTwo,
    Edge.bendRight, Edge.gamma, Edge.tiltOne, Edge.tiltTwo, Edge.tiltRight, Edge.twoAt,
    Edge.rightAt, o, p, q, e₁, e₂, e₃, e₄] <;>
    generalize Diag.joined 1 s s = a at * <;> generalize Diag.joined 3 s s = b at * <;>
    generalize Diag.joined 4 s s = c at * <;> generalize Diag.joined 5 s s = d at * <;>
    generalize Diag.joined 6 s s = e at * <;> generalize Edge.bend s = f at * <;>
    generalize Tele.angle s = l at * <;> generalize Tele.root s = x at * <;>
    (try rw [e₀]) <;> (try field_simp) <;> first | ring1 | exact .inl (by ring1)

theorem whole_tabD (hs : 0 < s) (c : Fin 16) (hc : poled c = true) :
    boundVal s (wholeTabD c) = wholeD c s s := by
  have hc' : c = 0 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 10 ∨ c = 11 ∨ c = 12 := by
    revert c; decide
  have o := one_edge hs
  simp only [Edge.twoAt, Edge.rightAt] at o
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [jetTab, tabUnit, tabArc, tabOne, tabTwo, tabRight, tabOneArc, tabTwoArc, tabRightArc,
    wholeTab, wholeTabD, boundVal, edges, jet, jetArc, jetOne, jetTwo, jetRight, withArc, whole,
    wholeD, glide, arcD, arcDD, Tele.Coef.val, Rows.val₁, Tele.arc, Tele.slope, Edge.bendTwo,
    Edge.bendRight, Edge.gamma, Edge.tiltOne, Edge.tiltTwo, Edge.tiltRight, Edge.twoAt,
    Edge.rightAt, o, p, q, e₁, e₂, e₃, e₄] <;>
    generalize Diag.joined 1 s s = a at * <;> generalize Diag.joined 3 s s = b at * <;>
    generalize Diag.joined 4 s s = c at * <;> generalize Diag.joined 5 s s = d at * <;>
    generalize Diag.joined 6 s s = e at * <;> generalize Edge.bend s = f at * <;>
    generalize Tele.angle s = l at * <;> generalize Tele.root s = x at * <;>
    (try rw [e₀]) <;> (try field_simp) <;> first | ring1 | exact .inl (by ring1)

theorem pow_tab (hs : 0 < s) (m : Fin 12) (hm : m < 10) :
    (powTab m).val (Tele.root s) = Tele.power m s s := by
  have hm' : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by
    revert m; decide
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [powTab, Tele.power, c₀, c₁, Tele.Coef.val, Rows.val₁, p, q, e₁, e₂, e₃] <;>
    generalize Tele.root s = x at * <;> (try rw [e₀]) <;> (try field_simp) <;> first | ring1 |
      exact .inl (by ring1)

theorem end_pole_tab (hs : 0 < s) (c : Fin 16) (i : Fin 5) :
    (endPoleTab c i).val (Tele.root s) = endPole c i := by
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  fin_cases c <;> fin_cases i <;>
  simp [endPoleTab, endPole, c₀, c₁, Tele.Coef.val, Rows.val₁, p, q, e₁, e₂, e₃] <;>
    generalize Tele.root s = x at * <;> (try rw [e₀]) <;> (try field_simp) <;> first | ring1 |
      exact .inl (by ring1)

theorem end_one_tab (hs : 0 < s) (c : Fin 16) (i : Fin 5) :
    (endOneTab c i).val (Tele.root s) = endOne c s i := by
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  fin_cases c <;> fin_cases i <;>
  simp [endOneTab, endOne, c₀, c₁, Tele.Coef.val, Rows.val₁, p, q, e₁, e₂, e₃] <;>
    generalize Tele.root s = x at * <;> (try rw [e₀]) <;> (try field_simp) <;> first | ring1 |
      exact .inl (by ring1)

theorem end_times_tab (hs : 0 < s) (c : Fin 16) (i : Fin 5) :
    (endTimesTab c i).val (Tele.root s) = endTimes c s i := by
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  fin_cases c <;> fin_cases i <;>
  simp [endTimesTab, endTimes, c₀, c₁, Tele.Coef.val, Rows.val₁, p, q, e₁, e₂, e₃] <;>
    generalize Tele.root s = x at * <;> (try rw [e₀]) <;> (try field_simp) <;> first | ring1 |
      exact .inl (by ring1)

theorem count_tab₀ (hs : 0 < s) (k : Fin 40) :
    (countTab k 0).val (Tele.root s) = countVal k s 0 := by
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  fin_cases k <;>
  simp [countTab, countVal, head, c₀, c₁, Tele.Coef.val, Rows.val₁, p, q, e₁, e₂, e₃] <;>
    generalize Tele.root s = x at * <;> (try rw [e₀]) <;> (try field_simp) <;> first | ring1 |
      exact .inl (by ring1)

theorem count_tab₁ (hs : 0 < s) (k : Fin 40) :
    (countTab k 1).val (Tele.root s) = countVal k s 1 := by
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  fin_cases k <;>
  simp [countTab, countVal, head, c₀, c₁, Tele.Coef.val, Rows.val₁, p, q, e₁, e₂, e₃] <;>
    generalize Tele.root s = x at * <;> (try rw [e₀]) <;> (try field_simp) <;> first | ring1 |
      exact .inl (by ring1)

theorem count_tab₂ (hs : 0 < s) (k : Fin 40) :
    (countTab k 2).val (Tele.root s) = countVal k s 2 := by
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  fin_cases k <;>
  simp [countTab, countVal, head, c₀, c₁, Tele.Coef.val, Rows.val₁, p, q, e₁, e₂, e₃] <;>
    generalize Tele.root s = x at * <;> (try rw [e₀]) <;> (try field_simp) <;> first | ring1 |
      exact .inl (by ring1)

theorem count_tab₃ (hs : 0 < s) (k : Fin 40) :
    (countTab k 3).val (Tele.root s) = countVal k s 3 := by
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  fin_cases k <;>
  simp [countTab, countVal, head, c₀, c₁, Tele.Coef.val, Rows.val₁, p, q, e₁, e₂, e₃] <;>
    generalize Tele.root s = x at * <;> (try rw [e₀]) <;> (try field_simp) <;> first | ring1 |
      exact .inl (by ring1)

theorem count_tab₄ (hs : 0 < s) (k : Fin 40) :
    (countTab k 4).val (Tele.root s) = countVal k s 4 := by
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  fin_cases k <;>
  simp [countTab, countVal, head, c₀, c₁, Tele.Coef.val, Rows.val₁, p, q, e₁, e₂, e₃] <;>
    generalize Tele.root s = x at * <;> (try rw [e₀]) <;> (try field_simp) <;> first | ring1 |
      exact .inl (by ring1)

theorem count_tab (hs : 0 < s) (k : Fin 40) (i : Fin 5) :
    (countTab k i).val (Tele.root s) = countVal k s i := by
  fin_cases i
  · exact count_tab₀ hs k
  · exact count_tab₁ hs k
  · exact count_tab₂ hs k
  · exact count_tab₃ hs k
  · exact count_tab₄ hs k

theorem count_tabD₀ (hs : 0 < s) (k : Fin 40) :
    (countTabD k 0).val (Tele.root s) = countDs k s 0 := by
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  fin_cases k <;>
  simp [countTabD, countDs, head, headD, phiD, Tele.slope, c₀, c₁, Tele.Coef.val, Rows.val₁, p, q,
      e₁, e₂, e₃] <;>
    generalize Tele.root s = x at * <;> (try rw [e₀]) <;> (try field_simp) <;> first | ring1 |
      exact .inl (by ring1)

theorem count_tabD₁ (hs : 0 < s) (k : Fin 40) :
    (countTabD k 1).val (Tele.root s) = countDs k s 1 := by
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  fin_cases k <;>
  simp [countTabD, countDs, head, headD, phiD, Tele.slope, c₀, c₁, Tele.Coef.val, Rows.val₁, p, q,
      e₁, e₂, e₃] <;>
    generalize Tele.root s = x at * <;> (try rw [e₀]) <;> (try field_simp) <;> first | ring1 |
      exact .inl (by ring1)

theorem count_tabD₂ (hs : 0 < s) (k : Fin 40) :
    (countTabD k 2).val (Tele.root s) = countDs k s 2 := by
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  fin_cases k <;>
  simp [countTabD, countDs, head, headD, phiD, Tele.slope, c₀, c₁, Tele.Coef.val, Rows.val₁, p, q,
      e₁, e₂, e₃] <;>
    generalize Tele.root s = x at * <;> (try rw [e₀]) <;> (try field_simp) <;> first | ring1 |
      exact .inl (by ring1)

theorem count_tabD₃ (hs : 0 < s) (k : Fin 40) :
    (countTabD k 3).val (Tele.root s) = countDs k s 3 := by
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  fin_cases k <;>
  simp [countTabD, countDs, head, headD, phiD, Tele.slope, c₀, c₁, Tele.Coef.val, Rows.val₁, p, q,
      e₁, e₂, e₃] <;>
    generalize Tele.root s = x at * <;> (try rw [e₀]) <;> (try field_simp) <;> first | ring1 |
      exact .inl (by ring1)

theorem count_tabD₄ (hs : 0 < s) (k : Fin 40) :
    (countTabD k 4).val (Tele.root s) = countDs k s 4 := by
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
  fin_cases k <;>
  simp [countTabD, countDs, head, headD, phiD, Tele.slope, c₀, c₁, Tele.Coef.val, Rows.val₁, p, q,
      e₁, e₂, e₃] <;>
    generalize Tele.root s = x at * <;> (try rw [e₀]) <;> (try field_simp) <;> first | ring1 |
      exact .inl (by ring1)

theorem count_tabD (hs : 0 < s) (k : Fin 40) (i : Fin 5) :
    (countTabD k i).val (Tele.root s) = countDs k s i := by
  fin_cases i
  · exact count_tabD₀ hs k
  · exact count_tabD₁ hs k
  · exact count_tabD₂ hs k
  · exact count_tabD₃ hs k
  · exact count_tabD₄ hs k

end Ends
end
end QED.ChainPilot.Twin.Space
end
