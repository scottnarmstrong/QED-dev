/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceDecayFar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The numerators rewritten for nearly opposite momenta and for a large second momentum

Near `k + l = 0` the letters are `k²`, `(k + l)²`, `2 (k + l).k`, `2 i k.n` and `2 i (k + l).n`.
-/

@[expose] public section

namespace QED.ChainPilot.Twin.Space.Decay

/-- Term 1 of the ladder graph in the letters near equal momenta. -/
def ladderNear1 : Term := ⟨2, 0, 2, [(-4/3, [0, 1]), (-2/3, [0, 4, 4]), (-7/3, [0, 4]),
    (16/3, [0]), (-2/3, [1, 3, 3]), (-1/3, [1, 3]), (4/3, [1]), (1/3, [2, 2]), (2/3, [2, 3, 4]),
    (-1/3, [2, 3]), (5/3, [2, 4]), (-8/3, [2]), (-2/3, [3, 3]), (2/3, [3, 4]), (4/3, [4, 4]),
    (-2, [4])]⟩

/-- Term 1 of the self-energy graph in the letters near equal momenta. -/
def selfNear1 : Term := ⟨3, 0, 1, [(1/3, [0, 2]), (-2/3, [0, 3, 4]), (1/6, [0, 3]),
    (7/6, [0, 4]), (10/3, [0]), (2/3, [2, 3, 3]), (-4/3, [2, 3]), (2/3, [3, 3, 3]),
    (-1/6, [3, 3]), (-1/2, [3, 4])]⟩

/-- Term 2 of the self-energy graph in the letters near equal momenta. -/
def selfNear2 : Term := ⟨2, 0, 2, [(-1/3, [1, 3]), (2/3, [1]), (1/6, [2, 4]), (-1/3, [2]),
    (-1/6, [3, 4]), (1/6, [4, 4])]⟩

/-- Term 1 of the corner graph in the letters near equal momenta. -/
def cornerNear1 : Term := ⟨2, 1, 1, [(2/3, [0, 1]), (1/3, [0, 2]), (2/3, [0, 3, 4]),
    (-1/2, [0, 3]), (2/3, [0, 4, 4]), (-3, [0, 4]), (8/3, [0]), (1/3, [1, 3]), (-1/3, [2, 2]),
    (-2/3, [2, 3, 4]), (1/6, [2, 3]), (1/3, [2, 4]), (-2/3, [3, 3, 4]), (2/3, [3, 3])]⟩

/-- Term 2 of the corner graph in the letters near equal momenta. -/
def cornerNear2 : Term := ⟨2, 1, 2, [(-2/3, [0, 1]), (-1/3, [0, 2]), (-1/6, [0, 3, 4]),
    (-1/6, [0, 4, 4]), (-1/2, [1, 3, 3]), (4/3, [1, 3]), (1/2, [2, 2]), (1/2, [2, 3, 4]),
    (-1/3, [2, 3]), (-1/6, [3, 3, 4]), (1/3, [3, 4, 4])]⟩

/-- Term 3 of the corner graph in the letters near equal momenta. -/
def cornerNear3 : Term := ⟨2, 2, 1, [(2/3, [0, 0]), (-2/3, [0, 1]), (-1, [0, 2]),
    (1/6, [0, 3, 3]), (-1/2, [0, 3, 4]), (2/3, [0, 3]), (-1/6, [0, 4, 4]), (-1/2, [1, 3, 3]),
    (4/3, [1, 3]), (1/2, [2, 2]), (1/2, [2, 3, 4]), (-1, [2, 3]), (1/6, [3, 3, 3]),
    (-1/2, [3, 3, 4]), (1/3, [3, 4, 4])]⟩

/-- Term 1 of the cross graph in the letters near equal momenta. -/
def crossNear1 : Term := ⟨1, 1, 2, [(4/3, [0, 1]), (4/3, [0, 4, 4]), (-5, [0, 4]), (16/3, [0]),
    (-2/3, [1, 2]), (-7/6, [1, 4]), (2/3, [1]), (-2/3, [2, 4, 4]), (5/2, [2, 4]), (-8/3, [2]),
    (-2/3, [3, 3]), (2/3, [3, 4]), (-2/3, [4, 4, 4]), (5/3, [4, 4]), (-2, [4])]⟩

/-- Term 2 of the cross graph in the letters near equal momenta. -/
def crossNear2 : Term := ⟨2, 1, 2, [(-2/3, [0, 1]), (-1/2, [0, 4, 4]), (4/3, [0, 4]),
    (-1/3, [1, 2]), (-1/6, [1, 3, 3]), (-1/6, [1, 3, 4]), (1/2, [2, 2]), (1/2, [2, 3, 4]),
    (-1/3, [2, 4]), (1/3, [3, 3, 4]), (-1/6, [3, 4, 4])]⟩

/-- Term 3 of the cross graph in the letters near equal momenta. -/
def crossNear3 : Term := ⟨1, 2, 2, [(-2/3, [0, 1]), (-1/2, [0, 4, 4]), (4/3, [0, 4]),
    (2/3, [1, 1]), (-1, [1, 2]), (-1/6, [1, 3, 3]), (-1/2, [1, 3, 4]), (1/6, [1, 4, 4]),
    (2/3, [1, 4]), (1/2, [2, 2]), (1/2, [2, 3, 4]), (-1, [2, 4]), (1/3, [3, 3, 4]),
    (-1/2, [3, 4, 4]), (1/6, [4, 4, 4])]⟩

/-- The rows of the first self-energy term which are even in the second momentum. -/
def selfEven : Term := ⟨3, 0, 1, [(2/3, [0, 0]), (2/3, [0, 3, 3]), (-4/3, [0, 3]), (10/3, [0]),
    (2/3, [3, 3, 3]), (-2/3, [3, 3])]⟩

/-- The rows of the first self-energy term which are odd in the second momentum. -/
def selfOdd : Term := ⟨3, 0, 1, [(1/3, [0, 2]), (-2/3, [0, 3, 4]), (7/6, [0, 4]),
    (2/3, [2, 3, 3]), (-4/3, [2, 3]), (-1/2, [3, 4])]⟩

/-- The odd rows times the difference of the second square and the common line. -/
def selfOver : Term := ⟨3, 0, 1, [(-1/3, [0, 0, 2]), (2/3, [0, 0, 3, 4]), (-7/6, [0, 0, 4]),
    (-1/3, [0, 2, 2]), (-2/3, [0, 2, 3, 3]), (2/3, [0, 2, 3, 4]), (1, [0, 2, 3]),
    (-3/2, [0, 2, 4]), (2/3, [0, 3, 3, 4]), (2/3, [0, 3, 4, 4]), (-2/3, [0, 3, 4]),
    (-7/6, [0, 4, 4]), (-2/3, [2, 2, 3, 3]), (4/3, [2, 2, 3]), (-2/3, [2, 3, 3, 3]),
    (-2/3, [2, 3, 3, 4]), (4/3, [2, 3, 3]), (11/6, [2, 3, 4]), (1/2, [3, 3, 4]),
    (1/2, [3, 4, 4])]⟩

end QED.ChainPilot.Twin.Space.Decay
end
