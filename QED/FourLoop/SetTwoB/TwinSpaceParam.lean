/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The parametric integrands as Gaussian integrals over two momenta

The parameters are ordered `(α, γ, β, a, b)`: first line, common line, second line, first photon,
second photon. This is the order of the simplex coordinates of the crossed and corner graphs; the
ladder and self-energy graphs have no second line.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.TwoLoop.UnitLGraphReduce QED.TwoLoop.UnitSCReduce QED.TwoLoop.UnitXGraph
open QED.ChainProof.SetCRegDisp QED.ChainProof.SetCUnitM
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
namespace QED.ChainPilot.Twin.Space
noncomputable section

/-- The open orthant. -/
def orthant (n : ℕ) : Set (Fin n → ℝ) := {p | ∀ i, 0 < p i}

/-- Four parameters as five, without the second line. -/
def wide (w : Fin 4 → ℝ) : Fin 5 → ℝ := ![w 0, w 1, 0, w 2, w 3]

/-! ### Gaussian integrals -/

/-- The exponent `α A + γ C + β B + a k² + b l²`. -/
def phase (p : Fin 5 → ℝ) (x : Letters) : ℂ :=
  p 0 * lineA x + p 1 * lineC x + p 2 * lineB x + p 3 * x 0 + p 4 * x 1

/-- The normalized Gaussian integral of a product of letters. -/
def gaussian (l : List (Fin 5)) (p : Fin 5 → ℝ) : ℂ :=
  ((π ^ 4)⁻¹ : ℝ) * ∫ k : Vec4 × Vec4, mono l (letters k) * Complex.exp (-phase p (letters k))

/-- The five coefficients of the exponent in the letters `k², l², 2 k.l, 2 i k.n, 2 i l.n`. -/
def coefficient (p : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![p 0 + p 1 + p 3, p 2 + p 1 + p 4, p 1, p 0 + p 1, p 2 + p 1]

/-- The determinant of the quadratic form. -/
def det₂ (u : Fin 5 → ℝ) : ℝ := u 0 * u 1 - u 2 ^ 2
/-- The adjugate form at the linear coefficients. -/
def adj₂ (u : Fin 5 → ℝ) : ℝ := u 1 * u 3 ^ 2 - 2 * u 2 * u 3 * u 4 + u 0 * u 4 ^ 2

/-- The exponent after completing the square. -/
def energy (p : Fin 5 → ℝ) : ℝ := adj₂ (coefficient p) / det₂ (coefficient p)

/-- First derivatives of the determinant. -/
def detD (u : Fin 5 → ℝ) : Fin 5 → ℝ := ![u 1, u 0, -(2 * u 2), 0, 0]
/-- Second derivatives of the determinant. -/
def detE : Fin 5 → Fin 5 → ℝ :=
  ![![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 0, -2, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]
/-- First derivatives of the adjugate form. -/
def adjD (u : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![u 4 ^ 2, u 3 ^ 2, -(2 * u 3 * u 4), 2 * (u 1 * u 3 - u 2 * u 4), 2 * (u 0 * u 4 - u 2 * u 3)]
/-- Second derivatives of the adjugate form. -/
def adjE (u : Fin 5 → ℝ) : Fin 5 → Fin 5 → ℝ :=
  ![![0, 0, 0, 0, 2 * u 4], ![0, 0, 0, 2 * u 3, 0], ![0, 0, 0, -(2 * u 4), -(2 * u 3)],
    ![0, 2 * u 3, -(2 * u 4), 2 * u 1, -(2 * u 2)], ![2 * u 4, 0, -(2 * u 3), -(2 * u 2), 2 * u 0]]
/-- Third derivatives of the adjugate form. -/
def adjF : Fin 5 → Fin 5 → Fin 5 → ℝ :=
  ![![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 2]],
    ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 2, 0], ![0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, -2], ![0, 0, 0, -2, 0]],
    ![![0, 0, 0, 0, 0], ![0, 0, 0, 2, 0], ![0, 0, 0, 0, -2], ![0, 2, 0, 0, 0], ![0, 0, -2, 0, 0]],
    ![![0, 0, 0, 0, 2], ![0, 0, 0, 0, 0], ![0, 0, 0, -2, 0], ![0, 0, -2, 0, 0], ![2, 0, 0, 0, 0]]]

/-- The first cumulants: minus the logarithmic derivatives of `det⁻² exp (-adj/det)`. -/
def cum₁ (u : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  2 * detD u i / det₂ u + adjD u i / det₂ u - adj₂ u * detD u i / det₂ u ^ 2

/-- The second cumulants. -/
def cum₂ (u : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
  -(2 * detE i j / det₂ u - 2 * detD u i * detD u j / det₂ u ^ 2 + adjE u i j / det₂ u -
    (adjD u i * detD u j + adjD u j * detD u i + adj₂ u * detE i j) / det₂ u ^ 2 +
    2 * adj₂ u * detD u i * detD u j / det₂ u ^ 3)

/-- The third cumulants. -/
def cum₃ (u : Fin 5 → ℝ) (i j l : Fin 5) : ℝ :=
  -(2 * (detE i j * detD u l + detE i l * detD u j + detE j l * detD u i)) / det₂ u ^ 2 +
    4 * detD u i * detD u j * detD u l / det₂ u ^ 3 + adjF i j l / det₂ u -
    (adjE u i j * detD u l + adjE u i l * detD u j + adjE u j l * detD u i +
      adjD u i * detE j l + adjD u j * detE i l + adjD u l * detE i j) / det₂ u ^ 2 +
    2 * (adjD u i * detD u j * detD u l + adjD u j * detD u i * detD u l +
      adjD u l * detD u i * detD u j +
      adj₂ u * (detE i j * detD u l + detE i l * detD u j + detE j l * detD u i)) / det₂ u ^ 3 -
    6 * adj₂ u * detD u i * detD u j * detD u l / det₂ u ^ 4

/-- The normalized moments of at most three letters. -/
def moment (l : List (Fin 5)) (u : Fin 5 → ℝ) : ℝ :=
  match l with
  | [] => 1
  | [i] => cum₁ u i
  | [i, j] => cum₁ u i * cum₁ u j + cum₂ u i j
  | [i, j, l] => cum₁ u i * cum₁ u j * cum₁ u l + cum₂ u i j * cum₁ u l +
      cum₂ u i l * cum₁ u j + cum₂ u j l * cum₁ u i + cum₃ u i j l
  | _ => 0

/-- The imaginary displacement of the two momenta which completes the square. -/
def shift₁ (u : Fin 5 → ℝ) : ℝ := (u 1 * u 3 - u 2 * u 4) / det₂ u
/-- The displacement of the second momentum. -/
def shift₂ (u : Fin 5 → ℝ) : ℝ := (u 0 * u 4 - u 2 * u 3) / det₂ u

/-- The letters at the momenta displaced by `-i κ n` and `-i μ n`. -/
def tilt (κ μ : ℝ) (x : Letters) : Letters :=
  ![x 0 - κ * x 3 - κ ^ 2, x 1 - μ * x 4 - μ ^ 2, x 2 - μ * x 3 - κ * x 4 - 2 * κ * μ,
    x 3 + 2 * κ, x 4 + 2 * μ]

/-! ### Parameter densities -/

/-- The parameter density of `A⁻ⁿ`; a missing line has `n = 0`. -/
def slot (n : ℕ) (x : ℝ) : ℝ := if n = 0 then 1 else x ^ (n - 1) / (n - 1).factorial

/-- The parameter density of the three electron lines. -/
def load (T : Term) (p : Fin 5 → ℝ) : ℝ := slot T.i (p 0) * slot T.k (p 1) * slot T.j (p 2)

/-- The parametric form of a list of terms. -/
def lift (G : List Term) (p : Fin 5 → ℝ) : ℂ :=
  (G.map fun T => (T.rows.map fun r => (r.1 : ℂ) * (load T p * gaussian r.2 p)).sum).sum

/-- The polynomial part of the parametric form. -/
def symbol (G : List Term) (p : Fin 5 → ℝ) : ℝ :=
  (G.map fun T => (T.rows.map fun r =>
    (r.1 : ℝ) * (load T p * moment r.2 (coefficient p))).sum).sum / det₂ (coefficient p) ^ 2

/-- The two photon factors. -/
def pairDrop (a x b y : ℝ) (p : Fin 5 → ℝ) : ℝ := drop a x (p 3) * drop b y (p 4)

/-! ### The integrands of the four graphs on the orthant -/

/-- The ladder graph. -/
def coreL (w : Fin 4 → ℝ) : ℝ :=
  w 0 * w 1 * (w 2 * gQ (w 0) (w 1) (w 2) (w 3) / (2 * gU (w 0) (w 1) (w 2) (w 3) ^ 5) +
    w 2 * (9 * gc (w 1) (w 3) + ga (w 0) (w 1) (w 3)) / (2 * gU (w 0) (w 1) (w 2) (w 3) ^ 4))

/-- The self-energy graph. -/
def coreS (w : Fin 4 → ℝ) : ℝ := w 0 ^ 2 / 2 * (selfCoef1 w + selfCoef2 w)

/-- The corner graph. -/
def coreC (q : Fin 5 → ℝ) : ℝ :=
  q 0 * (gCW (q 0) (q 1) (q 2) (q 4) * gCM1 (q 0) (q 0 / 2) (q 1) (q 2) (q 3) (q 4) /
      (2 * gCU (q 0) (q 1) (q 2) (q 3) (q 4) ^ 6) -
    gCM2 (q 0) (q 0 / 2) (q 1) (q 2) (q 3) (q 4) / (2 * gCU (q 0) (q 1) (q 2) (q 3) (q 4) ^ 5))

/-- The crossed graph. -/
def coreX (z : Fin 5 → ℝ) : ℝ :=
  z 1 * gPsi1 (z 0) (z 1 / 2) (z 1) (z 2) (z 3) (z 4) /
      (2 * gXU (z 0) (z 1) (z 2) (z 3) (z 4) ^ 6) -
    z 1 * gPsi2 (z 0) (z 1 / 2) (z 1) (z 2) (z 3) (z 4) /
      (2 * gXU (z 0) (z 1) (z 2) (z 3) (z 4) ^ 5)
end
end QED.ChainPilot.Twin.Space
end
