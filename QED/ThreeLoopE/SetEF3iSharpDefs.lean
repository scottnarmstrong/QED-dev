/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussLift
public import QED.ThreeLoopE.SetEGaussRun
public import QED.ThreeLoopE.SetECertF3iData1
public import QED.ThreeLoopE.SetETraceCompletionHIJ
public import QED.ThreeLoopE.SetEInterior
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The parametric data of the family f3i, with sharp damping

The family f3i has the photon lines `0, 1, 2` and the electron lines `3, 4, 5, 6`, with the powers
`ν = (1, 1, 1, 3, 2, 2, 2)` (`iNu`) after the labels have been lifted to common powers. The
conventions are those of `QED.ThreeLoopE.SetEGaussLift`: `Dᵢ = ℓᵢ² - 2 εᵢ ℓᵢ·p` with
`ℓᵢ = Σₐ iLine i a • kₐ`, `εᵢ = iExt i` and `p² = -1`.

**Forest.** The ultraviolet blocks are the vertex blocks `A = {2, 5, 6}` (loop `k₃`) and
`B = {1, 4, 5}` (loop `k₂`) and the two-loop self-energy block `P = {1, 2, 4, 5, 6}` (loops
`k₂, k₃`). The soft term `C` belongs to the photon `0`, with the electron line `3`. The twelve
elements are `u` and `u C` with `u` in `{1, A, B, P, PA, PB}` (`IBlk` and a truth value).

**Terms.** For the element `(u, c)`
* `iLineX u c` are the lines with the momenta outside a block, and for `c` the soft momentum `k₁`
  on the lines `4, 5, 6`, set to zero;
* `iUX u c` is the determinant of their quadratic form, the product of the exact block polynomials;
* the exponent `iEX u c` is the on-shell exponent of the lines outside the ultraviolet blocks plus
  the sum of the photon parameters inside them (sharp damping, D-70); `C` has no damping;
* `iTop u` is the leading coefficient of the numerator along `u`. The leading part along `P` is taken
  first, then that along `A` or `B`. The two-loop block `P` keeps its sharp mass: there is no
  on-shell row in this family;
* a self-energy block depends on the outer momentum at leading order. Therefore the leading
  coefficient along `P` is evaluated at the shifted point `iShift`: with `Y₂, Y₃` the fractions of
  the block, the means and covariances of `k₂, k₃` with the outside are those of `-Y (k₁ - p)`;
* `C` replaces a numerator `n` by `E[D₃] / 2` times its coefficient of `s₁ ^ 1 c₁₁ ^ 0` at the soft
  point (`iSoftNum`).

`iSharp d = Σ (-1) ^ |S| T_S`. The definition is explained in `plans/f3idef/DEF.md`.

**Not verified in Lean.** At `d ≠ 4` the numerator uses
`QED.ThreeLoopE.SetETrace.f3iScalelessCompletion`, a table from computer algebra; its relation to a
trace is proved only at `d = 4`. The family constant `iConst` is derived by hand.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3i

open MvPolynomial QED.Algebra.IBPCert SetEGauss

/-! ### Lines and numerator -/

/-- The powers of the seven lines. -/
def iNu : Fin 7 → ℕ := ![1, 1, 1, 3, 2, 2, 2]

/-- The loop momentum `ℓᵢ` of each of the nine denominators, in terms of `k₁, k₂, k₃`. -/
def iLine : Fin 9 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, 0], ![1, 1, 1], ![1, 0, 1],
    ![1, 1, 0], ![1, 0, 1]]

/-- The coefficient `εᵢ` of the external momentum on each line. -/
def iExt : Fin 9 → ℤ := ![0, 0, 0, 1, 1, 1, 1, 0, 0]

/-- The seven parameters, with zeros on the two numerator-only denominators. -/
def iPad (α : Fin 7 → ℝ) : Fin 9 → ℝ := ![α 0, α 1, α 2, α 3, α 4, α 5, α 6, 0, 0]

/-- The powers to which the labels are lifted, as a list. -/
def iNuL : List ℤ := [1, 1, 1, 3, 2, 2, 2, 0, 0]

/-- The labels of the full numerator (times 48): the certificate target and the scaleless labels. -/
noncomputable def iLabels : LinComb := SetECert.f3iTarget ++ SetETrace.f3iScalelessCompletion

/-- The sign `(-1) ^ Σ tᵢ` between the denominators of the certificate and the `Dᵢ`. -/
def iLiftSign (t : List ℤ) : ℤ := if t.sum % 2 = 0 then 1 else -1

/-- **The lifted numerator after Gaussian integration**, a polynomial in the means
`s₁, s₂, s₃`, the covariances `c₁₁, c₁₂, c₁₃, c₂₂, c₂₃, c₃₃` and the dimension. -/
noncomputable def iNum : MvPolynomial (Fin 10) ℤ :=
  (iLabels.map fun t => C (iLiftSign t.1) * gDim t.2 * gOpPow iLine iExt (gPow iNuL t.1)).sum

/-! ### The forest -/

/-- The ultraviolet parts of the forest elements of f3i. -/
inductive IBlk
  | one | a | b | p | pa | pb
  deriving DecidableEq

/-- The number of blocks. -/
def IBlk.card : IBlk → ℕ
  | .one => 0
  | .a | .b | .p => 1
  | .pa | .pb => 2

/-- Whether the block `P` occurs. -/
def IBlk.hasP : IBlk → Bool
  | .p | .pa | .pb => true
  | _ => false

/-- The lines of the graph in which the blocks of `u` are contracted, with the momenta outside a
block set to zero on its lines. If `c` is true, the soft momentum `k₁` is also set to zero on the
lines `4, 5, 6`; this gives the same lines as the contraction of `P`. -/
def iLineX : IBlk → Bool → Fin 9 → Fin 3 → ℤ
  | .one, false => iLine
  | .a, false => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, 0], ![0, 0, 1],
      ![0, 0, 1], ![1, 1, 0], ![1, 0, 1]]
  | .b, false => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ![0, 1, 0],
      ![1, 0, 1], ![1, 1, 0], ![1, 0, 1]]
  | .one, true | .p, _ => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![0, 1, 0],
      ![0, 1, 1], ![0, 0, 1], ![1, 1, 0], ![1, 0, 1]]
  | .a, true | .pa, _ => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![0, 1, 0],
      ![0, 0, 1], ![0, 0, 1], ![1, 1, 0], ![1, 0, 1]]
  | .b, true | .pb, _ => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![0, 1, 0],
      ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 0, 1]]

/-- The coefficients `εᵢ` that enter the means: zero on the lines of the vertex block of `u`. The
lines of `P` keep them, since the fractions of `P` enter its leading coefficient. -/
def iExtM : IBlk → Fin 9 → ℤ
  | .one | .p => iExt
  | .a | .pa => ![0, 0, 0, 1, 1, 0, 0, 0, 0]
  | .b | .pb => ![0, 0, 0, 1, 0, 0, 1, 0, 0]

/-- The coefficients `εᵢ` that enter the exponent: zero on the lines of every block of `u`. -/
def iExtE : IBlk → Fin 9 → ℤ
  | .one => iExt
  | .a => ![0, 0, 0, 1, 1, 0, 0, 0, 0]
  | .b => ![0, 0, 0, 1, 0, 0, 1, 0, 0]
  | .p | .pa | .pb => ![0, 0, 0, 1, 0, 0, 0, 0, 0]

/-- The sum of the photon parameters inside the blocks of `u`. -/
def iDamp : IBlk → (Fin 7 → ℝ) → ℝ
  | .one, _ => 0
  | .a, α => α 2
  | .b, α => α 1
  | .p, α | .pa, α | .pb, α => α 1 + α 2

/-- The first Symanzik polynomial of `(u, c)`: the product of those of its parts. -/
def iUX (u : IBlk) (c : Bool) (α : Fin 7 → ℝ) : ℝ := gU (iLineX u c) (iPad α)

/-- **The exponent of `(u, c)`**: on-shell outside the ultraviolet blocks, the photon parameters
inside. -/
noncomputable def iEX (u : IBlk) (c : Bool) (α : Fin 7 → ℝ) : ℝ :=
  gF (iLineX u c) (iExtE u) (iPad α) / iUX u c α + iDamp u α

/-! ### Numerators -/

/-- The weight that counts the covariance `c₃₃` of the block `A`. -/
def iWtA : Fin 10 → ℕ := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

/-- The weight that counts the covariance `c₂₂` of the block `B`. -/
def iWtB : Fin 10 → ℕ := ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0]

/-- The weight that counts the covariances `c₂₂, c₂₃, c₃₃` of the block `P`. -/
def iWtP : Fin 10 → ℕ := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0]

/-- **The leading coefficient of the numerator along the blocks of `u`**, first along `P`. -/
noncomputable def iTop : IBlk → MvPolynomial (Fin 10) ℤ
  | .one => iNum
  | .a => weightedHomogeneousComponent iWtA 3 iNum
  | .b => weightedHomogeneousComponent iWtB 3 iNum
  | .p => weightedHomogeneousComponent iWtP 4 iNum
  | .pa => weightedHomogeneousComponent iWtA 3 (weightedHomogeneousComponent iWtP 4 iNum)
  | .pb => weightedHomogeneousComponent iWtB 3 (weightedHomogeneousComponent iWtP 4 iNum)

/-- The means and covariances of the contracted graph of `(u, c)`. Where `P` or `C` is present the
second and third means are the fractions `Y₂, Y₃` of the block `{1, 2, 4, 5, 6}`. -/
noncomputable def iPt (u : IBlk) (c : Bool) (d : ℂ) (α : Fin 7 → ℝ) : Fin 10 → ℂ :=
  gPt (iLineX u c) (iExtM u) d (iPad α)

/-- The point at which a leading coefficient along `P` is evaluated: `k₂, k₃` have the means
`Y (1 - s₁)` and the covariances `-Y c₁₁` with `k₁`, and their own covariances are those of the
block. -/
noncomputable def iShift (q : Fin 10 → ℂ) : Fin 10 → ℂ :=
  ![q 0, q 1 * (1 - q 0), q 2 * (1 - q 0), q 3, -(q 1 * q 3), -(q 2 * q 3), q 6, q 7, q 8, q 9]

/-- The soft point `s₁ = 0`, `c₁₁ = 0` of `iShift q`. -/
noncomputable def iSoftPt (q : Fin 10 → ℂ) : Fin 10 → ℂ :=
  ![0, q 1, q 2, 0, 0, 0, q 6, q 7, q 8, q 9]

/-- **The one-soft operation `C`** on a numerator `n`: the mean `2 s₁ - s₁² + d c₁₁` of the soft
denominator `D₃`, times half the coefficient of `s₁ ^ 1 c₁₁ ^ 0`. The coefficient is the derivative
of `n` along `(1, -Y₂, -Y₃)` in the means, at the soft point. -/
noncomputable def iSoftNum (n : MvPolynomial (Fin 10) ℤ) (q : Fin 10 → ℂ) : ℂ :=
  (2 * q 0 - q 0 ^ 2 + q 9 * q 3) / 2 * (aeval (iSoftPt q) (pderiv 0 n) -
    q 1 * aeval (iSoftPt q) (pderiv 1 n) - q 2 * aeval (iSoftPt q) (pderiv 2 n))

/-- **The numerator of `(u, c)`.** -/
noncomputable def iNumer (u : IBlk) (c : Bool) (d : ℂ) (α : Fin 7 → ℝ) : ℂ :=
  bif c then iSoftNum (iTop u) (iPt u c d α)
  else bif u.hasP then aeval (iShift (iPt u c d α)) (iTop u) else aeval (iPt u c d α) (iTop u)

/-! ### The density -/

/-- **The term of the forest element `(u, c)`**, without its sign. -/
noncomputable def iTerm (u : IBlk) (c : Bool) (d : ℂ) (α : Fin 7 → ℝ) : ℂ :=
  (∏ i, (α i : ℂ) ^ (iNu i - 1)) * (iUX u c α : ℂ) ^ (-d / 2) * (Real.exp (-iEX u c α) : ℂ) *
    iNumer u c d α

/-- The part of the density with the soft element `c`: the forest `{1, A, B, P, PA, PB}`. -/
noncomputable def iUV (c : Bool) (d : ℂ) (α : Fin 7 → ℝ) : ℂ :=
  iTerm .one c d α - iTerm .a c d α - iTerm .b c d α - iTerm .p c d α + iTerm .pa c d α +
    iTerm .pb c d α

/-- **The subtracted density of f3i with sharp damping**, with the twelve forest elements
`{1, A, B, P, PA, PB} × {1, C}`. -/
noncomputable def iSharp (d : ℂ) (α : Fin 7 → ℝ) : ℂ := iUV false d α - iUV true d α

/-- The factor of f3i: `setEConst d` times the Schwinger factor `1 / (Γ(3) Γ(2) Γ(2) Γ(2)) = 1 / 2`,
which is not contained in `iTerm`. At `d = 4` it is `1 / 6144`, and this value is in Lean:
`QED.ChainProof.SetEThree.familyDiagLink_f3i` gives the value of the diagrams of f3i with this
factor and the density `iTerm .one false 4`. For other `d` it is derived by hand, and no theorem
assumes that derivation. -/
noncomputable def iConst (d : ℂ) : ℂ := SetEShp.setEConst d / 2

end QED.ThreeLoopE.SetEF3i
