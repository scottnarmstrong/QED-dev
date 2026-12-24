/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDom
public import QED.ThreeLoopE.SetEF2bBare

/-!
# The counterterm density of set (e)

`ctDens d a` is the polynomial `setECtDR d` with every value replaced by its density in the photon
Schwinger parameters, the factors of a product in separate photons. It is defined for complex `d`.

* One factor is the electron integral of one Gaussian integrand `ctInt`: a monomial, `gGauss`, and
  the numerator of all labels, lifted to common powers `ν`, as a polynomial in the means and the
  half covariances. The one- and two-loop lines are written with three loops; each additional loop
  has the single line `k²` with parameter `1`.
* The labels are those of the certificate targets and the scaleless labels `ct…Rem`, of value `0`,
  for general `d`. At `d = 4` they are needed for the integrability at small photon parameters.
* `ctOne`, `ctTwo` are the factors, and `ctF₁, ctS₁, ctF₁', ctS₁', ctF₂, ctS₂` the densities of
  the constants `f₁, s, f₁', s', f₂, s₂` of `setECtDR`.
-/

@[expose] public section

open QED.Algebra.IBPCert QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.SetECert QED.ThreeLoopE.SetEF3c
open QED.ChainProof.SetEThree QED.ChainProof.SetECrossDom

namespace QED.ThreeLoopE

/-! ### The lines -/

/-- The momenta `k₁; k₂, k₃; p + k₁` of `f1a`, with two additional loops. -/
def ctLine1 : Fin 9 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], 0, 0, 0, 0, 0]

/-- The coefficients of `p` in the lines of `f1a`. -/
def ctExt1 : Fin 9 → ℤ := ![0, 0, 0, 1, 0, 0, 0, 0, 0]

/-- The momenta `k₁, k₂; k₃; p + k₁, p + k₁ + k₂, p + k₂` of `f2a`, with one additional loop. -/
def ctLine2a : Fin 9 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, 0], ![0, 1, 0], 0, 0, 0]

/-- The coefficients of `p` in the lines of `f2a`. -/
def ctExt2a : Fin 9 → ℤ := ![0, 0, 0, 1, 1, 1, 0, 0, 0]

/-- The momenta `k₁, k₂; k₃; p + k₁, p + k₁ + k₂` of `f2b` and its numerator line `k₁ + k₂`, with
one additional loop. -/
def ctLine2b : Fin 9 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, 0], ![1, 1, 0], 0, 0, 0]

/-- The coefficients of `p` in the lines of `f2b`. -/
def ctExt2b : Fin 9 → ℤ := ![0, 0, 0, 1, 1, 0, 0, 0, 0]

/-- The labels `(n₁, n₂)` of `f1a` on the lines `ctLine1`. -/
def ctPad1 (T : LinComb) : LinComb :=
  T.map fun t => ([t.1.getD 0 0, 0, 0, t.1.getD 1 0, 0, 0, 0, 0, 0], t.2)

/-- The labels `(n₁, …, n₅)` of `f2a` and `f2b` on the lines `ctLine2a` and `ctLine2b`. -/
def ctPad2 (T : LinComb) : LinComb :=
  T.map fun t => ([t.1.getD 0 0, t.1.getD 1 0, 0, t.1.getD 2 0, t.1.getD 3 0, t.1.getD 4 0,
    0, 0, 0], t.2)

/-! ### The scaleless labels -/

/-- The scaleless labels of `f1aV0tTarget`. -/
def ctF1aV0tRem : LinComb := [([1, 0], [8, -4])]

/-- The scaleless labels of `f1aV0pTarget`. -/
def ctF1aV0pRem : LinComb := [([1, 0], [0, 16, -16, 4])]

/-- The scaleless labels of `f1aS0Target`. -/
def ctF1aS0Rem : LinComb := [([1, 0], [2, -1])]

/-- The scaleless labels of `f2aV0tTarget`. -/
def ctF2aV0tRem : LinComb := [([0, 1, 0, 2, 0], [0, -8, 4]), ([0, 1, 2, 0, 0], [-16, 8]),
  ([1, 0, 0, 0, 2], [-16, 8]), ([1, 0, 0, 2, 0], [0, -8, 4]), ([1, 1, 0, 0, 1], [32, -16]),
  ([1, 1, 0, 0, 2], [32, -16]), ([1, 1, 1, 0, 0], [32, -16]), ([1, 1, 2, 0, 0], [32, -16])]

/-- The scaleless labels of `f2aV0pTarget`. -/
def ctF2aV0pRem : LinComb := [([0, 1, 0, 2, 0], [0, 0, -16, 16, -4]),
  ([0, 1, 2, 0, 0], [0, -32, 32, -8]), ([1, 0, 0, 0, 2], [0, -32, 32, -8]),
  ([1, 0, 0, 2, 0], [0, 0, -16, 16, -4]), ([1, 1, 0, 0, 1], [0, 64, -64, 16]),
  ([1, 1, 0, 0, 2], [192, -192, 48]), ([1, 1, 1, 0, 0], [0, 64, -64, 16]),
  ([1, 1, 2, 0, 0], [192, -192, 48])]

/-- The scaleless labels of `f2aS0Target`. -/
def ctF2aS0Rem : LinComb := [([1, 1, 0, 0, 1], [4, -2]), ([1, 1, 1, 0, 0], [4, -2])]

/-- The scaleless labels of `f2aV1pTarget`. -/
def ctF2aV1pRem : LinComb := [([0, 1, 0, 3, 0], [0, 0, -64, 64, -16]),
  ([0, 1, 3, 0, 0], [0, -128, 128, -32]), ([1, 0, 0, 0, 3], [0, -128, 128, -32]),
  ([1, 0, 0, 3, 0], [0, 0, -64, 64, -16]), ([1, 1, 0, 0, 2], [0, 192, -192, 48]),
  ([1, 1, 0, 0, 3], [768, -768, 192]), ([1, 1, 2, 0, 0], [0, 192, -192, 48]),
  ([1, 1, 3, 0, 0], [768, -768, 192])]

/-- The scaleless labels of `f2bV0pTarget`. -/
def ctF2bV0pRem : LinComb := [([-1, 1, 3, 0, 0], [0, 64, -96, 48, -8]),
  ([0, 1, 2, 0, 0], [0, -96, 144, -72, 12]), ([0, 1, 3, 0, 0], [-384, 640, -352, 64]),
  ([1, 1, 2, 0, 0], [128, -128, 32])]

/-- The scaleless labels of `f2bV1pTarget`. -/
def ctF2bV1pRem : LinComb := [([-1, 1, 4, 0, 0], [0, 384, -576, 288, -48]),
  ([0, 1, 3, 0, 0], [0, -576, 832, -400, 64]), ([0, 1, 4, 0, 0], [-2304, 3840, -2112, 384]),
  ([1, 1, 2, 0, 0], [-256, 448, -288, 80, -8]), ([1, 1, 3, 0, 0], [256, 0, -192, 64])]

/-! ### One factor -/

/-- The numerator of the labels `T`, lifted to the powers `ν`, in the means and half covariances. -/
noncomputable def ctNum (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (ν : List ℤ) (T : LinComb) :
    MvPolynomial (Fin 10) ℤ :=
  (T.map fun t => MvPolynomial.C (sgT t.1) * gDim t.2 * gOpPow L e (gPow ν t.1)).sum

/-- **The integrand** of the labels `T`, lifted to the powers `ν`, without `1 / ∏ Γ(νᵢ)`. -/
noncomputable def ctInt {n : ℕ} (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (ν : List ℤ)
    (T : LinComb) (d : ℂ) (α : Fin n → ℝ) : ℂ :=
  (∏ i, (α i : ℂ) ^ (ν.getD i 0 - 1).toNat) * gGauss L e d (extT α) *
    MvPolynomial.aeval (gPt L e d (extT α)) (ctNum L e ν T)

/-- `∏ 1 / Γ(νᵢ)`. -/
noncomputable def ctFac (ν : List ℤ) : ℂ :=
  (ν.map fun k => (((k - 1).toNat.factorial : ℂ))⁻¹).prod

/-- **A one-loop factor**: labels `T` of `f1a`, lifted to the powers `(1, m)`, at the photon
parameter `x`. -/
noncomputable def ctOne (m : ℤ) (T : LinComb) (d : ℂ) (x : ℝ) : ℂ :=
  ctFac [m] * eInt (q := 1) (ctInt ctLine1 ctExt1 [1, 0, 0, m] (ctPad1 T) d) ![x, 1, 1]

/-- The part of `f2a` of a two-loop factor, lifted to the powers `(1, 1, m, m, m)`. -/
noncomputable def ctTwoA (m : ℤ) (T : LinComb) (d : ℂ) (x y : ℝ) : ℂ :=
  ctFac [m, m, m] *
    eInt (q := 3) (ctInt ctLine2a ctExt2a [1, 1, 0, m, m, m] (ctPad2 T) d) ![x, y, 1]

/-- The part of `f2b` of a two-loop factor, lifted to the powers `(1, 1, m, m')`. -/
noncomputable def ctTwoB (m m' : ℤ) (T : LinComb) (d : ℂ) (x y : ℝ) : ℂ :=
  ctFac [m, m'] * eInt (q := 2) (ctInt ctLine2b ctExt2b [1, 1, 0, m, m'] (ctPad2 T) d) ![x, y, 1]

/-! ### The densities of the constants and of the skeletons -/

/-- The density of `f₁`. -/
noncomputable def ctF₁ (d : ℂ) (x : ℝ) : ℂ := ctOne 2 (f1aV0tTarget ++ ctF1aV0tRem) d x / 8

/-- The density of `f₁'`. -/
noncomputable def ctF₁' (d : ℂ) (x : ℝ) : ℂ := ctOne 3 f1aV1tTarget d x / 8

/-- The density of `s`. -/
noncomputable def ctS₁ (d : ℂ) (x : ℝ) : ℂ := ctOne 1 (f1aS0Target ++ ctF1aS0Rem) d x / 2

/-- The density of `s'`. -/
noncomputable def ctS₁' (d : ℂ) (x : ℝ) : ℂ := ctOne 2 f1aS1Target d x / 2

/-- The density of `f₂`. -/
noncomputable def ctF₂ (d : ℂ) (x y : ℝ) : ℂ := (ctTwoA 2 (f2aV0tTarget ++ ctF2aV0tRem) d x y +
  ctTwoB 3 2 (f2bV0tTarget ++ F2bBare.v0tCompletion) d x y) / 8

/-- The density of `s₂`. -/
noncomputable def ctS₂ (d : ℂ) (x y : ℝ) : ℂ := (ctTwoA 1 (f2aS0Target ++ ctF2aS0Rem) d x y +
  ctTwoB 2 1 (f2bS0Target ++ F2bBare.s0Completion) d x y) / 2

/-- The density of the one-loop form factor. -/
noncomputable def ctV0One (d : ℂ) (x : ℝ) : ℂ := ctOne 2 (f1aV0pTarget ++ ctF1aV0pRem) d x

/-- The density of the one-loop form factor with one mass insertion. -/
noncomputable def ctV1One (d : ℂ) (x : ℝ) : ℂ := ctOne 3 f1aV1pTarget d x

/-- The density of the one-loop form factor with two mass insertions. -/
noncomputable def ctV2One (d : ℂ) (x : ℝ) : ℂ := ctOne 4 f1aV2pTarget d x

/-- The density of the two-loop form factor. -/
noncomputable def ctV0Two (d : ℂ) (x y : ℝ) : ℂ := ctTwoA 2 (f2aV0pTarget ++ ctF2aV0pRem) d x y +
  ctTwoB 3 2 (f2bV0pTarget ++ ctF2bV0pRem) d x y

/-- The density of the two-loop form factor with one mass insertion. -/
noncomputable def ctV1Two (d : ℂ) (x y : ℝ) : ℂ := ctTwoA 3 (f2aV1pTarget ++ ctF2aV1pRem) d x y +
  ctTwoB 4 3 (f2bV1pTarget ++ ctF2bV1pRem) d x y

/-- **The counterterm density of set (e)** in dimension `d` at the photon parameters `a`: the sum of
products `setECtDR`, the factors of each product in separate photons. -/
noncomputable def ctDens (d : ℂ) (a : Fin 3 → ℝ) : ℂ :=
  -(ctS₁ d (a 0) * ctV1Two d (a 1) (a 2)) - ctF₁ d (a 0) * ctV0Two d (a 1) (a 2)
    - ctF₂ d (a 0) (a 1) * ctV0One d (a 2) - ctS₂ d (a 0) (a 1) * ctV1One d (a 2)
    + ctS₁ d (a 0) * ctS₁' d (a 1) * ctV1One d (a 2) + ctS₁ d (a 0) * ctS₁ d (a 1) * ctV2One d (a 2)
    + ctF₁ d (a 0) * ctS₁ d (a 1) * ctV1One d (a 2)
    + (ctF₁ d (a 0) * ctF₁ d (a 1) + ctS₁ d (a 0) * ctF₁' d (a 1)) * ctV0One d (a 2)

end QED.ThreeLoopE

end
