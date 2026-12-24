/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussLift
public import QED.ThreeLoopE.SetEGaussRun
public import QED.ThreeLoopE.SetECertF3hData0
public import QED.ThreeLoopE.SetETraceCompletionHIJ
public import QED.ThreeLoopE.SetEF3hSharpTable
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# The density of f3h with sharp damping

The family f3h has the photon lines `0, 1, 2` and the electron lines `3, 4, 5`, with the powers
`ν = (1, 1, 1, 4, 2, 2)` (`fhNu`) after the labels have been lifted to common powers. The
conventions are those of `QED.ThreeLoopE.SetEGaussLift`: `Dᵢ = ℓᵢ² - 2 εᵢ ℓᵢ·p` with
`ℓᵢ = Σₐ fhLine i a • kₐ`, `εᵢ = fhExt i` and `p² = -1`.

**Forests** (rulings D-68, D-70). The ultraviolet blocks are the self-energy blocks `A = {1, 4}`
and `B = {2, 5}`. The soft letters are `C` (photon `0`), `D` (photons `0, 1`) and `E` (photons
`0, 2`). The 24 forests are `{1, A, B, AB} × {1, C, D, E, CD, CE}`.

**Block variables.** For a block with the photon parameter `a` and the electron parameter `e`,
`w = 1 / (a + e)`, `x = e / (a + e)` and `δ = a x`. The means over the inner loops at fixed outer
momentum `k` give polynomials in `w₁, x₁, w₂, x₂, D₀ = k², D₃ = k² + 2 k·p` (`SetEF3hSharpTable`)
against `exp (-α₀ D₀ - b D₃)`. Here `b = α₃` plus the `δ` of the blocks that are not contracted. The
remaining Gaussian mean of `D₀ ^ i D₃ ^ j` is `fhMom`, with `r = 1 / (α₀ + b)` and `y = b r`.

**Terms.**
* `1` (`fhBare`): the lift of the labels, a polynomial in means and covariances as for f3d.
* `A`, `B`, `AB` (`fhNumUv`): with `f = 2 + (d² - 4) x / 2`, `ρ = x (2 - x) (2 + (d - 2) x)`, the
  subtraction along a block is `Δ (w f + ρ) exp (-e² w) + w (N₁ - Δ f) exp (-a)`. `N₁` is the
  coefficient of `w` and `Δ` the true mass insertion.
* `C`, `CA`, `CB`, `CAB`: `T_C` of the four terms above. `T_C` keeps the soft orders at most two,
  where `D₀` counts two and `D₃` one, after the expansion of `exp (-δ D₃)` (`fhMomC`). Single terms
  have lower orders, which cancel in the sum only. The sharp factors stand outside.
* `D` stands for `D - BD`, that is `T_D` of `(1 - T_B) N`. It is the lift of the soft label
  `D₃⁻³ D₄⁻¹` with exact denominators, times a polynomial of the hard block `B` (`fhNumD`).
* `CD` is `T_C` of this term as it stands, and not the product of the leading coefficients.
* `AD` stands for `AD - ABD`: `T_D` of the on-shell row of `A`. It is the soft row label, `D₃⁻³`
  times `D₄⁻¹` with the block `A` on shell (`fhNumAD`). The sharp part of `A` contains `exp (-α₁)`
  and takes no soft letter. `CAD` is `T_C` of it and equals it, so the pair cancels
  (`SetEF3hSharpLift`).
* `E`, `CE`, `BE`, `CBE` are the images of `D`, `CD`, `AD`, `CAD` under the exchange of the blocks.

`fhSharp d` is the signed sum. This file contains only definitions. The tables and, at `d ≠ 4`,
`QED.ThreeLoopE.SetETrace.f3hScalelessCompletion` are computer algebra. Their relation to a trace,
and the equality of `fhTabN` with the numerator of `fhBare`, are not proved in Lean. The definition
is explained in `plans/f3hdef/DEF.md`.

**Normalization.** The certificate combination of f3h is the integral of `fhBare` divided by
`∏ Γ(νᵢ) = Γ(4) Γ(2) Γ(2) = 6`. So the family constant is `setEConst d / 6`, which is `1 / 18432` at
`d = 4`. This value is in Lean: `QED.ChainProof.SetEThree.familyDiagLink_f3h` gives the value of the
diagrams of f3h with this factor and the density `fhBare 4`. For other `d` the factor is an offline
derivation (`docs/campaign/SETE-NORMALIZATION.md`), which no theorem assumes.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3h

open MvPolynomial QED.Algebra.IBPCert SetEGauss

/-! ### Lines and the unsubtracted term -/

/-- The powers of the six lines. -/
def fhNu : Fin 6 → ℕ := ![1, 1, 1, 4, 2, 2]

/-- The loop momentum `ℓᵢ` of each of the nine denominators, in terms of `k₁, k₂, k₃`. -/
def fhLine : Fin 9 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, 0], ![1, 0, 1], ![1, 1, 0],
    ![1, 0, 1], ![0, 1, 1]]

/-- The coefficient `εᵢ` of the external momentum on each line. -/
def fhExt : Fin 9 → ℤ := ![0, 0, 0, 1, 1, 1, 0, 0, 0]

/-- The six parameters, with zeros on the three numerator-only denominators. -/
def fhPad (α : Fin 6 → ℝ) : Fin 9 → ℝ := ![α 0, α 1, α 2, α 3, α 4, α 5, 0, 0, 0]

/-- The powers to which the labels are lifted, as a list. -/
def fhNuL : List ℤ := [1, 1, 1, 4, 2, 2, 0, 0, 0]

/-- The labels of the full numerator (times 48): the certificate target and the scaleless labels. -/
noncomputable def fhLabels : LinComb := SetECert.f3hTarget ++ SetETrace.f3hScalelessCompletion

/-- The sign `(-1) ^ Σ tᵢ` between the denominators of the certificate and the `Dᵢ`. -/
def fhLiftSign (t : List ℤ) : ℤ := if t.sum % 2 = 0 then 1 else -1

/-- **The lifted numerator after Gaussian integration**, a polynomial in the means
`s₁, s₂, s₃`, the covariances `c₁₁, c₁₂, c₁₃, c₂₂, c₂₃, c₃₃` and the dimension. -/
noncomputable def fhNum : MvPolynomial (Fin 10) ℤ :=
  (fhLabels.map fun t =>
    C (fhLiftSign t.1) * gDim t.2 * gOpPow fhLine fhExt (gPow fhNuL t.1)).sum

/-- The factor `∏ αᵢ ^ (νᵢ - 1)`. The factor `1 / ∏ Γ(νᵢ) = 1 / 6` belongs to the constant. -/
noncomputable def fhPre (α : Fin 6 → ℝ) : ℂ := ∏ i, (α i : ℂ) ^ (fhNu i - 1)

/-- **The unsubtracted density of f3h.** -/
noncomputable def fhBare (d : ℂ) (α : Fin 6 → ℝ) : ℂ :=
  fhPre α * gGauss fhLine fhExt d (fhPad α) * aeval (gPt fhLine fhExt d (fhPad α)) fhNum

/-! ### The outer Gaussian mean -/

section Field

variable {K : Type*} [Field K]

/-- The mean of `(ξ·ξ) ^ m (ξ·p) ^ n` for a Gaussian vector `ξ` in dimension `d` with the covariance
`r / 2` and `p² = -1`. -/
def fhGauss (d r : K) (m n : ℕ) : K :=
  if n % 2 = 0 then (-1) ^ (n / 2) * r ^ (m + n / 2) *
    (∏ t ∈ Finset.range (n / 2), (1 / 2 + (t : K))) *
    ∏ t ∈ Finset.range m, (d / 2 + ((n / 2 : ℕ) : K) + (t : K))
  else 0

/-- The mean of `D₀ ^ i D₃ ^ j (ξ·ξ) ^ m (ξ·p) ^ n` at `k = -y p + ξ`, where
`D₀ = ξ·ξ - 2 y ξ·p - y²` and `D₃ = ξ·ξ + 2 (1 - y) ξ·p + 2 y - y²`. -/
def fhMomA (d r y : K) : ℕ → ℕ → ℕ → ℕ → K
  | 0, 0, m, n => fhGauss d r m n
  | 0, j + 1, m, n => fhMomA d r y 0 j (m + 1) n + 2 * (1 - y) * fhMomA d r y 0 j m (n + 1) +
      (2 * y - y ^ 2) * fhMomA d r y 0 j m n
  | i + 1, j, m, n => fhMomA d r y i j (m + 1) n - 2 * y * fhMomA d r y i j m (n + 1) -
      y ^ 2 * fhMomA d r y i j m n

/-- The mean of `D₀ ^ i D₃ ^ j` over the outer loop. -/
def fhMom (d r y : K) (i j : ℕ) : K := fhMomA d r y i j 0 0

/-- **The letter `T_C` on `D₀ ^ i D₃ ^ j exp (-δ D₃)`**: the exponential is expanded and the orders
`2 i + j ≤ 2` are kept. `M` are the means without `δ` in the exponent. -/
def fhMomC (δ : K) (M : ℕ → ℕ → K) (i j : ℕ) : K :=
  (if 2 * i + j ≤ 2 then M i j else 0) - (if 2 * i + j ≤ 1 then δ * M i (j + 1) else 0) +
    if 2 * i + j = 0 then δ ^ 2 / 2 * M i (j + 2) else 0

/-! ### Numerators in block variables -/

/-- The variables `w₁, x₁, w₂, x₂` of the two self-energy blocks. -/
structure FHPt (K : Type*) where
  /-- `1 / (α₁ + α₄)` -/
  w₁ : K
  /-- `α₄ / (α₁ + α₄)` -/
  x₁ : K
  /-- `1 / (α₂ + α₅)` -/
  w₂ : K
  /-- `α₅ / (α₂ + α₅)` -/
  x₂ : K

/-- The exchange of the two blocks. -/
def FHPt.swap (v : FHPt K) : FHPt K := ⟨v.w₂, v.x₂, v.w₁, v.x₁⟩

/-- The value of a label `[a, k, b, l, i, j]`, with `M i j` in place of `D₀ ^ i D₃ ^ j`. -/
def fhMon (v : FHPt K) (M : ℕ → ℕ → K) : List ℤ → K
  | [a, k, b, l, i, j] => v.w₁ ^ a.toNat * v.x₁ ^ k.toNat * v.w₂ ^ b.toNat * v.x₂ ^ l.toNat *
      M i.toNat j.toNat
  | _ => 0

/-- The value of a table. -/
def fhEv (d : K) (v : FHPt K) (M : ℕ → ℕ → K) (l : LinComb) : K := LinComb.eval (fhMon v M) d l

/-- The rows with one power of `w₁`: the leading part along `A`, including `w₁`. -/
def fhTop₁ (l : LinComb) : LinComb := l.filter fun t => t.1.getD 0 0 == 1

/-- The rows with one power of `w₂`: the leading part along `B`, including `w₂`. -/
def fhTop₂ (l : LinComb) : LinComb := l.filter fun t => t.1.getD 2 0 == 1

/-- `f = 2 + (d² - 4) x / 2`. -/
def fhF (d x : K) : K := 2 + (d ^ 2 - 4) * x / 2

/-- `ρ = x (2 - x) (2 + (d - 2) x)`. -/
def fhRho (d x : K) : K := x * (2 - x) * (2 + (d - 2) * x)

/-- The on-shell row `w f + ρ` of a self-energy block. -/
def fhH (d w x : K) : K := w * fhF d x + fhRho d x

/-- The ultraviolet part of a forest: the contracted self-energy blocks. -/
inductive FHUv
  | one | a | b | ab
  deriving DecidableEq

/-- Is `A = {1, 4}` contracted? -/
def FHUv.hasA : FHUv → Bool
  | .one | .b => false
  | .a | .ab => true

/-- Is `B = {2, 5}` contracted? -/
def FHUv.hasB : FHUv → Bool
  | .one | .a => false
  | .b | .ab => true

/-- **The numerators of the ultraviolet terms**, without the factor `d - 2`. The part with `p` true
has the block `1` on shell, the part with `p` false has the factor `exp (-α₁)`; `q` is the same for
the block `2`. The insertion for `B` is that for `A` with the blocks exchanged. -/
def fhNumUv (S : FHUv) (p q : Bool) (d : K) (v : FHPt K) (M : ℕ → ℕ → K) : K :=
  let N := fhEv d v M
  let N' := fhEv d v.swap M
  let f₁ := v.w₁ * fhF d v.x₁
  let f₂ := v.w₂ * fhF d v.x₂
  let h₁ := fhH d v.w₁ v.x₁
  let h₂ := fhH d v.w₂ v.x₂
  match S, p, q with
  | .one, true, true => N fhTabN
  | .a, true, true => h₁ * N fhTabA
  | .a, false, true => N (fhTop₁ fhTabN) - f₁ * N fhTabA
  | .b, true, true => h₂ * N' fhTabA
  | .b, true, false => N (fhTop₂ fhTabN) - f₂ * N' fhTabA
  | .ab, true, true => h₁ * h₂ * N fhTabAB
  | .ab, true, false => h₁ * (N (fhTop₂ fhTabA) - f₂ * N fhTabAB)
  | .ab, false, true => h₂ * (N' (fhTop₂ fhTabA) - f₁ * N fhTabAB)
  | .ab, false, false => N (fhTop₁ (fhTop₂ fhTabN)) - f₁ * N (fhTop₂ fhTabA) -
      f₂ * N' (fhTop₂ fhTabA) + f₁ * f₂ * N fhTabAB
  | _, _, _ => 0

/-- The hard factor of the block `B` in the two-photon soft terms after `1 - T_B`, without `d - 2`:
the on-shell part for `q` true, the part with `exp (-α₂)` for `q` false. -/
def fhG (q : Bool) (d w x : K) : K :=
  if q then 64 * (d - 1) *
    ((d ^ 2 - 4) * w * x - 4 * (d - 2) * w - 2 * (d - 2) * x ^ 3 + 8 * x)
  else -64 * (d - 1) * (d - 2) * w * ((d + 2) * x - 4)

/-- The on-shell mean `d w / 2 + 2 x - x²` of `D₄` over the block `A`. -/
def fhOs (d w x : K) : K := d * w / 2 + 2 * x - x ^ 2

/-- **The two-photon soft term `D`**, without the factor `d - 2`: `G D₃ E[D₄]` with
`E[D₄] = (1 - x₁)² D₃ + d w₁ / 2 + 2 x₁ - x₁²`. -/
def fhNumD (q : Bool) (d : K) (v : FHPt K) (M : ℕ → ℕ → K) : K :=
  fhG q d v.w₂ v.x₂ * ((1 - v.x₁) ^ 2 * M 0 2 + fhOs d v.w₁ v.x₁ * M 0 1)

/-- **The two-photon soft term of the on-shell row of `A`**, without the factor `d - 2`. -/
def fhNumAD (q : Bool) (d : K) (v : FHPt K) (M : ℕ → ℕ → K) : K :=
  fhG q d v.w₂ v.x₂ * (fhOs d v.w₁ v.x₁ * M 0 1)

end Field

/-! ### Parameters and exponents -/

/-- The block variables at a parameter point. -/
noncomputable def fhPt (α : Fin 6 → ℝ) : FHPt ℝ :=
  ⟨1 / (α 1 + α 4), α 4 / (α 1 + α 4), 1 / (α 2 + α 5), α 5 / (α 2 + α 5)⟩

/-- The block variables as complex numbers. -/
noncomputable def fhPtC (α : Fin 6 → ℝ) : FHPt ℂ :=
  ⟨(fhPt α).w₁, (fhPt α).x₁, (fhPt α).w₂, (fhPt α).x₂⟩

/-- The sum of the `δ = a e / (a + e)` of the blocks `1` (if `s`) and `2` (if `t`). -/
noncomputable def fhDel (s t : Bool) (α : Fin 6 → ℝ) : ℝ :=
  (if s then α 1 * α 4 / (α 1 + α 4) else 0) + if t then α 2 * α 5 / (α 2 + α 5) else 0

/-- The first Symanzik polynomial of a term, `(α₁ + α₄) (α₂ + α₅) (α₀ + b)`. -/
noncomputable def fhU (b : ℝ) (α : Fin 6 → ℝ) : ℝ :=
  (α 1 + α 4) * (α 2 + α 5) * (α 0 + b)

/-- **The exponent of a term**: the outer loop with the electron parameter `b`, and each block on
shell (`e² w`, for `true`) or with its photon parameter (for `false`). -/
noncomputable def fhE (p q : Bool) (b : ℝ) (α : Fin 6 → ℝ) : ℝ :=
  b ^ 2 / (α 0 + b) + (if p then α 4 ^ 2 / (α 1 + α 4) else α 1) +
    if q then α 5 ^ 2 / (α 2 + α 5) else α 2

/-- The means over the outer loop with the electron parameter `b`. -/
noncomputable def fhM (d : ℂ) (b : ℝ) (α : Fin 6 → ℝ) : ℕ → ℕ → ℂ :=
  fhMom d ((1 / (α 0 + b) : ℝ) : ℂ) ((b / (α 0 + b) : ℝ) : ℂ)

/-- The common shape of the subtraction terms: numerators `n p q`, the electron parameter `b` of the
outer loop. The factor `d - 2` of the tables stands here and nowhere else. -/
noncomputable def fhShape (d : ℂ) (b : ℝ) (α : Fin 6 → ℝ) (n : Bool → Bool → ℂ) : ℂ :=
  fhPre α * (fhU b α : ℂ) ^ (-d / 2) * ((d - 2) *
    ((Real.exp (-fhE true true b α) : ℂ) * n true true +
      (Real.exp (-fhE true false b α) : ℂ) * n true false +
      (Real.exp (-fhE false true b α) : ℂ) * n false true +
      (Real.exp (-fhE false false b α) : ℂ) * n false false))

/-! ### Terms -/

/-- **The ultraviolet terms in block variables.** For `S = 1` this is the form of `fhBare` in the
table `fhTabN` (checked offline, not in Lean). -/
noncomputable def fhTermUv (S : FHUv) (d : ℂ) (α : Fin 6 → ℝ) : ℂ :=
  let b := α 3 + fhDel (!S.hasA) (!S.hasB) α
  fhShape d b α fun p q => fhNumUv S p q d (fhPtC α) (fhM d b α)

/-- **The one-photon soft terms** `C S`, that is `T_C` of the term of `S`, without sign. -/
noncomputable def fhTermC (S : FHUv) (d : ℂ) (α : Fin 6 → ℝ) : ℂ :=
  fhShape d (α 3) α fun p q => fhNumUv S p q d (fhPtC α)
    (fhMomC (fhDel (!S.hasA) (!S.hasB) α : ℂ) (fhM d (α 3) α))

/-- **The two-photon soft term `D - BD`**, without sign. -/
noncomputable def fhTermD (d : ℂ) (α : Fin 6 → ℝ) : ℂ :=
  let b := α 3 + fhDel true false α
  fhShape d b α fun p q => if p then fhNumD q d (fhPtC α) (fhM d b α) else 0

/-- **The nested term `CD - CBD`**: `T_C` of `fhTermD` as it stands. -/
noncomputable def fhTermCD (d : ℂ) (α : Fin 6 → ℝ) : ℂ :=
  fhShape d (α 3) α fun p q => if p then fhNumD q d (fhPtC α)
    (fhMomC (fhDel true false α : ℂ) (fhM d (α 3) α)) else 0

/-- **The soft row term `AD - ABD`**, without sign. -/
noncomputable def fhTermAD (d : ℂ) (α : Fin 6 → ℝ) : ℂ :=
  fhShape d (α 3) α fun p q => if p then fhNumAD q d (fhPtC α) (fhM d (α 3) α) else 0

/-- **The nested soft row term `CAD - CABD`**: `T_C` of `fhTermAD`. -/
noncomputable def fhTermCAD (d : ℂ) (α : Fin 6 → ℝ) : ℂ :=
  fhShape d (α 3) α fun p q => if p then fhNumAD q d (fhPtC α)
    (fhMomC 0 (fhM d (α 3) α)) else 0

/-- The exchange of the blocks `A` and `B` on the parameters. -/
def fhSwap (α : Fin 6 → ℝ) : Fin 6 → ℝ := ![α 0, α 2, α 1, α 3, α 5, α 4]

/-- The terms with the letter `D`, with their signs. -/
noncomputable def fhSoft (d : ℂ) (α : Fin 6 → ℝ) : ℂ :=
  -fhTermD d α + fhTermCD d α + fhTermAD d α - fhTermCAD d α

/-- **The subtracted density of f3h with sharp damping.** The terms with the letter `E` are those
with `D` after the exchange of the blocks. -/
noncomputable def fhSharp (d : ℂ) (α : Fin 6 → ℝ) : ℂ :=
  fhBare d α - fhTermUv .a d α - fhTermUv .b d α + fhTermUv .ab d α -
    (fhTermC .one d α - fhTermC .a d α - fhTermC .b d α + fhTermC .ab d α) +
    fhSoft d α + fhSoft d (fhSwap α)

end QED.ThreeLoopE.SetEF3h
