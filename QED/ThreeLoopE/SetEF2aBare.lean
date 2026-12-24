/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECertF2aS0
public import QED.ThreeLoopE.SetECertF2aV0p
public import QED.ThreeLoopE.SetECertF2aV0t
public import QED.ThreeLoopE.SetECertF2bV0p
public import QED.ThreeLoopE.SetEF2bBare
public import QED.ThreeLoopE.SetEThmRA2a
public import QED.ThreeLoopE.SetEThmRA2b
public import QED.ThreeLoopE.SetEThmRJ2aData
public import QED.ThreeLoopE.SetEThmRY2a
import QED.ThreeLoopE.SetEThmRVan
import Mathlib.Tactic.Ring

/-!
# The unsubtracted terms of the two-loop densities as label tables: the kernel checks

Labels of f2a are `(n₀, n₁, n₃, n₄, n₅)`, those of f2b are `(n₀, n₁, n₃, n₄, n₅)` with a numerator as
last line. Each check says: a numerator of the data of Theorem R is a multiple of the numerator of
the labels of a certificate, completed by scaleless labels, for every `d`.

* `chkY`: slope of the self-energy, f2a, table `f2aS0Target`;
* `chkJ`: form factor, f2a, table `f2aV0tTarget`; `chkD`: its two-soft letter;
* `chkA`, `chkB`: the densities of `a₂`, tables `f2aV0pTarget`, `f2bV0pTarget`. These carry the factor
  `8 (d - 1) (d - 2)`, which the data do not have.
-/

@[expose] public section

open QED.Algebra.IBPCert QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.LabelNum
open QED.ChainProof.SetDModel
open QED.ThreeLoopE.F2bBare (pad9 sgn)

namespace QED.ThreeLoopE.F2aBare

/-- The loop momenta of the lines. -/
def line : Fin 9 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 1, 0], ![0, 1, 0],
  ![0, 0, 1], 0, 0, 0]

/-- The coefficients of the external momentum. -/
def lineExt : Fin 9 → ℤ := ![0, 0, 1, 1, 1, 0, 0, 0, 0]

/-- The scaleless labels of the self-energy. -/
def s0Completion : LinComb := [
  ([1, 1, 0, 0, 1], [4, -2]), ([1, 1, 1, 0, 0], [4, -2])]

/-- The scaleless labels of the form factor. -/
def v0tCompletion : LinComb := [
  ([0, 1, 0, 2, 0], [0, -8, 4]), ([0, 1, 2, 0, 0], [-16, 8]), ([1, 0, 0, 0, 2], [-16, 8]), ([1, 0,
  0, 2, 0], [0, -8, 4]), ([1, 1, 0, 0, 1], [32, -16]), ([1, 1, 0, 0, 2], [32, -16]), ([1, 1, 1, 0,
  0], [32, -16]), ([1, 1, 2, 0, 0], [32, -16])]

/-- The scaleless labels of `a₂`, family f2a. -/
def v0pCompletion : LinComb := [
  ([0, 1, 0, 2, 0], [0, 0, -16, 16, -4]), ([0, 1, 2, 0, 0], [0, -32, 32, -8]), ([1, 0, 0, 0, 2],
  [0, -32, 32, -8]), ([1, 0, 0, 2, 0], [0, 0, -16, 16, -4]), ([1, 1, 0, 0, 1], [0, 64, -64, 16]),
  ([1, 1, 0, 0, 2], [192, -192, 48]), ([1, 1, 1, 0, 0], [0, 64, -64, 16]), ([1, 1, 2, 0, 0], [192,
  -192, 48])]

/-- The scaleless labels of `a₂`, family f2b. -/
def v0pCompletionB : LinComb := [
  ([-1, 1, 3, 0, 0], [0, 64, -96, 48, -8]), ([0, 1, 2, 0, 0], [0, -96, 144, -72, 12]), ([0, 1, 3,
  0, 0], [-384, 640, -352, 64]), ([1, 1, 2, 0, 0], [128, -128, 32])]

/-- The labels of the two-soft letter. -/
def softD : LinComb := [([1, 1, 2, 1, 1], [1]), ([1, 1, 1, 2, 1], [1]), ([1, 1, 1, 1, 2], [1])]

/-- The means and half covariances in the variables `y₀, y₁, r₀₀/2, -r₀₁/2, r₁₁/2, 1/2`. -/
def blk : List DomPoly :=
  let v := domVar
  [[(v 0, 1)], [(v 1, 1)], [], [(v 2, 1)], [(v 3, -1)], [], [(v 4, 1)], [], [(v 5, 1)]]

/-- The atoms `y₀, y₁, r₀₀, -r₀₁, r₁₁`. -/
def atm : List (ℕ × ℤ) := [(0, 1), (1, 1), (2, 2), (3, 2), (4, 2)]

/-- The atoms in the order `o`. -/
def tab (o : List ℕ) : List (ℕ × ℤ) := o.map fun j => atm.getD j (0, 0)

/-- The product of a coefficient with `8 (d - 1) (d - 2)`. -/
def mulN (c : List ℤ) : List ℤ := ThmR.cadd (c.map (16 * ·))
  (0 :: ThmR.cadd (c.map (-24 * ·)) (0 :: c.map (8 * ·)))

/-- The numerator of a term times `8 (d - 1) (d - 2)`. -/
def numN (X : ThmR.Term) : List (List ℤ × List (ℕ × ℕ)) := X.num.map fun m => (mulN m.1, m.2)

/-- The order of the atoms in the data of `j₂` and `y₂`. -/
def ordJ : List ℕ := [2, 3, 4, 0, 1]

/-- The order of the atoms in the data of `a₂`. -/
def ordA : List ℕ := [0, 1, 4, 3, 2]

/-- The unsubtracted term of the mass function. -/
theorem chkY : nChk line lineExt sgn [1, 1, 1, 1, 1, 0, 0, 0, 0]
    (pad9 (SetECert.f2aS0Target ++ s0Completion)) blk (tab ordJ) (-2)
    (ThmR.Y2a.data.tm 0).num = true := by decide +kernel

/-- The unsubtracted term of `j₂`. -/
theorem chkJ : nChk line lineExt sgn [1, 1, 2, 2, 2, 0, 0, 0, 0]
    (pad9 (SetECert.f2aV0tTarget ++ v0tCompletion)) blk (tab ordJ) 2
    (ThmR.J2a.data.tm 0).num = true := by decide +kernel

/-- The two-soft letter of `j₂`. -/
theorem chkD : nChk line lineExt sgn [1, 1, 2, 2, 2, 0, 0, 0, 0] (pad9 softD) blk (tab ordJ) (-256)
    (ThmR.J2a.data.tm 6).num = true := by decide +kernel

/-- The unsubtracted term of `a₂`, family f2a. -/
theorem chkA : nChk line lineExt sgn [1, 1, 2, 2, 2, 0, 0, 0, 0]
    (pad9 (SetECert.f2aV0pTarget ++ v0pCompletion)) blk (tab ordA) 4
    (numN (ThmR.A2a.data.tm 0)) = true := by decide +kernel

/-- The unsubtracted term of `a₂`, family f2b, times `8 (d - 1) (d - 2)`, with the atoms in the order
`y, x, r, w` of `F2bBare.atm`. -/
def numB : List (List ℤ × List (ℕ × ℕ)) := (ThmR.A2b.data.tm 0).num.map fun m =>
  (mulN m.1, m.2.map fun p => ([0, 2, 1, 3].getD p.1 4, p.2))

/-- The unsubtracted term of `a₂`, family f2b. The factor `2` is `4 / Γ(3)`. -/
theorem chkB : nChk F2bBare.line F2bBare.lineExt sgn [1, 1, 3, 2, 0, 0, 0, 0, 0]
    (pad9 (SetECert.f2bV0pTarget ++ v0pCompletionB)) F2bBare.blk F2bBare.atm 2 numB = true := by
  decide +kernel

theorem evC_mulN (a : List ℤ) (d : ℂ) :
    ThmR.evC (mulN a) d = 8 * (d - 1) * (d - 2) * ThmR.evC a d := by
  have h (b : ℤ) (c : List ℤ) : ThmR.evC (c.map fun u => b * u) d = b * ThmR.evC c d := by
    induction c with
    | nil => simp [ThmR.evC]
    | cons a c ih => simp only [List.map_cons, ThmR.evC, ih]; push_cast; ring
  rw [mulN, ThmR.evC_cadd, h, ThmR.evC, ThmR.evC_cadd, h, ThmR.evC, h]
  push_cast; ring

theorem len_ok : (∀ t ∈ SetECert.f2aS0Target ++ s0Completion, t.1.length = 5) ∧
    (∀ t ∈ SetECert.f2aV0tTarget ++ v0tCompletion, t.1.length = 5) ∧
    (∀ t ∈ SetECert.f2aV0pTarget ++ v0pCompletion, t.1.length = 5) ∧
    ∀ t ∈ SetECert.f2bV0pTarget ++ v0pCompletionB, t.1.length = 5 := by decide +kernel

end QED.ThreeLoopE.F2aBare
