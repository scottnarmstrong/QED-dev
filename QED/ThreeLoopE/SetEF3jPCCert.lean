/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jCLetter
public import QED.ThreeLoopE.SetELetterConv
public import QED.ThreeLoopE.SetEF3jSharpDefs

/-!
# The letter `PC` of f3j vanishes at fixed photon parameters

The inner block of the term of the forest `PC` is the sharp rainbow: the electron lines `4`
(momentum `l₀`) and `5` (`l₀ + l₁`) with the weight `U ^ (-d / 2)`, the vertex block
`vtxTable j2bPq` of the letter engine. Its numerator is the part of degree three in `u, v` of the
inner factor `jpK jpN`, times `p ^ 2 q`. It is a sum of two integrations by parts, so its integral
vanishes for `d > 4`.

* `cert`: the certificate, with the value `0` and the primitives `prim4`, `prim5`.
* `subst_ok`: the data of the certificate, written in the variables `p, q, u, v` of the rainbow
  block, is the numerator.

The primitives were found by linear algebra in `plans/schemeB/jc/` (`pcv.py`, `pcx.py`).
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3j.LetPC

open QED.Algebra.IBPCert Engine Engine.CPoly Engine.Rainbow

/-- The primitive of the outer line `0`, in the atoms of `vtxTable j2bPq`. -/
def prim4 : List (Mono × List ℤ) :=
  [([0, 0, 0, 0, 0, 0, 0, 1], [-1024, 1024, -256]), ([0, 0, 0, 0, 0, 0, 0, 2], [512, -256, -128,
  64]), ([0, 0, 0, 0, 0, 0, 1], [-1024, 1024, -256]), ([0, 0, 0, 0, 0, 0, 1, 1], [1024, -512, -256,
  128]), ([0, 0, 0, 0, 0, 0, 2], [512, -256, -128, 64]), ([0, 0, 0, 0, 0, 1], [512, -768, 384,
  -64]), ([0, 0, 0, 0, 0, 1, 0, 1], [-256, 256, 0, -64, 16]), ([0, 0, 0, 0, 0, 1, 1], [-1280, 640,
  320, -160]), ([0, 0, 0, 0, 0, 1, 1, 1], [512, -128, -192, 32, 16]), ([0, 0, 0, 0, 0, 1, 2],
  [1024, -256, -384, 64, 32]), ([0, 0, 0, 0, 0, 2], [-256, 0, 128, 0, -16]), ([0, 0, 0, 0, 0, 2,
  1], [512, -128, -192, 32, 16]), ([0, 0, 0, 0, 1, 0, 1], [-512, 256, 128, -64]), ([0, 0, 0, 0, 1,
  0, 2], [512, -128, -192, 32, 16]), ([0, 0, 0, 0, 1, 1], [-256, 0, 128, 0, -16]), ([0, 0, 0, 0, 1,
  1, 1], [1024, -256, -384, 64, 32]), ([0, 0, 0, 0, 2, 0, 1], [512, -128, -192, 32, 16])]

/-- The primitive of the inner line `1`. -/
def prim5 : List (Mono × List ℤ) :=
  [([0, 0, 0, 0, 0, 0, 0, 1], [512, -512, 128]), ([0, 0, 0, 0, 0, 0, 1], [512, -512, 128]), ([0, 0,
  0, 0, 0, 1], [-512, 1024, -640, 128])]


/-- A table of coefficients as a polynomial in the atoms. -/
def primT (l : List (Mono × List ℤ)) : CPoly :=
  CPoly.sum (l.map fun t => mul (dP t.2) [(t.1, 1)])

/-- The data: the two integrations by parts. -/
def dataV : CPoly :=
  add ((vtxTable j2bPq).ibp 0 (primT prim4)) ((vtxTable j2bPq).ibp 1 (primT prim5))

/-- The certificate: the integral of `dataV` vanishes. -/
def cert : LetterCert where
  data := dataV
  kNum := [([], 0)]
  kDen := [([], 1)]
  value := []
  prim := [(0, primT prim4), (1, primT prim5)]
  mult := []

theorem cert_check : cert.check (vtxTable j2bPq) = true := by decide +kernel

/-- The atoms of `vtxTable j2bPq` in the atoms `d / 2, p, q, u, v` of the rainbow block. -/
def toRb : ℕ → CPoly
  | 0 => [([1], 1)]
  | 1 => [([0, 0, 0, 0, 1], 1)]
  | 2 => [([0, 0, 1, 1, 1], -1)]
  | 3 => [([0, 0, 0, 1], 1), ([0, 0, 2, 2, 1], 1)]
  | 4 => [([0, 1, 0, 0, 1], 1)]
  | 5 => [([0, 1, 1, 1, 1], -1)]
  | 6 => [([0, 0, 1, 0, 1], 1), ([0, 0, 2, 1, 1], -1)]
  | 7 => [([0, 0, 1, 1], 1), ([0, 0, 2, 1, 1], -1), ([0, 0, 3, 2, 1], 1)]
  | _ => []

/-- The numerator of the letter: the part of degree three in `u, v` of `jpK jpN`. -/
def dataPC : CPoly := LetC.labsP (jpP (jpK jpN))

theorem subst_ok : allZero (CPoly.sub (CPoly.subst toRb dataV) dataPC) = true := by decide +kernel

theorem shapeP : LetC.Shape (jpP (jpK jpN)) := by unfold LetC.Shape; decide +kernel

theorem base_eq : jsBase .PC = jpMul jpE (jpP (jpK jpN)) := by decide +kernel

end QED.ThreeLoopE.SetEF3j.LetPC
