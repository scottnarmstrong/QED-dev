/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMassGen
public import QED.ThreeLoopE.SetEMassBlock
public import QED.ThreeLoopE.SetEEnginePack
public import QED.ThreeLoopE.SetEF3iRNum
public import QED.ThreeLoopE.SetEThmRA2a
public meta import QED.ThreeLoopE.SetEMassGen

/-!
# The certificate of the letter `C` of f3i

The term `C` of f3i, with the photon `0` soft, is a function of the line `3` times a numerator on
the crossed two-loop block of the lines `4, 5, 6` on the mass shell. `cert` says that the integral
of this numerator is `-16 (d - 1) (d - 2)` times that of the bare term of `a₂` in the family f2a.

The primitives and the multipliers of the six relations are computed by `MassGen.cert` from a
vector field in momentum space with 70 terms, `fld`, which was found by linear algebra in
`plans/schemeB/cheaper/`. The kernel checks the result (`cert_check`).
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3i.LetC

open Engine Engine.CPoly

/-- The momenta of the three lines. -/
def mom : List (ℤ × ℤ) := [(1, 0), (1, 1), (0, 1)]

/-- The vector field. -/
meta def fld : MassGen.Fld :=
  [(0, [0, 0, -1, 0, 0], [-128, 128, -32, 0]), (5, [0, 0, -1, 0, 0], [128, -128, 32, 0]), (4,
  [0, 0, -1, 0, 0], [128, -128, 32, 0]), (1, [0, 0, 0, -1, 0], [128, -128, 32, 0]), (0, [0, 0,
  0, -1, 0], [384, -448, 160, -16]), (5, [0, 0, 0, -1, 0], [-384, 448, -160, 16]), (3, [0, 0, 0,
  -1, 0], [-128, 128, -32, 0]), (1, [0, 0, 0, 0, -1], [128, -128, 32, 0]), (0, [0, 0, 0, 0, -1],
  [-512, 576, -192, 16]), (2, [0, 0, 0, 0, -1], [128, -128, 32, 0]), (3, [0, 0, 0, 0, -1],
  [-128, 128, -32, 0]), (1, [0, 0, -1, -1, 0], [-512, 576, -192, 16]), (0, [0, 0, -1, -1, 0],
  [256, -192, 32, 0]), (5, [0, 0, -1, -1, 0], [256, -384, 160, -16]), (3, [0, 0, -1, -1, 0],
  [256, -192, 32, 0]), (4, [0, 0, -1, -1, 0], [-256, 192, -32, 0]), (1, [0, 0, -1, 0, -1], [512,
  -576, 192, -16]), (0, [0, 0, -1, 0, -1], [-256, 192, -32, 0]), (5, [0, 0, -1, 0, -1], [-512,
  576, -192, 16]), (3, [0, 0, -1, 0, -1], [-256, 192, -32, 0]), (2, [0, 0, 0, -1, -1], [-256,
  192, -32, 0]), (1, [0, 0, 0, -1, -1], [-768, 768, -224, 16]), (0, [0, 0, 0, -1, -1], [256,
  -192, 32, 0]), (5, [0, 0, 0, -1, -1], [512, -576, 192, -16]), (3, [0, 0, 0, -1, -1], [256,
  -192, 32, 0]), (3, [0, 0, -1, -1, 1], [-128, 128, -32, 0]), (4, [0, 0, -1, -1, 1], [128, -128,
  32, 0]), (0, [0, 0, -1, 1, -1], [128, -128, 32, 0]), (3, [0, 0, -1, 1, -1], [128, -128, 32,
  0]), (0, [0, 0, 1, -1, -1], [384, -448, 160, -16]), (2, [0, 0, 1, -1, -1], [-384, 448, -160,
  16]), (0, [0, 1, -1, -1, 0], [128, -128, 32, 0]), (4, [0, 1, -1, -1, 0], [-640, 704, -224,
  16]), (5, [0, 1, -1, -1, 0], [-128, 128, -32, 0]), (3, [0, 1, -1, -1, 0], [512, -576, 192,
  -16]), (0, [0, 1, -1, 0, -1], [-128, 128, -32, 0]), (4, [0, 1, -1, 0, -1], [-128, 128, -32,
  0]), (3, [0, 1, -1, 0, -1], [-256, 320, -128, 16]), (5, [0, 1, -1, 0, -1], [-128, 128, -32,
  0]), (2, [0, 1, 0, -1, -1], [-128, 128, -32, 0]), (1, [0, 1, 0, -1, -1], [-512, 576, -192,
  16]), (0, [0, 1, 0, -1, -1], [128, -128, 32, 0]), (5, [0, 1, 0, -1, -1], [384, -448, 160,
  -16]), (3, [0, 1, 0, -1, -1], [-256, 320, -128, 16]), (3, [1, 0, -1, -1, 0], [128, -128, 32,
  0]), (1, [1, 0, -1, -1, 0], [-128, 128, -32, 0]), (0, [1, 0, -1, -1, 0], [256, -256, 64, 0]),
  (4, [1, 0, -1, -1, 0], [-128, 128, -32, 0]), (2, [1, 0, -1, 0, -1], [-128, 128, -32, 0]), (3,
  [1, 0, -1, 0, -1], [-128, 128, -32, 0]), (1, [1, 0, -1, 0, -1], [-128, 128, -32, 0]), (0, [1,
  0, -1, 0, -1], [256, -256, 64, 0]), (2, [1, 0, 0, -1, -1], [384, -448, 160, -16]), (3, [1, 0,
  0, -1, -1], [128, -128, 32, 0]), (1, [1, 0, 0, -1, -1], [-128, 128, -32, 0]), (5, [0, 1, -1,
  -1, -1], [256, -192, 32, 0]), (3, [0, 1, -1, -1, -1], [-512, 384, -64, 0]), (4, [0, 1, -1, -1,
  -1], [1280, -1344, 416, -32]), (2, [1, 0, -1, -1, -1], [-768, 960, -352, 32]), (1, [1, 0, -1,
  -1, -1], [256, -192, 32, 0]), (0, [1, 0, -1, -1, -1], [-512, 384, -64, 0]), (5, [0, 2, -1, -1,
  -1], [128, -128, 32, 0]), (3, [0, 2, -1, -1, -1], [-256, 256, -64, 0]), (4, [0, 2, -1, -1,
  -1], [512, -576, 192, -16]), (1, [1, 1, -1, -1, -1], [512, -576, 192, -16]), (0, [1, 1, -1,
  -1, -1], [-1024, 1152, -384, 32]), (2, [1, 1, -1, -1, -1], [128, -128, 32, 0]), (4, [1, 1, -1,
  -1, -1], [128, -128, 32, 0]), (1, [2, 0, -1, -1, -1], [128, -128, 32, 0]), (0, [2, 0, -1, -1,
  -1], [-256, 256, -64, 0])]

run_cmd do
  let r := MassGen.cert mom [2, 2, 2] 1 fld
  for (p, i) in r.1.zipIdx do ThmR.El.addList (.mkSimple s!"prim{i}") 1000 p
  for (p, i) in r.2.zipIdx do ThmR.El.addList (.mkSimple s!"mult{i}") 1000 p

/-- The part of the numerator of the letter with the second power of the share of the line `3`. -/
noncomputable def hardNum : List (List ℤ × List (ℕ × ℕ)) :=
  R.n6.filter fun t => t.2.any fun p => Nat.beq p.1 22 && Nat.beq p.2 2

/-- The numerator on the block of the lines `4, 5, 6`. -/
noncomputable def dataP : CPoly := norm <|
  MassGen.ofNum 10 [(25, 5, 1), (27, 6, 1), (37, 7, 1), (36, 8, 1), (26, 9, -1)] [1, 1, 1] hardNum

/-- The numerator of the bare term of `a₂` in the family f2a. -/
def valueP : CPoly := norm <|
  MassGen.ofNum 10 [(4, 5, 1), (2, 6, 1), (1, 7, 1), (0, 8, 1), (3, 9, -1)] [1, 1, 1]
    (ThmR.A2a.data.tm 0).num

/-- The certificate, with `κ = -16 (d - 1) (d - 2)`. -/
noncomputable def cert : LetterCert where
  data := dataP
  kNum := [([], 32), ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], -96),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], 64)]
  kDen := [([], -1)]
  value := valueP
  prim := [(0, prim0), (1, prim1), (2, prim2)]
  mult := [mult0, mult1, mult2, mult3, mult4, mult5]

/-- The parameters of the packed check. -/
def par : Pack.Par := ⟨[3, 3, 3, 2, 2, 6, 6, 10, 10, 8, 11], [1, 1, 1, 0, 0, 3, 3, 7, 7, 5, 8],
  880, 48⟩

/-- **The kernel accepts the certificate.** -/
theorem cert_check : cert.packedCheck par (massTwoTab mom) = true := by decide +kernel

end QED.ThreeLoopE.SetEF3i.LetC
