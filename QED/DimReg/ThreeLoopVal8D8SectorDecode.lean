/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8D8SectorCheck

/-!
# Decoding sector trees

A preorder entry is either the leaf code 36 or a pair of indices in radix six.
The certificate check verifies the decoded tree against the polynomial.
-/

@[expose] public section

namespace QED.DimReg.Sector

/-- Decode a preorder representation of a split tree in up to six variables. -/
def d8DecodeAux (N : ℕ) [NeZero N] : ℕ → List ℕ → Option (SplitTree N × List ℕ)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, c :: cs =>
    if c = 36 then some (.leaf, cs) else do
      let (l, cs') ← d8DecodeAux N fuel cs
      let (r, cs'') ← d8DecodeAux N fuel cs'
      return (.node (Fin.ofNat N (c / 6)) (Fin.ofNat N (c % 6)) l r, cs'')

/-- Decode the whole tree, using a leaf if the encoding does not yield a tree. -/
def d8DecodeTree (N : ℕ) [NeZero N] (cs : List ℕ) : SplitTree N :=
  ((d8DecodeAux N (cs.length + 1) cs).map Prod.fst).getD .leaf

end QED.DimReg.Sector
