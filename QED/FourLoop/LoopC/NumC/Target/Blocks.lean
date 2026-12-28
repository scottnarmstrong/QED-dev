/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Target.Functions

/-!
# The combinations of the certificate of the target

The first block of each piece is its group of labels of the target, and the other blocks of the
first piece are the functions.
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.Target

theorem funs_ok : ∀ i < pieces.m, ∀ j : Fin pieces.l,
    blockSrcOk pieces.P term tpl one.nR (i * (pieces.l + 1) + (j + 1))
      (if i = pieces.home j then S (pieces.σ j) else []) = true := by
  decide +kernel

theorem digitsS : ∀ j : Fin (N + further.length), labsOk [(0, S j)] = true := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.Target

end
