/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.Labels
public import QED.FourLoop.LoopB.NumB.Target.Parts

/-!
# The certificate of the target

* `S`: the functions;
* `pieces`: the certificate, with one piece for each group of labels of the target. All functions
  belong to the first piece.
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.Target

open QED.FourLoop.TraceModel (packTarget)

noncomputable section

/-- The functions of the certificates, each of them one label. -/
def S (i : Fin N) : Side := NumberB.one (label i)

/-- The numbers of the functions in the certificate of the target. -/
def fnum : List ℕ := [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 26, 27, 28,
  29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 46, 47, 48, 52, 55, 60, 64, 65, 66,
  70, 71, 74, 75, 76, 78, 84, 86, 89, 90, 96, 100, 103, 112, 115, 119, 121, 124, 125, 132, 135,
  144, 151, 154]

theorem fnum_lt : ∀ j : Fin 73, fnum.getD j 0 < N := by decide +kernel

/-- **The certificate of the target.** -/
def pieces : Pieces N where
  P := box
  tab := tabOneTwo (targetFinalMoves.tab 56)
  l := 73
  σ j := ⟨fnum.getD j 0, fnum_lt j⟩
  home _ := 0
  g₀ := one.g0
  g j := one.g.getD j 0
  bp i := packTarget (goalOf i)
  m := 27
  ρ := 9

end

end QED.FourLoop.LoopB.NumB.Target

end
