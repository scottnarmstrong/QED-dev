/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumberJoin
public import QED.FourLoop.LoopC.NumC.Labels
public import QED.FourLoop.LoopC.NumC.Target.Parts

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

namespace QED.FourLoop.LoopC.NumC.Target

open QED.FourLoop.TraceModel (packTarget)

noncomputable section

/-- The labels of the functions: those of the row, then the further ones. -/
def labelT : Fin (N + further.length) → ℕ := Fin.append label fun j => further.get j

/-- The functions of the certificate, each of them one label. -/
def S (i : Fin (N + further.length)) : Side := LoopB.NumberB.one (labelT i)

/-- The groups of labels of the pieces. -/
def targetOf : ℕ → List (ℕ × QED.FourLoop.TraceKernel.Tab) := goalOf

/-- The pieces together are the target. -/
theorem split : (List.range 11).flatMap targetOf = Traces.Target.target := rfl

/-- The numbers of the functions in the certificate of the target. The further functions follow
after the `N` functions of the row. -/
def fnum : List ℕ := [
  0, 26, 3, 25, 163, 13, 23, 50, 67, 151, 152, 34, 105, 199, 48, 53, 62, 65, 69, 71, 72, 74,
  77, 78, 80, 81, 94, 116, 145, 146, 148, 150, 171, 22, 38, 43, 55, 59, 88, 91, 176, 179, 189,
  68, 123, 54, 63, 76, 79, 84, 120, 137, 141, 142, 143, 14, 20, 61, 93, 102, 104, 110, 114,
  115, 124, 125, 126, 131, 133, 134, 136, 138, 140, 144, 109, 118, 121, 127, 128, 129, 139,
  122, 135, 154, 82, 106, 18, 24, 31, 64, 193, 9, 85, 112, N, N + 1, N + 2, N + 3, N + 4,
  N + 5, N + 6, N + 7]

theorem fnum_lt : ∀ j : Fin 102, fnum.getD j 0 < N + further.length := by decide +kernel

/-- **The certificate of the target.** -/
def pieces : Pieces (N + further.length) where
  P := box
  tab := tabOneThree (mvOne.tab 56)
  l := 102
  σ j := ⟨fnum.getD j 0, fnum_lt j⟩
  home _ := 0
  g₀ := one.g0
  g j := one.g.getD j 0
  bp i := packTarget (goalOf i)
  m := 11
  ρ := 9

end

end QED.FourLoop.LoopC.NumC.Target

end
