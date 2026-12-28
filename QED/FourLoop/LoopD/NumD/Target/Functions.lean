/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumberJoin
public import QED.FourLoop.LoopD.NumD.Combined
public import QED.FourLoop.LoopD.NumD.Target.Parts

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

namespace QED.FourLoop.LoopD.NumD.Target

open QED.FourLoop.TraceModel (packTarget)

noncomputable section

/-- The functions of the certificate: those of the row, then the further labels. The certificate
does not use the function `lim`, which is a sum: its labels are among the further ones. -/
def S : Fin (N + further.length) → Side :=
  Fin.append NumD.S fun j => LoopB.NumberB.one (further.get j)

/-- The groups of labels of the pieces. -/
def targetOf : ℕ → List (ℕ × QED.FourLoop.TraceKernel.Tab) := goalOf

/-- The pieces together are the target. -/
theorem split : (List.range 18).flatMap targetOf = Traces.Target.target := rfl

/-- The numbers of the functions in the certificate of the target. The further functions follow
after the `N` functions of the row; the function `lim` does not occur. -/
def fnum : List ℕ := [
  N + 0, N + 1, N + 2, N + 3, N + 4, N + 5, N + 6, N + 7, N + 8, N + 9, N + 10, 0, 7, 12, 19,
  20, 50, 60, 64, 65, 67, 75, 76, 77, 78, 92, 93, 95, 96, 98, 100, 101, 105, 107, 111, 117,
  120, 121, 124, 129, 130, 131, 132, 133, 135, 140, 145, 146, 149, 152, 156, 157, 158, 161,
  164, 165, 175, 180, 181, 183, 192, 184, 185, 186, 187, 188, 189, 190, 193, 195, 196, 197,
  198, 199, 201, 202, 203, 204, 205, 206, 208, 210, 212, 213, 216, 217, 218, 220, 221, 222,
  224, 226, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 242, 243, 246,
  248, 249, 250, 251, 252, 253, 254, 255, 259, 260, 261, 262, 263, 265, 266, 268, 269, 270,
  271, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289,
  291, 292, 293, 294, 295, N + 11, N + 12, N + 13, N + 14, N + 15, N + 16, N + 17, N + 18,
  N + 19, N + 20, N + 21, N + 22, N + 23, N + 24, N + 25, N + 26]

theorem fnum_lt : ∀ j : Fin 165, fnum.getD j 0 < N + further.length := by decide +kernel

/-- The certificate does not use the function `lim`. -/
theorem lim_not_mem : lim.val ∉ fnum := by decide +kernel

/-- **The certificate of the target.** -/
def pieces : Pieces (N + further.length) where
  P := box
  tab := tabOneBox (mvOne.tab 56)
  l := 165
  σ j := ⟨fnum.getD j 0, fnum_lt j⟩
  home _ := 0
  g₀ := one.g0
  g j := one.g.getD j 0
  bp i := packTarget (goalOf i)
  m := 18
  ρ := 12

end

end QED.FourLoop.LoopD.NumD.Target

end
