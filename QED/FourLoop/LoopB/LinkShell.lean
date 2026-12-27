/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkForms
public import QED.FourLoop.LoopB.Families

/-!
# Group IV(b): the labels with the additional line have values

* `shellX0`, `shellX1`, `shellX2`: the twelve lines pass the check on the mass shell and on the
  signs, for each arrangement;
* `valuedX`: **every label of the twelve lines and the three numerators has a value**, for
  irrational `d > 0` and `M ≠ 0`;
* `sec_eq`: without the additional line they are the families `4`, `3`, `4`.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.DimReg.TwoLoopSESector

namespace QED.FourLoop.LoopB.Link

/-- The families with the additional line. -/
def probX : Prob := ⟨4, -1, 0, [secX 0, secX 1, secX 2]⟩

theorem shellX0 : probX.Shell 0 0 1 := Prob.shell_of_check (b := [0, 2, 3, 6]) (by decide +kernel)

theorem shellX1 : probX.Shell 1 0 1 := Prob.shell_of_check (b := [0, 2, 3, 6]) (by decide +kernel)

theorem shellX2 : probX.Shell 2 0 1 := Prob.shell_of_check (b := [0, 2, 3, 6]) (by decide +kernel)

theorem fineX (k : ℕ) (h : probX.Shell k 0 1) {d M : ℝ} (hd : Irr d) (hM : M ≠ 0) :
    ((probX.sec k).form 4 (M ^ 2)).Valued (probX.sec k).lines d (-1) := by
  have h1 := (h.fine (t := M ^ 2) hd (by simpa using sq_pos_of_ne_zero hM)).2
  rw [h.sq] at h1
  exact h1

theorem valuedX {d M : ℝ} (hd : Irr d) (hM : M ≠ 0) :
    ∀ E : Fin 3, (formX E M).Valued linesX d (-1)
  | 0 => fineX 0 shellX0 hd hM
  | 1 => fineX 1 shellX1 hd hM
  | 2 => fineX 2 shellX2 hd hM

/-- The labels of the arrangements are those of the families `4`, `3`, `4`. -/
theorem sec_eq (E : Fin 3) : sec E = Families.prob.sec (if E = 1 then 3 else 4) := by
  fin_cases E <;> rfl

end QED.FourLoop.LoopB.Link

end
