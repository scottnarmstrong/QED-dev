/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceArgsOk
public import QED.FourLoop.SetFour.TracePassCheck

/-!
# The three checks of a generated pass

A generated file of a pass has its words, its start and its lists, and three checks by the kernel:
of the start, of the run and of the sizes. Here these checks give `Pass.Ok`.

* `StartOk`: the check of the start for the arrangement `E`;
* `Run0.passV`, `Run0.passS`, and the same for `Run1` and `Run2`: **the three checks prove that the
  lists of a pass are the sum of its traces.**
-/

@[expose] public section

open QED.FourLoop.TraceKernel (Tabs Col)

namespace QED.FourLoop.TraceModel

/-- **The check of the start of a pass**, for the packed values modulo `2 ^ 12529 - 1` with fields
of `58` bits. -/
noncomputable def StartOk (E : Fin 3) (v : Bool) (words : List (Fin 27)) (start : Col) : Bool :=
  startOk (colKey E) (colWidth E 58) (gramC E) (2 ^ 12529 - 1) E (codeT E v) words start

/-- **A pass of the arrangement `0`**, for the inner photon around an outer photon. -/
theorem Run0.passV {words : List (Fin 27)} {start : Col} {lists : Tabs} {n : ℕ}
    (hs : StartOk 0 true words start = true) (h : Run0.checkV start n lists = true)
    (hf : TraceKernel.checkFits Run0.rd Run0.lo Run0.up 3 (2 ^ 56) lists = true) :
    Pass.Ok 0 ⟨true, words, lists⟩ := by
  refine Pass.ok_of_checks (B := 58) (N := 12529) (u := 3 ^ 8352 % (2 ^ 12529 - 1)) (n := n)
    Run0.layout (by norm_num) (isUnit_mod Run0.layout.odd 8352) Run0.args_ok Run0.lines_ok hs ?_ hf
  exact (passCheck_eq ..).symm.trans h

/-- **A pass of the arrangement `0`**, for the inner photon around no outer photon. -/
theorem Run0.passS {words : List (Fin 27)} {start : Col} {lists : Tabs} {n : ℕ}
    (hs : StartOk 0 false words start = true) (h : Run0.checkS start n lists = true)
    (hf : TraceKernel.checkFits Run0.rd Run0.lo Run0.up 3 (2 ^ 56) lists = true) :
    Pass.Ok 0 ⟨false, words, lists⟩ := by
  refine Pass.ok_of_checks (B := 58) (N := 12529) (u := 3 ^ 8352 % (2 ^ 12529 - 1)) (n := n)
    Run0.layout (by norm_num) (isUnit_mod Run0.layout.odd 8352) Run0.args_ok Run0.lines_ok hs ?_ hf
  exact (passCheck_eq ..).symm.trans h

/-- **A pass of the arrangement `1`**, for the inner photon around an outer photon. -/
theorem Run1.passV {words : List (Fin 27)} {start : Col} {lists : Tabs} {n : ℕ}
    (hs : StartOk 1 true words start = true) (h : Run1.checkV start n lists = true)
    (hf : TraceKernel.checkFits Run1.rd Run1.lo Run1.up 3 (2 ^ 56) lists = true) :
    Pass.Ok 1 ⟨true, words, lists⟩ := by
  refine Pass.ok_of_checks (B := 58) (N := 12529) (u := 3 ^ 8352 % (2 ^ 12529 - 1)) (n := n)
    Run1.layout (by norm_num) (isUnit_mod Run1.layout.odd 8352) Run1.args_ok Run1.lines_ok hs ?_ hf
  exact (passCheck_eq ..).symm.trans h

/-- **A pass of the arrangement `1`**, for the inner photon around no outer photon. -/
theorem Run1.passS {words : List (Fin 27)} {start : Col} {lists : Tabs} {n : ℕ}
    (hs : StartOk 1 false words start = true) (h : Run1.checkS start n lists = true)
    (hf : TraceKernel.checkFits Run1.rd Run1.lo Run1.up 3 (2 ^ 56) lists = true) :
    Pass.Ok 1 ⟨false, words, lists⟩ := by
  refine Pass.ok_of_checks (B := 58) (N := 12529) (u := 3 ^ 8352 % (2 ^ 12529 - 1)) (n := n)
    Run1.layout (by norm_num) (isUnit_mod Run1.layout.odd 8352) Run1.args_ok Run1.lines_ok hs ?_ hf
  exact (passCheck_eq ..).symm.trans h

/-- **A pass of the arrangement `2`**, for the inner photon around an outer photon. -/
theorem Run2.passV {words : List (Fin 27)} {start : Col} {lists : Tabs} {n : ℕ}
    (hs : StartOk 2 true words start = true) (h : Run2.checkV start n lists = true)
    (hf : TraceKernel.checkFits Run2.rd Run2.lo Run2.up 3 (2 ^ 56) lists = true) :
    Pass.Ok 2 ⟨true, words, lists⟩ := by
  refine Pass.ok_of_checks (B := 58) (N := 12529) (u := 3 ^ 8352 % (2 ^ 12529 - 1)) (n := n)
    Run2.layout (by norm_num) (isUnit_mod Run2.layout.odd 8352) Run2.args_ok Run2.lines_ok hs ?_ hf
  exact (passCheck_eq ..).symm.trans h

/-- **A pass of the arrangement `2`**, for the inner photon around no outer photon. -/
theorem Run2.passS {words : List (Fin 27)} {start : Col} {lists : Tabs} {n : ℕ}
    (hs : StartOk 2 false words start = true) (h : Run2.checkS start n lists = true)
    (hf : TraceKernel.checkFits Run2.rd Run2.lo Run2.up 3 (2 ^ 56) lists = true) :
    Pass.Ok 2 ⟨false, words, lists⟩ := by
  refine Pass.ok_of_checks (B := 58) (N := 12529) (u := 3 ^ 8352 % (2 ^ 12529 - 1)) (n := n)
    Run2.layout (by norm_num) (isUnit_mod Run2.layout.odd 8352) Run2.args_ok Run2.lines_ok hs ?_ hf
  exact (passCheck_eq ..).symm.trans h

end QED.FourLoop.TraceModel

end
