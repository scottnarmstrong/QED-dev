/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndTableShell1
public import QED.FourLoop.GroupV.OtherFive.EndTableShell2
public import QED.FourLoop.GroupV.OtherFive.EndTableShell3
public import QED.FourLoop.GroupV.OtherFive.EndTableShell4
public import QED.FourLoop.GroupV.OtherFive.EndTableShell5
public import QED.FourLoop.GroupV.OtherFive.EndTableShell6
public import QED.FourLoop.GroupV.OtherFive.EndTableShell7
public import QED.FourLoop.GroupV.OtherFive.EndTableShell8
public import QED.FourLoop.GroupV.OtherFive.EndTableShell9
public import QED.FourLoop.GroupV.OtherFive.EndTableShell10
public import QED.FourLoop.GroupV.OtherFive.EndTableShell11
public import QED.FourLoop.GroupV.OtherFive.EndTableShell12
public import QED.FourLoop.GroupV.OtherFive.EndTableShell13
public import QED.FourLoop.GroupV.OtherFive.EndTableShell14
public import QED.FourLoop.GroupV.OtherFive.EndTableShell15
public import QED.FourLoop.GroupV.OtherFive.EndTableShell16
public import QED.FourLoop.GroupV.OtherFive.EndTableShell17
public import QED.FourLoop.GroupV.OtherFive.EndTableShell18
public import QED.FourLoop.GroupV.OtherFive.EndTableShell19
public import QED.FourLoop.GroupV.OtherFive.EndTableShell20

/-!
# The functions of the other five sets that converge on the mass shell

* `shellFn`: **the limit for `d → 4` exists up to the mass shell**, for each function with the mark
  `fnConv`, and has the rate `t ^ (1 / 4)` there.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The numbers of all functions with a row. -/
def shellIndices : List ℕ :=
  shellRows1.map Prod.fst ++ (shellRows2.map Prod.fst ++ (shellRows3.map Prod.fst ++
  (shellRows4.map Prod.fst ++ (shellRows5.map Prod.fst ++ (shellRows6.map Prod.fst ++
  (shellRows7.map Prod.fst ++ (shellRows8.map Prod.fst ++ (shellRows9.map Prod.fst ++
  (shellRows10.map Prod.fst ++ (shellRows11.map Prod.fst ++ (shellRows12.map Prod.fst ++
  (shellRows13.map Prod.fst ++ (shellRows14.map Prod.fst ++ (shellRows15.map Prod.fst ++
  (shellRows16.map Prod.fst ++ (shellRows17.map Prod.fst ++ (shellRows18.map Prod.fst ++
  (shellRows19.map Prod.fst ++ (shellRows20.map Prod.fst ++ (shellRows21.map Prod.fst ++
  (shellRows22.map Prod.fst ++ (shellRows23.map Prod.fst ++ (shellRows24.map Prod.fst ++
  (shellRows25.map Prod.fst ++ (shellRows26.map Prod.fst ++ (shellRows27.map Prod.fst ++
  (shellRows28.map Prod.fst ++ (shellRows29.map Prod.fst ++ (shellRows30.map Prod.fst ++
  (shellRows31.map Prod.fst ++ (shellRows32.map Prod.fst ++ (shellRows33.map Prod.fst ++
  (shellRows34.map Prod.fst ++ (shellRows35.map Prod.fst ++ (squareRows1.map Prod.fst ++
  (squareRows2.map Prod.fst ++ (squareRows3.map Prod.fst ++
  squareRows4.map Prod.fst)))))))))))))))))))))))))))))))))))))

/-- Each function that is marked as convergent on the mass shell has a row. -/
theorem shellIndices_all : covered 857 fnConv shellIndices = true := by decide +kernel

/-- Each function with a row has the limit. -/
theorem shellFn_of_mem : ∀ i ∈ shellIndices, ShellFn i := by
  simp only [shellIndices, List.forall_mem_append, List.forall_mem_map]
  exact ⟨
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows1_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows2_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows3_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows4_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows5_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows6_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows7_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows8_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows9_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows10_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows11_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows12_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows13_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows14_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows15_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows16_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows17_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows18_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows19_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows20_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows21_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows22_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows23_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows24_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows25_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows26_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows27_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows28_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows29_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows30_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows31_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows32_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows33_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows34_ok r hr),
    fun r hr => shellFn_of_row (List.all_eq_true.1 shellRows35_ok r hr),
    fun r hr => shellFn_of_square (List.all_eq_true.1 squareRows1_ok r hr),
    fun r hr => shellFn_of_square (List.all_eq_true.1 squareRows2_ok r hr),
    fun r hr => shellFn_of_square (List.all_eq_true.1 squareRows3_ok r hr),
    fun r hr => shellFn_of_square (List.all_eq_true.1 squareRows4_ok r hr)⟩

/-- **The functions on the mass shell.** -/
theorem shellFn {i : ℕ} (hi : i < 857) (hc : fnConv i = true) : ShellFn i :=
  shellFn_of_mem i (mem_of_covered shellIndices_all hi hc)

end QED.FourLoop.GroupV.OtherFive
