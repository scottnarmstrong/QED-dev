/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import @@NS@@.EndLimits

/-!
# The numbered functions of @@NAME@@

The @@NF@@ functions of the differential equations of @@NAME@@, as labels of the @@WFAM@@ families
`probAll`, with the external square `-z` and `t = 1 - z`.

* `fnKey`, `fnConv`, `fnRate`: the label, the convergence on the mass shell, the rate at infinity;
@@if squares@@
* `half`: the factor of the numerator, `1 / 2` for `2 v ⬝ w` and `1 / 4` for its square;
@@else@@
* `half`: the factor `1 / 2` of the families whose first numerator is `2 v ⬝ w`;
@@fi@@
* `fnT`: **the functions** at `d = 4`;
* `fnT_eq`: a function is the limit of its label.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert Filter Topology
@@if squares@@
open QED.FourLoop.SetThree.Num (toFour)
open QED.Algebra.CompactCert (dgt)
@@else@@
open QED.FourLoop.SetThree.Num (toFour)
@@fi@@

namespace @@NS@@

@@if manyfunctions@@
@@tableparts@@
/-- **The table of the @@NF@@ functions**: the packed label with 14 digits; whether it converges on the
@@else@@
/-- **The table of the @@NF@@ functions**: the packed label with 14 digits; whether it converges on the
@@fi@@
mass shell; the number `q` of the rate `t ^ (-q / 16)` at infinity. For the constant functions the
rate is meant after subtraction of the constant, and `q` is arbitrary. The table only stores the
convergence and the rates; it proves nothing about them. -/
@@if manyfunctions@@
def fnTab : List (ℕ × Bool × ℤ) :=
@@tablenames@@
@@else@@
def fnTab : List (ℕ × Bool × ℤ) := [
@@table@@]
@@fi@@

@@if manyfunctions@@
/-- The same table as one number, for a fast lookup: 80 bits for each function, first the key with 64
bits, then the mark, then the number `q + 2 ^ 14`. -/
def fnPacked : ℕ :=
  @@packed@@

/-- The 80 bits of the function `i`. -/
def fnEntry (i : ℕ) : ℕ := Nat.land (Nat.shiftRight fnPacked (80 * i)) 0xffffffffffffffffffff

/-- The key of the function `i`. -/
def fnKey (i : ℕ) : ℕ := Nat.land (fnEntry i) 0xffffffffffffffff

/-- The mark that the function `i` converges on the mass shell. -/
def fnConv (i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight (fnEntry i) 64) 1) 1

/-- The number `q` of the rate `t ^ (-q / 16)` of the function `i` at infinity. -/
def fnRate (i : ℕ) : ℤ := Int.sub (Nat.shiftRight (fnEntry i) 65) 16384

/-- **The number has the entries of the table.** -/
theorem fnTab_eq : fnTab = (List.range @@NF@@).map fun i => (fnKey i, fnConv i, fnRate i) := by
  decide +kernel

/-- The entry of a function is in the table. -/
theorem mem_fnTab {i : ℕ} (hi : i < @@NF@@) : (fnKey i, fnConv i, fnRate i) ∈ fnTab := by
  rw [fnTab_eq]
  exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

@@else@@
/-- The key of the function `i`. -/
def fnKey (i : ℕ) : ℕ := (fnTab.getD i (0, false, 0)).1

/-- The mark that the function `i` converges on the mass shell. -/
def fnConv (i : ℕ) : Bool := (fnTab.getD i (0, false, 0)).2.1

/-- The number `q` of the rate `t ^ (-q / 16)` of the function `i` at infinity. -/
def fnRate (i : ℕ) : ℤ := (fnTab.getD i (0, false, 0)).2.2

@@fi@@
/-- The marks of the @@WMARK@@ that do not depend on `z`. -/
def fnCst (i : ℕ) : Bool := [@@constants@@].contains i

@@if squares@@
/-- The label of the function has no squared numerator. -/
def noSquare (i : ℕ) : Bool := (List.range 14).all fun a => !Nat.beq (dgt (fnKey i) a) 4

/-- The factor of the function `j`: the first numerator of a further family is `2 v ⬝ w`, so the
factor is `1 / 2` for a simple numerator and `1 / 4` for a squared one. -/
noncomputable def half (j : ℕ) : ℝ :=
  bif Nat.blt (fnKey j / 16 ^ 14) 17 then 1 else bif noSquare j then 1 / 2 else 1 / 4
@@else@@
/-- The factor of the function `j`: the first numerator of a further family is `2 v ⬝ w`. -/
noncomputable def half (j : ℕ) : ℝ := bif Nat.blt (fnKey j / 16 ^ 14) 17 then 1 else 1 / 2
@@fi@@

/-- The factor of a function is not zero. -/
theorem half_ne (j : ℕ) : half j ≠ 0 := by
@@if squares@@
  unfold half; cases Nat.blt (fnKey j / 16 ^ 14) 17 <;> cases noSquare j <;> norm_num
@@else@@
  unfold half; cases Nat.blt (fnKey j / 16 ^ 14) 17 <;> norm_num
@@fi@@

/-- **The function `i`** at the external square `t - 1`: the limit of its label for `d → 4`, times
the factor `half`. -/
noncomputable def fnT (i : ℕ) (t : ℝ) : ℝ :=
  half i * limUnder toFour fun d => (probAll.packVal 14 d (1 - t) (fnKey i)).re

/-- A function is the limit of its label. -/
theorem fnT_eq {i : ℕ} {t L : ℝ}
    (h : Tendsto (fun d => probAll.packVal 14 d (1 - t) (fnKey i)) toFour (𝓝 (L : ℂ))) :
    fnT i t = half i * L := by
  have h1 := (Complex.continuous_re.tendsto _).comp h
  rw [fnT]
  exact congrArg _ h1.limUnder_eq

/-- The table has @@NF@@ rows. -/
theorem length_fnTab : fnTab.length = @@NF@@ := by decide +kernel

/-- Each key belongs to one of the @@WFAM@@ families. -/
theorem fnKey_lt : ∀ i < @@NF@@, fnKey i / 16 ^ 14 < @@NFAM@@ := by decide +kernel

end @@NS@@
