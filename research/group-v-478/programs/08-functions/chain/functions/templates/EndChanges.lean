/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import @@NS@@.EndHosts

/-!
# The functions with a numerator: the changes of the families

A product `2 v ⬝ w` of two momenta is an integer combination of the lines and numerators of a host,
of `1` and of `z`.

* `endChg s`: the combinations, written as changes of the families for the external square `s t`;
* `rowOk`: the check that a label of a further family is a combination of labels of its host. A row
  has the number of the function, its label, and the terms: a label of the host, the power of `z`,
  and the coefficient.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.Algebra.CompactCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace @@NS@@

/-- The unit matrix. -/
def unit5 : List (List ℤ) :=
  [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]

/-- The eleven lines are the same. -/
def same11 : List (ℕ × ℕ) := (List.range 11).map fun a => (a, a)

/-- The change from the family `k` to its host `k'`. The first numerator is the combination `l` of
the forms of the host, where the form `a` has the number `a + 2`, plus the constant `c` and `e`
times the external square `s t`. The other two numerators are the same. -/
def endC (s : ℤ) (k k' : ℕ) (e c : ℤ) (l : List (ℕ × ℤ)) : Chg :=
  ⟨k, k', unit5, unit5, same11, 1, (List.range 4).map fun a => (List.range 11).map fun b =>
    if a = b then 1 else 0, 1, List.replicate 11 (0, []) ++
      [(e, (0, c) :: (1, s * e) :: l), (0, [(14, 1)]), (0, [(15, 1)])]⟩

@@chgparts@@
/-- **The products as combinations of the forms of the hosts**, for the external square `s t`. -/
def endChg (s : ℤ) : List Chg :=
@@chgnames@@

/-- The change for the label `κ`. -/
def chgOf (s : ℤ) (κ : ℕ) : Chg :=
  (endChg s).getD (κ / 16 ^ 14 - 17) (endC s 17 1 0 0 [(13, 1)])

/-- The check of a row: the label belongs to a further family, and the terms are those of the change
of the family. In the terms the parameter is `t` with `z = -s t`. -/
def rowOk (s : ℤ) (r : ℕ × ℕ × List (ℕ × ℕ × ℤ)) : Bool :=
  let m := chgOf s r.2.1
  decide (r.2.1 / 16 ^ 14 = m.k) && (decide (m.k < @@NFAM@@) && (decide (m.k' < 17) &&
@@if squares@@
  (decide (m.D = 1) && (Nat.ble (digSum 14 (m.num 14 r.2.1)) 2 &&
  ((List.range 14).all (fun a => bif Nat.blt a 11 then Nat.ble 2 (dgt r.2.1 a) else
@@else@@
  (decide (m.D = 1) && (decide (digSum 14 (m.num 14 r.2.1) = 1) &&
  ((List.range 14).all (fun a => bif Nat.blt a 11 then Nat.ble 1 (dgt r.2.1 a) else
@@fi@@
    Nat.ble (dgt r.2.1 a) 6) &&
  (decide (m.ls = same11) && decide ((((expn m.fs (m.num 14 r.2.1)).filter fun u =>
    decide (u.2 ≠ 0)).map fun u => (m.base 14 r.2.1 - u.1 / 16, u.1 % 16, u.2)).Perm
      (r.2.2.map fun u => (u.1, u.2.1, (-s) ^ u.2.1 * u.2.2)))))))))

end @@NS@@
