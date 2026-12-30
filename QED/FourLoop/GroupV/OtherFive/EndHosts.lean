/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Below
public import QED.FourLoop.Ends.Replace
import Mathlib.Tactic.FinCases

/-!
# Further families for the functions with a numerator of the other five sets

Some functions of the differential system have a product `2 v ⬝ w` of two momenta in the numerator
that is not one of the numerators of their host. For each such product there is a further family,
with the eleven lines of the host and with this product as the first numerator.

* `endHosts`, `probAll`: the further families, and the problem with all one hundred and twenty-four
  families. The families `0` to `16` are the hosts, `val_host`;
* `belowAll`, `fineAll`: every label has a value for `z < 1`; `fineAll_one` is the same at `z = 1`.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.Ends (furtherFams shell_further)

namespace QED.FourLoop.GroupV.OtherFive

/-- The host and the two forms `2 v` and `w` of each further family. -/
def endForms : List (ℕ × List ℤ × List ℤ) := [
  (0, [0, 0, 2, 0, 0], [0, 1, 1, 0, 0]), (0, [2, 0, 0, 0, 0], [0, 0, 1, 0, 0]),
  (3, [2, 0, 0, 0, 0], [0, 1, 0, 0, 0]), (0, [2, 0, 0, 0, 0], [0, 0, 1, 1, 0]),
  (1, [2, 0, 0, 0, 0], [0, 1, 1, 1, 0]), (1, [0, 0, 0, 2, 0], [0, 1, 0, 0, 0]),
  (14, [2, 0, 0, 0, 0], [0, 1, 0, 0, 0]), (1, [0, 2, 0, 0, 0], [0, 0, 1, 0, 0]),
  (5, [2, 0, 0, 0, 0], [1, 1, 0, 0, 0]), (10, [2, 0, 0, 0, 0], [0, 0, 1, 0, 0]),
  (1, [2, 0, 0, 0, 0], [0, 1, 0, 0, 0]), (1, [2, 0, 0, 0, 0], [0, 0, 0, 1, 0]),
  (6, [0, 0, 2, 0, 0], [0, 0, 0, 1, 0]), (9, [2, 2, 0, 0, 0], [0, 0, 1, 1, 0]),
  (9, [2, 0, 0, 0, 0], [1, 1, 0, 0, 0]), (4, [0, 0, 2, 0, 0], [0, 1, 1, 0, 0]),
  (11, [0, 0, 2, 0, 0], [0, 1, 1, 0, 0]), (10, [2, 0, 0, 0, 0], [0, 1, 0, 1, 0]),
  (2, [0, 2, 0, 0, 0], [0, 1, 0, 0, 0]), (2, [2, 0, 0, 0, 0], [0, 1, 0, 0, 0]),
  (1, [0, 0, 2, 0, 0], [0, 1, 1, 0, 0]), (4, [2, 0, 0, 0, 0], [0, 1, 0, 0, 0]),
  (5, [2, 0, 0, 0, 0], [0, 1, 0, 0, 0]), (5, [2, 0, 0, 0, 0], [0, 0, 1, 0, 0]),
  (5, [2, 0, 0, 0, 0], [0, 0, 0, 1, 0]), (5, [0, 0, 2, 0, 0], [0, 0, 0, 1, 0]),
  (9, [2, 0, 0, 0, 0], [0, 0, 1, 0, 0]), (14, [2, 0, 0, 0, 0], [0, 0, 1, 0, 0]),
  (0, [0, 2, 0, 0, 0], [0, 0, 1, 1, 0]), (1, [0, 0, 2, 0, 0], [1, 1, 0, 0, 0]),
  (1, [2, 0, 0, 0, 0], [0, 0, 1, 1, 0]), (4, [2, 0, 0, 0, 0], [0, 0, 1, 1, 0]),
  (4, [2, 2, 2, 0, 0], [0, 1, 1, 1, 0]), (4, [2, 0, 0, 0, 0], [0, 0, 0, 1, 0]),
  (5, [2, 0, 0, 0, 0], [0, 1, 1, 0, 0]), (6, [2, 0, 0, 0, 0], [0, 0, 0, 1, 0]),
  (8, [2, 0, 0, 0, 0], [0, 0, 1, 0, 0]), (8, [2, 0, 0, 0, 0], [1, 1, 0, 0, 0]),
  (8, [2, 0, 0, 0, 0], [1, 1, 1, 1, 0]), (8, [2, 0, 0, 0, 0], [0, 0, 1, 1, 0]),
  (8, [0, 0, 2, 0, 0], [0, 1, 1, 1, 0]), (8, [0, 0, 0, 2, 0], [1, 1, 0, 0, 0]),
  (8, [2, 2, 0, 0, 0], [1, 1, 1, 0, 0]), (8, [0, 2, 0, 0, 0], [0, 1, 1, 1, 0]),
  (8, [2, 0, 0, 0, 0], [0, 0, 0, 1, 0]), (8, [0, 0, 2, 0, 0], [0, 0, 1, 1, 0]),
  (9, [2, 0, 0, 0, 0], [0, 1, 0, 0, 0]), (9, [0, 2, 0, 0, 0], [0, 0, 1, 1, 0]),
  (9, [0, 2, 0, 0, 0], [0, 0, 1, 0, 0]), (10, [0, 0, 0, 2, 0], [1, 1, 0, 0, 0]),
  (10, [2, 0, 0, 0, 0], [1, 1, 1, 0, 0]), (1, [2, 0, 0, 0, 0], [0, 0, 1, 0, 0]),
  (1, [0, 2, 0, 0, 0], [0, 1, 0, 0, 0]), (9, [0, 2, 0, 0, 0], [1, 1, 0, 0, 0]),
  (9, [0, 2, 0, 0, 0], [0, 1, 1, 1, 0]), (9, [2, 2, 0, 0, 0], [1, 1, 0, 0, 0]),
  (6, [2, 0, 0, 0, 0], [0, 1, 1, 1, 0]), (4, [2, 2, 2, 0, 0], [1, 1, 1, 0, 0]),
  (6, [2, 0, 0, 0, 0], [0, 0, 1, 0, 0]), (14, [2, 0, 0, 0, 0], [0, 0, 0, 1, 0]),
  (9, [2, 2, 0, 0, 0], [1, 1, 1, 0, 0]), (15, [2, 0, 0, 0, 0], [0, 0, 1, 0, 0]),
  (6, [2, 0, 0, 0, 0], [0, 1, 0, 1, 0]), (4, [0, 0, 2, 0, 0], [1, 1, 1, 0, 0]),
  (4, [0, 2, 0, 0, 0], [0, 0, 0, 1, 0]), (9, [2, 0, 0, 0, 0], [1, 1, 1, 0, 0]),
  (4, [0, 2, 2, 0, 0], [0, 1, 1, 0, 0]), (9, [2, 2, 0, 0, 0], [1, 1, 1, 1, 0]),
  (8, [2, 0, 0, 0, 0], [1, 1, 1, 0, 0]), (8, [2, 2, 2, 0, 0], [0, 1, 1, 1, 0]),
  (8, [2, 2, 2, 2, 0], [1, 1, 1, 1, 0]), (8, [0, 2, 0, 0, 0], [1, 1, 0, 0, 0]),
  (9, [2, 0, 0, 0, 0], [0, 0, 0, 1, 0]), (10, [2, 2, 2, 2, 0], [1, 1, 1, 1, 0]),
  (9, [2, 2, 2, 0, 0], [0, 1, 1, 1, 0]), (9, [2, 2, 2, 2, 0], [1, 1, 1, 1, 0]),
  (5, [2, 2, 0, 0, 0], [1, 1, 0, 0, 0]), (5, [0, 2, 0, 0, 0], [0, 0, 0, 1, 0]),
  (10, [0, 2, 0, 0, 0], [0, 0, 1, 0, 0]), (8, [0, 0, 2, 0, 0], [1, 1, 1, 1, 0]),
  (8, [0, 2, 0, 0, 0], [1, 1, 1, 0, 0]), (10, [0, 2, 2, 2, 0], [0, 1, 0, 1, 0]),
  (10, [2, 2, 2, 0, 0], [1, 1, 1, 1, 0]), (2, [2, 0, 0, 0, 0], [0, 0, 1, 0, 0]),
  (8, [2, 0, 0, 0, 0], [0, 1, 0, 0, 0]), (8, [0, 2, 0, 0, 0], [0, 0, 0, 1, 0]),
  (10, [2, 0, 0, 0, 0], [0, 1, 0, 0, 0]), (11, [2, 0, 0, 0, 0], [0, 1, 0, 0, 0]),
  (4, [2, 0, 0, 0, 0], [1, 1, 0, 0, 0]), (4, [0, 2, 2, 2, 0], [0, 0, 1, 1, 0]),
  (8, [2, 2, 0, 0, 0], [0, 1, 1, 1, 0]), (6, [2, 2, 0, 0, 0], [0, 1, 0, 1, 0]),
  (15, [0, 2, 0, 0, 0], [1, 1, 1, 0, 0]), (6, [2, 2, 0, 0, 0], [0, 1, 1, 1, 0]),
  (6, [0, 2, 0, 0, 0], [1, 1, 1, 0, 0]), (15, [2, 2, 2, 0, 0], [1, 0, 1, 1, 0]),
  (15, [2, 0, 0, 0, 0], [1, 1, 1, 0, 0]), (9, [0, 0, 2, 0, 0], [0, 1, 1, 1, 0]),
  (10, [2, 2, 0, 0, 0], [0, 1, 0, 1, 0]), (9, [0, 0, 2, 0, 0], [1, 1, 1, 1, 0]),
  (10, [2, 2, 0, 0, 0], [1, 1, 1, 0, 0]), (10, [0, 2, 0, 0, 0], [1, 1, 1, 0, 0]),
  (10, [0, 2, 0, 0, 0], [1, 1, 1, 1, 0]), (6, [2, 0, 0, 0, 0], [0, 1, 0, 0, 0]),
  (4, [0, 0, 2, 0, 0], [1, 0, 0, 0, 0]), (4, [2, 0, 0, 0, 0], [0, 1, 1, 1, 0]),
  (8, [0, 0, 0, 2, 0], [0, 1, 1, 1, 0])]

/-- Further families: the lines of a host, and as the first numerator one product `2 v ⬝ w`. -/
def endHosts : List Sec := furtherFams hosts endForms

/-- All families, with the external square `s t`. -/
def probS (s : ℤ) : Prob := ⟨4, 0, s, hosts ++ endHosts⟩

/-- **All families with the external square `-z`.** The parameter is `z`. -/
def probAll : Prob := probS (-1)

/-- All families on the mass shell. -/
def probAllShell : Prob := ⟨4, -1, 0, hosts ++ endHosts⟩

/-- The external square of the problem with the sign `s` is `s z`. -/
theorem sq_probS (s : ℤ) (z : ℝ) : (probS s).sq z = s * z := by simp [Prob.sq, probS]

/-- The external square of the problem with all families is `-z`. -/
theorem sq_probAll (z : ℝ) : probAll.sq z = -z := by rw [probAll, sq_probS]; push_cast; ring

/-- The families `0` to `16` are the hosts. -/
theorem val_host (k : Fin 17) (d z : ℝ) (κ : ℕ) (hk : κ / 16 ^ 14 = k) :
    probAll.packVal 14 d z κ = prob.packVal 14 d z κ := by
  unfold Prob.packVal
  rw [hk]
  fin_cases k <;> rfl

/-- The further families satisfy the conditions on the mass shell: they have the lines of hosts. -/
theorem shellEnd (j : Fin 107) : probAllShell.Shell (17 + j) 0 1 :=
  shell_further (hosts := hosts) (nums := endForms) (fun k hk => shell ⟨k, hk⟩) (by decide)
    (by decide) j.isLt

/-- **All families satisfy the conditions on the mass shell.** -/
theorem shellAll (k : Fin 124) : probAllShell.Shell k 0 1 := by
  by_cases hk : (k : ℕ) < 17
  · have h := shell ⟨k, hk⟩
    have h1 : probAllShell.sec k = probShell.sec k := by
      change (hosts ++ endHosts).getD k _ = hosts.getD k _
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (show (k : ℕ) < hosts.length from hk)]
    exact ⟨fun t => by simp [Prob.sq, probAllShell], h.den, h.num, by rw [h1]; exact h.shell,
      by rw [h1]; exact h.base, by rw [h1]; exact h.signs⟩
  · have h := shellEnd ⟨k - 17, by omega⟩
    rwa [show 17 + (k - 17 : ℕ) = k by omega] at h

/-- No mass depends on the external square. -/
theorem b_probAll : ∀ k : Fin 124, ∀ h : Fin ((probAll.sec k).N + (probAll.sec k).M),
    ((probAll.sec k).var h).b = 0 := by
  decide +kernel

/-- **All families are below the threshold** for `z < 1`. -/
theorem belowAll (k : Fin 124) : probAll.Below k fun z => z < 1 := by
  have h := (shellAll k).below (fun i => b_probAll k ((probAll.sec k).lines i)) 0 (-1)
  exact ⟨h.line, h.photon, h.base, fun t ht => h.below t (by push_cast; linarith)⟩

/-- **All families are fine** for `z < 1`. -/
theorem fineAll {d z : ℝ} (hd : Irr d) (hz : z < 1) (k : Fin 124) : probAll.Fine d z k :=
  (belowAll k).fine hd hz

/-- The form of a family does not depend on `z`. -/
theorem form_probS (s s' : ℤ) (z z' : ℝ) (k : Fin 124) :
    ((probS s).sec k).form 4 z = ((probS s').sec k).form 4 z' := by
  refine congrArg₂ GaussForm.mk rfl (funext fun h => ?_)
  have hb := b_probAll k h
  change ((((probS s).sec k).var h).a : ℝ) + (((probAll.sec k).var h).b : ℝ) * z =
    (((probS s).sec k).var h).a + (((probAll.sec k).var h).b : ℝ) * z'
  rw [hb]
  simp

/-- At `z = 1`, on the mass shell, every label has a value too. -/
theorem fineAll_one {d : ℝ} (hd : Irr d) (k : Fin 124) : probAll.Fine d 1 k := by
  have h : probAllShell.Fine d 1 k := (shellAll k).fine hd (by norm_num)
  unfold Prob.Fine at h ⊢
  rw [show probAllShell.sq 1 = -1 by simp [Prob.sq, probAllShell]] at h
  rw [sq_probAll]
  exact h

/-- A label at the external square `-z` in the two notations. -/
theorem val_neg (d z : ℝ) (k : Fin 124) (κ : ℕ) (hk : κ / 16 ^ 14 = k) :
    probAll.packVal 14 d z κ = (probS 1).packVal 14 d (-z) κ := by
  unfold Prob.packVal
  rw [hk]
  change ((probS (-1)).sec k |>.form 4 z).val _ d (probAll.sq z) _ =
    ((probS 1).sec k |>.form 4 (-z)).val _ d ((probS 1).sq (-z)) _
  rw [form_probS (-1) 1 z (-z) k, sq_probAll, sq_probS]
  simp only [Int.cast_one, one_mul]
  rfl

end QED.FourLoop.GroupV.OtherFive
