/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DilVal

/-!
# Values of powers and of products over separate variables

* `hasVal_rpow`: a pure power of one variable is scaleless, its value is `0`.
* `HasVal.mul_split`: the value of a product of two functions of separate variables.
* `hasVal_three`: the same for three functions of one variable each.
-/

public section

open MeasureTheory Set

namespace QED.DimReg.DilVal

/-- **A pure power is scaleless.** -/
theorem hasVal_rpow {p : ℝ} (hp : p ≠ -1) :
    HasVal (fun b : Fin 1 → ℝ => ((b 0 ^ p : ℝ) : ℂ)) 0 := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have hc : (2 : ℝ) ^ (p + 1) ≠ 1 := (show p + 1 ≠ 0 from fun h => hp (by linarith)).lt_or_gt.elim
    (fun h0 => (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two h0).ne)
    fun h0 => (Real.one_lt_rpow one_lt_two h0).ne'
  let q : Dil (Fin 1) := ⟨fun _ => 1, 2, ((2 ^ (p + 1) : ℝ) : ℂ), h2, by exact_mod_cast hc⟩
  have h := (HasVal.zero (ι := Fin 1)).congr (g' := app [q] fun b => ((b 0 ^ p : ℝ) : ℂ))
    fun b hb => by
      have hb := mem_orth.1 hb 0
      simp only [app, dil, q, Finset.univ_unique, Finset.sum_const, Finset.card_singleton,
        one_smul, zpow_one]
      rw [Real.mul_rpow h2.le hb.le, Real.rpow_add h2, Real.rpow_one]
      push_cast
      ring
  simpa using h.of_sub_dil q

variable {ι P Q : Type*} [Fintype ι] [Fintype P] [Fintype Q]

/-- **The value of a product** of functions of separate variables. -/
theorem HasVal.mul_split (e : P ⊕ Q ≃ ι) {f : (P → ℝ) → ℂ} {g : (Q → ℝ) → ℂ} {v w : ℂ}
    (hf : HasVal f v) (hg : HasVal g w) :
    HasVal (fun x : ι → ℝ => f (fun i => x (e (.inl i))) * g fun j => x (e (.inr j))) (v * w) :=
  (hf.prod hg).comp_equiv e

/-- The value of a product of three functions of one variable each. -/
theorem hasVal_three {f g h : ℝ → ℂ} {u v w : ℂ} (hf : HasVal (fun b : Fin 1 → ℝ => f (b 0)) u)
    (hg : HasVal (fun b : Fin 1 → ℝ => g (b 0)) v)
    (hh : HasVal (fun b : Fin 1 → ℝ => h (b 0)) w) :
    HasVal (fun a : Fin 3 → ℝ => f (a 0) * g (a 1) * h (a 2)) (u * v * w) :=
  (hf.mul_split (finSumFinEquiv (m := 1) (n := 1)) hg).mul_split
    (finSumFinEquiv (m := 2) (n := 1)) hh

end QED.DimReg.DilVal
