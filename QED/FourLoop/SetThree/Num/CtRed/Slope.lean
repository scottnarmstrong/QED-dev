/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CtRed.Rows
public import QED.FourLoop.SetThree.Num.SectorSlope

/-!
# The derivatives of the labels of the sectors 25 and 26

In each of the two sectors one line has the squared mass `T`, in the sector 25 the line `0` and in
the sector 26 the line `1`. So the derivative of a value is one value.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.Algebra.CompactCert QED.Algebra.IBPCert QED.DimReg

namespace QED.FourLoop.SetThree.Num.CtRed

/-- The label with the power `j` raised. -/
def raise (j : ℕ) (n : List ℤ) : List ℤ := n.set j (n.getD j 0 + 1)

theorem slope_aux {d t : ℝ} (h : Gen d t) {k j : ℕ} (hk : k < 31)
    (h9 : (prob.sec k).N + (prob.sec k).M = 9) (hj : j < 9)
    (hb : ∀ i : Fin ((prob.sec k).N + (prob.sec k).M),
      ((prob.sec k).var i).b = if (i : ℕ) = j then 1 else 0)
    {n : List ℤ} (hn : labOk 9 [(fc 1, n)] = true) (hm : labOk 9 [(fc 1, raise j n)] = true)
    (ho : ∀ i : Fin ((prob.sec k).N + (prob.sec k).M), (prob.sec k).N ≤ i → n.getD i 0 ≤ 0) :
    HasDerivAt (fun t => prob.value d t (packLab k n))
      (-(n.getD j 0 : ℂ) * prob.value d t (packLab k (raise j n))) t := by
  simp only [labOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at hn hm
  have h1 (t : ℝ) := value_packLab_le (P := prob) (d := d) (t := t) h9 le_rfl hn.1 hn.2
  have h2 := value_packLab_le (P := prob) (d := d) (t := t) h9 le_rfl hm.1 hm.2
  simp only [h1, h2]
  have h3 := (fams k hk).hasDerivAt_val rfl h.irr h.pos h.posT (n := toVec _ n) ?_
  · refine h3.congr_deriv ?_
    rw [Finset.sum_eq_single (⟨j, by omega⟩ : Fin ((prob.sec k).N + (prob.sec k).M))]
    · have h4 : toVec ((prob.sec k).N + (prob.sec k).M) (raise j n) =
          toVec _ n + Pi.single ⟨j, by omega⟩ 1 := by
        funext i
        rw [Pi.add_apply, toVec, toVec, raise, List.getD_eq_getElem?_getD, List.getElem?_set]
        by_cases hi : (i : ℕ) = j
        · have hi' : i = ⟨j, by omega⟩ := Fin.ext hi
          rw [hi', Pi.single_eq_same]
          simp [hn.1, hj]
        · have hi' : i ≠ ⟨j, by omega⟩ := fun e => hi (congrArg Fin.val e)
          rw [ite_eq_right (Ne.symm hi), Pi.single_eq_of_ne hi', add_zero,
            List.getD_eq_getElem?_getD]
      rw [h4, hb, ite_eq_left rfl]
      simp only [toVec, Int.cast_one, one_mul, neg_mul]
    · intro i _ hi
      rw [hb, ite_eq_right fun e => hi (Fin.ext e)]
      simp
    · simp
  · intro i hi
    refine ho i (not_lt.1 fun hlt => hi ⟨⟨i, hlt⟩, Fin.ext rfl⟩)

/-- **The derivative of a value**, if the value with the raised power is reduced to `R`. The key of
the label is `κ`, that of the raised label is `κ'`, and `z` is the power of the massive line. -/
theorem slope_red {d t : ℝ} (h : Gen d t) {k j κ κ' : ℕ} {z : ℤ} (n : List ℤ)
    (hk : (decide (k = 25 ∧ j = 0 ∨ k = 26 ∧ j = 1) && (decide (packLab k n = κ) &&
      (decide (packLab k (raise j n) = κ') && (decide (n.getD j 0 = z) &&
        (labOk 9 [(fc 1, n)] && (labOk 9 [(fc 1, raise j n)] &&
          decide (n.getD 7 0 ≤ 0 ∧ n.getD 8 0 ≤ 0))))))) = true)
    {q : List PolyXY} (hq : ∀ f ∈ q, IsFac f) {R : CombL}
    (hr : facs (d : ℂ) (t : ℂ) q * prob.value d t κ' = cmb (prob.value d t) (d : ℂ) (t : ℂ) R) :
    HasDerivAt (fun t => prob.value d t κ)
      (-(z : ℂ) * (cmb (prob.value d t) (d : ℂ) (t : ℂ) R / facs (d : ℂ) (t : ℂ) q)) t := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hk
  rw [← hr, mul_div_cancel_left₀ _ (facs_ne_zero h hq), ← h2, ← h3, ← h4]
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine slope_aux h (by norm_num) rfl (by norm_num) (by decide +kernel) h5 h6 ?_
    have h9 : ∀ i : Fin 9, 7 ≤ (i : ℕ) → (i : ℕ) = 7 ∨ (i : ℕ) = 8 := by decide
    intro i hi
    rcases h9 i hi with e | e
    · rw [e]; exact h7
    · rw [e]; exact h8
  · refine slope_aux h (by norm_num) rfl (by norm_num) (by decide +kernel) h5 h6 ?_
    have h9 : ∀ i : Fin 9, 7 ≤ (i : ℕ) → (i : ℕ) = 7 ∨ (i : ℕ) = 8 := by decide
    intro i hi
    rcases h9 i hi with e | e
    · rw [e]; exact h7
    · rw [e]; exact h8

/-- A value of the sector 25 without the massive line does not depend on `T`. -/
theorem slope_zero {d t : ℝ} (h : Gen d t) {κ : ℕ} (n : List ℤ)
    (hk : (decide (packLab 25 n = κ) && (decide (n.getD 0 0 = 0) && (labOk 9 [(fc 1, n)] &&
      (labOk 9 [(fc 1, raise 0 n)] && decide (n.getD 7 0 ≤ 0 ∧ n.getD 8 0 ≤ 0))))) = true) :
    HasDerivAt (fun t => prob.value d t κ) 0 t := by
  have h1 := slope_red h (k := 25) (j := 0) (κ := κ) (z := 0) (q := []) n
    (κ' := packLab 25 (raise 0 n)) (R := [(packLab 25 (raise 0 n), fc 1)])
    (by simpa using hk) (by simp) (by simp [evL_fc])
  simpa using h1

end QED.FourLoop.SetThree.Num.CtRed
