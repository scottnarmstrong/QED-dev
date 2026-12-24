/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7FibFamilyV
public import QED.ThreeLoopE.SetEMastersI7FibFamilyA
public import QED.ThreeLoopE.SetEMastersI7FibFamilyLow
public import QED.ThreeLoopE.SetEMastersI7FibFamilyHigh

/-!
# The output of one integration of the I7 fiber is the input of the next

The regularized values at infinity produced by an integration are words whose letters move with
the next variable. Renaming the letters turns the output of each step into the input of the next.
-/

public section

open Set Real QED.Polylog

namespace QED.ThreeLoopE

section Input

variable (s y : ℝ) (c K : ℕ → ℝ → ℝ)

theorem i7Fib_input_append (F G : MwordTable.Input) :
    MwordTable.inputValue s c K (F ++ G) y =
      MwordTable.inputValue s c K F y + MwordTable.inputValue s c K G y := by
  simp [MwordTable.inputValue]

theorem i7Fib_input_scale (p : List ℤ) (F : MwordTable.Input) :
    MwordTable.inputValue s c K (i7FibScale p F) y =
      MwordSum.poly s p * MwordTable.inputValue s c K F y := by
  induction F with
  | nil => simp [MwordTable.inputValue, i7FibScale]
  | cons q F ih =>
    simp only [MwordTable.inputValue, i7FibScale, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, MwordSum.poly_mul]
    ring

variable {s y c}

/-- Renaming letters turns an integrated sum into the input of the next step. -/
theorem i7Fib_input_lift {τ σ : List ℕ} {Λ R : ℕ → ℝ} (hτ : ∀ k, c (τ.getD k 1) y = R k)
    (hσ : ∀ k, c (σ.getD k 1) y = Λ k) (r : ℕ) (G : MwordSum) :
    MwordTable.inputValue s c K (i7FibLift τ σ r G) y =
      G.value s Λ fun w => mwordInf (R r :: w.map R) := by
  induction G with
  | nil => simp [MwordTable.inputValue, i7FibLift]
  | cons p G ih =>
    have h1 (w : List ℕ) : (w.map fun i => τ.getD i 1).map (c · y) = w.map R := by
      rw [List.map_map]
      exact List.map_congr_left fun k _ => hτ k
    have h2 (w : List ℕ) : (w.map fun i => σ.getD i 1).map (c · y) = w.map Λ := by
      rw [List.map_map]
      exact List.map_congr_left fun k _ => hσ k
    rw [MwordSum.value_cons, ← ih]
    simp only [MwordTable.inputValue, i7FibLift, List.map_cons, List.sum_cons, List.prod_cons,
      MwordSum.keyValue, mwordK_nil, mul_one, List.map_map, Function.comp_def]
    simp only [hτ, hσ]

end Input

/-- Linear coefficients under the substitution `s = 1 / t`. -/
theorem i7Fib_rev_value {t : ℝ} (ht : t ≠ 0) (Λ : ℕ → ℝ) (Y : List ℕ → ℝ) {G : MwordSum}
    (hG : (G.all fun p => Nat.ble p.2.length 2) = true) :
    (i7FibRev G).value t Λ Y = t * G.value t⁻¹ Λ Y := by
  induction G with
  | nil => simp [i7FibRev]
  | cons p G ih =>
    rw [List.all_cons, Bool.and_eq_true] at hG
    have h1 := ih hG.2
    have h2 : MwordSum.poly t [p.2.getD 1 0, p.2.getD 0 0] = t * MwordSum.poly t⁻¹ p.2 := by
      obtain ⟨k, l⟩ := p
      match l, hG.1 with
      | [], _ => simp
      | [a], _ => simp
      | [a, b], _ =>
        simp only [List.getD_cons_zero, List.getD_cons_succ, MwordSum.poly_cons,
          MwordSum.poly_nil]
        field_simp
        ring
      | _ :: _ :: _ :: _, h => simp at h
    rw [i7FibRev, List.map_cons, MwordSum.value_cons, MwordSum.value_cons, h2, ← i7FibRev, h1]
    ring

/-- The three integrated sums of the second step are the input of the third. -/
theorem i7Fib_inA_value (K : ℕ → ℝ → ℝ) (s a : ℝ) :
    MwordTable.inputValue s (i7FibCA s) K i7FibInA a =
      i7FibOutV₁.value s (i7FibLimV s a)
        (fun w => mwordInf (i7FibRV s a 1 :: w.map (i7FibRV s a))) +
      i7FibOutV₂.value s (i7FibLimV s a)
        (fun w => mwordInf (i7FibRV s a 2 :: w.map (i7FibRV s a))) +
      i7FibOutV₃.value s (i7FibLimV s a)
        (fun w => mwordInf (i7FibRV s a 3 :: w.map (i7FibRV s a))) := by
  have hτ : ∀ k, i7FibCA s (i7FibTauA.getD k 1) a = i7FibRV s a k
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => by i7fib_ratio [i7FibTauA, i7FibCA, i7FibRV]
    | k + 7 => by simp [i7FibTauA, i7FibCA, i7FibRV]
  have hσ : ∀ k, i7FibCA s (i7FibSigmaA.getD k 1) a = i7FibLimV s a k
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => by
      i7fib_ratio [i7FibSigmaA, i7FibCA, i7FibLimV]
    | k + 14 => by simp [i7FibSigmaA, i7FibCA, i7FibLimV]
  rw [i7FibInA, i7Fib_input_append, i7Fib_input_append, i7Fib_input_lift K hτ hσ,
    i7Fib_input_lift K hτ hσ, i7Fib_input_lift K hτ hσ]

/-- The value of the third integration, without its prefactor. -/
@[expose] noncomputable def i7FibValueA (s : ℝ) : ℝ :=
  i7FibOutA.value s (i7FibLimA s) fun w => mwordInf (i7FibRA s 0 :: w.map (i7FibRA s))

private theorem i7Fib_outA_letters :
    (i7FibOutA.all fun p => (p.1.headD []).all fun k => Nat.ble k 4) = true := by decide +kernel

/-- The letters of the third output may be replaced beyond index `4`. -/
private theorem i7Fib_valueA_congr {s : ℝ} {R : ℕ → ℝ} (hR : ∀ k ≤ 4, i7FibRA s k = R k) :
    i7FibValueA s = i7FibOutA.value s (i7FibLimA s) fun w => mwordInf (R 0 :: w.map R) := by
  have h := i7Fib_outA_letters
  unfold i7FibValueA MwordSum.value
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [List.all_eq_true] at h
  have h1 := List.all_eq_true.1 (h p hp)
  have h2 : (p.1.headD []).map (i7FibRA s) = (p.1.headD []).map R :=
    List.map_congr_left fun k hk => hR k (Nat.le_of_ble_eq_true (h1 k hk))
  rw [MwordSum.keyValue, MwordSum.keyValue, h2, hR 0 (Nat.zero_le _)]

/-- The third output is the input of the last fibration for `b < 1 / 2`. -/
theorem i7Fib_inLow_value (K : ℕ → ℝ → ℝ) (s : ℝ) :
    MwordTable.inputValue s i7FibCLow K i7FibInLow s = i7FibValueA s := by
  have hσ : ∀ k, i7FibCLow (([0, 1, 5, 6, 7, 3, 8] : List ℕ).getD k 1) s = i7FibLimA s k
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => by i7fib_ratio [i7FibCLow, i7FibLimA]
    | k + 7 => by simp [i7FibCLow, i7FibLimA]
  have hR : ∀ k ≤ 4, i7FibRA s k = i7FibCLow (([0, 1, 2, 3, 4] : List ℕ).getD k 1) s := by
    intro k hk
    interval_cases k <;> i7fib_ratio [i7FibCLow, i7FibRA]
  rw [i7FibInLow, i7Fib_input_lift K
    (R := fun k => i7FibCLow (([0, 1, 2, 3, 4] : List ℕ).getD k 1) s) (fun _ => rfl) hσ,
    i7Fib_valueA_congr (R := fun k => i7FibCLow (([0, 1, 2, 3, 4] : List ℕ).getD k 1) s) hR]

/-- The third output at `1 / t` is the input of the last fibration for `b > 1 / 2`. -/
theorem i7Fib_inHigh_value (K : ℕ → ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    MwordTable.inputValue t i7FibCHigh K i7FibInHigh t = t * i7FibValueA t⁻¹ := by
  have hσ : ∀ k, i7FibCHigh (([0, 1, 5, 6, 7, 3, 8] : List ℕ).getD k 1) t = i7FibLimA t⁻¹ k
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => by i7fib_ratio [i7FibCHigh, i7FibLimA]
    | k + 7 => by simp [i7FibCHigh, i7FibLimA]
  have hR : ∀ k ≤ 4, i7FibRA t⁻¹ k = i7FibCHigh (([0, 1, 2, 3, 4] : List ℕ).getD k 1) t := by
    intro k hk
    interval_cases k <;> i7fib_ratio [i7FibCHigh, i7FibRA]
  rw [i7FibInHigh, i7Fib_input_lift K
    (R := fun k => i7FibCHigh (([0, 1, 2, 3, 4] : List ℕ).getD k 1) t) (fun _ => rfl) hσ,
    i7Fib_rev_value ht.ne' _ _ (by decide +kernel),
    i7Fib_valueA_congr (R := fun k => i7FibCHigh (([0, 1, 2, 3, 4] : List ℕ).getD k 1) t) hR]

end QED.ThreeLoopE
