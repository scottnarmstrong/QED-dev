/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.ResidualFrom
public import QED.Quadrature.ResidualJoin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular panels in the direction of decreasing time

`panel_down` takes the error at the right end of a panel to the left end. `panel_join_down` passes
from the left end of a panel to the right end of the panel before it.
-/

@[expose] public section
namespace QED.Quadrature.Residual
open Finset Set

noncomputable section

/-- The test `y * w ≤ x * w'` for the first `N` weights. -/
def leAll (N x y : ℕ) (w w' : List ℕ) : Bool :=
  (List.range N).all fun i => Nat.ble (Nat.mul y (w.getD i 0)) (Nat.mul x (w'.getD i 0))

/-- **From the right end of a panel to its left end.** The tests are those of `panel_from`. The
exponential in the error is replaced by a power of `3`. -/
theorem panel_down {b a wd n p g δ x y dn dd s c : ℕ} {A H : ℤ} {m : ℕ} {D : Code}
    {P : List Code} {R : List Row} {w : List ℕ} {d : List ℤ} {G : List (List (List ℤ))}
    {N : ℕ} (hN : w.length = N) {Y : ℝ → Fin N → ℝ} {e : ℝ}
    (hY : ∀ t ∈ Icc (mid A H s m - rad H s m) (mid A H s m + rad H s m),
      HasDerivAt Y (fun i => ∑ j, gmat d G t i j * Y t j) t)
    (h0 : (Nat.ble 1 m && Nat.ble 1 y && Nat.ble 1 δ && Nat.ble 1 s && Nat.ble 1 g &&
      Nat.ble 1 dd && decide (0 < H) && Nat.beq P.length w.length && noInh R) = true)
    (h1 : rows b a wd 0 n D P P R = true)
    (h2 : matchAll b g (A + H * (s : ℕ)) (H * (s : ℕ)) m D R d G = true)
    (h3 : rateAll A H m δ x y w d G s = true)
    (h4 : errAll (n * (g * dd)) (dn * (2 ^ p * (H.toNat * s * δ))) R w = true)
    (hc : (x / y * (2 * rad H s m) : ℝ) ≤ c) (he₀ : 0 ≤ e)
    (he : ∀ i, |Y (mid A H s m + rad H s m) i - val a p (P.getD i nil) 1| ≤
      (w.getD i 0 : ℝ) * e) (i : Fin N) :
    |Y (mid A H s m - rad H s m) i - val a p (P.getD i nil) (-1)| ≤
      (w.getD i 0 : ℝ) * (3 ^ c * (e + dn / dd * (2 * rad H s m))) := by
  have hr := (panel_residual h0 h1 h2 h3 h4).1
  have e₁ (i : Fin N) : fn a p P (mid A H s m) (rad H s m) (mid A H s m + rad H s m) i =
      val a p (P.getD i nil) 1 := by
    rw [fn, add_sub_cancel_left, div_self hr.ne']
  have e₂ (i : Fin N) : fn a p P (mid A H s m) (rad H s m) (mid A H s m - rad H s m) i =
      val a p (P.getD i nil) (-1) := by
    rw [fn, sub_sub_cancel_left, neg_div, div_self hr.ne']
  have h := panel_from hN hY h0 h1 h2 h3 h4 (τ := mid A H s m + rad H s m)
    ⟨by linarith, le_rfl⟩ (fun i => by rw [e₁]; exact he i) (mid A H s m - rad H s m)
    ⟨le_rfl, by linarith⟩ i
  rw [e₂] at h
  refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ ?_)
    (Nat.cast_nonneg _))
  · refine (Real.exp_le_exp.mpr hc).trans ?_
    rw [← mul_one (c : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  · positivity

/-- **The passage to the panel before.** The approximate solutions `P`, `P'` belong to the panel
and to the panel before it. The jump at the common end point is at most `w * η` in units of
`2 ^ (-p)`. -/
theorem panel_join_down {a a' p η x y x' y' N : ℕ} {P P' : List Code} {w w' : List ℕ}
    {Y : Fin N → ℝ} {e : ℝ} (hN : w.length = N) (hy : 0 < y) (he₀ : 0 ≤ e)
    (h : joinAll a' a η x' y' P' P w' w = true) (h' : leAll N x y w w' = true)
    (he : ∀ i, |Y i - val a p (P.getD i nil) (-1)| ≤ (w.getD i 0 : ℝ) * e) (i : Fin N) :
    |Y i - val a' p (P'.getD i nil) 1| ≤ (w'.getD i 0 : ℝ) * (x / y * (e + η / 2 ^ p)) := by
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have h₁ := (joinAll_get h i (by omega)).1
  have h₂ : y * w.getD i 0 ≤ x * w'.getD i 0 :=
    Nat.le_of_ble_eq_true (List.all_eq_true.mp h' i (List.mem_range.mpr i.2))
  have h₃ : (w.getD i 0 : ℝ) ≤ w'.getD i 0 * (x / y) := by
    rw [← mul_div_assoc, le_div_iff₀ hy']
    have : (y : ℝ) * w.getD i 0 ≤ x * w'.getD i 0 := by exact_mod_cast h₂
    linarith
  have h₄ : |(codeVal a' 1 (P'.getD i nil) : ℝ) - codeVal a (-1) (P.getD i nil)| ≤
      w.getD i 0 * η := by
    have h₅ : (((codeVal a' 1 (P'.getD i nil) - codeVal a (-1) (P.getD i nil)).natAbs : ℕ) : ℝ) ≤
        ((w.getD i 0 * η : ℕ) : ℝ) := Nat.cast_le.mpr h₁
    rw [Nat.cast_natAbs, Int.cast_abs] at h₅
    push_cast at h₅; exact h₅
  have e1 := val_int a' p (P'.getD i nil) 1
  have e2 := val_int a p (P.getD i nil) (-1)
  rw [Int.cast_one] at e1
  rw [Int.cast_neg, Int.cast_one] at e2
  have h₆ : |val a p (P.getD i nil) (-1) - val a' p (P'.getD i nil) 1| ≤
      w.getD i 0 * (η / 2 ^ p) := by
    rw [abs_sub_comm, e1, e2, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ p),
      ← mul_div_assoc]
    gcongr
  have h₇ := abs_sub_le (Y i) (val a p (P.getD i nil) (-1)) (val a' p (P'.getD i nil) 1)
  calc _ ≤ (w.getD i 0 : ℝ) * (e + η / 2 ^ p) := by rw [mul_add]; linarith [he i]
    _ ≤ w'.getD i 0 * (x / y) * (e + η / 2 ^ p) :=
        mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = _ := by ring

end
end QED.Quadrature.Residual
end
