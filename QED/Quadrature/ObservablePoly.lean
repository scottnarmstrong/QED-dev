/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedIndepPoly
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.List.GetD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Rows of polynomials modulo a small number: one step

`RedIndepPoly` has a test for the recursion `P' = E P' - k E' P + P T` for rows of 29 polynomials
modulo 251. Here is the same test for rows of `N` polynomials modulo any `p ≤ 256`. The
polynomials are stored in the same way, with one coefficient in each byte of a number (`cp`).

* `stepTest`: one step of the recursion, for `decide +kernel`.
* `step_sound`: what the test proves.
-/

@[expose] public section

open Polynomial
open QED.FourLoop.QuenchedLoop.Num.Red.Indep
  (cp wd dd dotc dotp cp_succ cp_zero wd_eq dd_one dotc_eq dotp_sum)
namespace QED.Quadrature.ObservableMod
noncomputable section

/-- The digits of `V` in the base `B` are, modulo `p`, the lowest `n` bytes of `c`. -/
def ck (p B n V c : ℕ) : Bool := Nat.rec (fun _ _ => true) (fun _ ih V c =>
  and (Nat.beq (Nat.mod (Nat.mod V B) p) (Nat.mod c 256)) (ih (Nat.div V B) (Nat.div c 256)))
  n V c

/-- The value at `B` of the polynomial `j` of the next row. The factor `-k` is `p - k`. -/
def nextVal (p B q n k E : ℕ) (T S : List ℕ) (s : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul (wd B (Nat.succ q) E) (dd B n 1 (Nat.div s 256)))
    (Nat.mul (Nat.sub p k) (Nat.mul (dd B q 1 (Nat.div E 256)) (wd B (Nat.succ n) s))))
      (dotc B (Nat.succ q) (Nat.succ n) T S)

/-- **The test of one step** from the row `S`, with `n + 1` coefficients, to the row `S'`, with `n`
coefficients. `T` has one list for each column of the matrix. -/
def stepTest (N p B q n k E : ℕ) (T : List (List ℕ)) (S S' : List ℕ) : Bool :=
  and (Nat.ble k p) (and (Nat.beq S.length N) ((List.range N).all fun j =>
    and (Nat.beq (T.getD j []).length N)
      (and (Nat.ble (Nat.succ (nextVal p 1 q n k E (T.getD j []) S (S.getD j 0))) B)
        (ck p B n (nextVal p B q n k E (T.getD j []) S (S.getD j 0)) (S'.getD j 0)))))

theorem ck_sound {p B : ℕ} : ∀ {n V c : ℕ} {P : ℕ[X]}, V = P.eval B → P.eval 1 < B →
    ck p B n V c = true → ∀ i < n, P.coeff i % p = (cp n c).coeff i
  | 0, _, _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, V, c, P, hV, hB, h, i, hi => by
    have h' : (Nat.beq (V % B % p) (c % 256) && ck p B n (V / B) (c / 256)) = true := h
    rw [Bool.and_eq_true] at h'
    have e := divX_mul_X_add P
    have e₁ : P.eval 1 = P.divX.eval 1 + P.coeff 0 := by
      conv_lhs => rw [← e]
      simp
    have e₂ : V = P.divX.eval B * B + P.coeff 0 := by
      rw [hV]; conv_lhs => rw [← e]
      simp
    have b₀ : P.coeff 0 < B := by omega
    have e₃ : V % B = P.coeff 0 := by
      rw [e₂, Nat.mul_add_mod', Nat.mod_eq_of_lt b₀]
    have e₄ : V / B = P.divX.eval B := by
      rw [e₂, Nat.add_div_of_dvd_right (dvd_mul_left _ _), Nat.mul_div_cancel _ (by omega),
        Nat.div_eq_of_lt b₀, add_zero]
    rcases i with _ | i
    · have := Nat.eq_of_beq_eq_true h'.1
      rw [e₃] at this
      rw [this, cp_succ]; simp
    · have := ck_sound e₄ (by omega) h'.2 i (Nat.lt_of_succ_lt_succ hi)
      rw [coeff_divX] at this
      rw [this, cp_succ]; simp

/-- The reduction of the coefficients modulo `p`. -/
def red (p : ℕ) : ℕ[X] →+* (ZMod p)[X] := mapRingHom (Nat.castRingHom (ZMod p))

/-- The polynomial `P` is given by the lowest `n` bytes of `c`, up to `X ^ n`. -/
def Rep (p n c : ℕ) (P : (ZMod p)[X]) : Prop := X ^ n ∣ P - red p (cp n c)

theorem red_derivative (p : ℕ) (P : ℕ[X]) :
    red p (derivative P) = derivative (red p P) := (derivative_map P _).symm

theorem step_sound {N p B q n k E : ℕ} {T : List (List ℕ)} {S S' : List ℕ}
    (h : stepTest N p B q n k E T S S' = true) {e : (ZMod p)[X]}
    {t : Fin N → Fin N → (ZMod p)[X]} {P : Fin N → (ZMod p)[X]}
    (he : e = red p (cp (q + 1) E))
    (ht : ∀ i j : Fin N, t i j = red p (cp (q + 1) ((T.getD j []).getD i 0)))
    (hP : ∀ j : Fin N, Rep p (n + 1) (S.getD j 0) (P j)) (j : Fin N) :
    Rep p n (S'.getD j 0) (e * derivative (P j) - k * derivative e * P j + ∑ i, P i * t i j) := by
  rw [stepTest, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hk, hS, h⟩ := h
  have h₀ := h j (List.mem_range.mpr j.2)
  rw [Bool.and_eq_true, Bool.and_eq_true] at h₀
  obtain ⟨hT, h₁, h₂⟩ := h₀
  replace hk : k ≤ p := Nat.le_of_ble_eq_true hk
  replace hS := Nat.eq_of_beq_eq_true hS
  replace hT := Nat.eq_of_beq_eq_true hT
  set s := S.getD j 0
  set R : ℕ[X] := cp (q + 1) E * derivative (cp (n + 1) s) +
    C (p - k) * (derivative (cp (q + 1) E) * cp (n + 1) s) +
      ∑ i : Fin N, cp (q + 1) ((T.getD j []).getD i 0) * cp (n + 1) (S.getD i 0) with hR
  have val (B : ℕ) : nextVal p B q n k E (T.getD j []) S s = R.eval B := by
    have : nextVal p B q n k E (T.getD j []) S s = wd B (q + 1) E * dd B n 1 (s / 256) +
      (p - k) * (dd B q 1 (E / 256) * wd B (n + 1) s) +
        dotc B (q + 1) (n + 1) (T.getD j []) S := rfl
    rw [this, dd_one, dd_one, wd_eq, wd_eq, dotc_eq, dotp_sum _ _ N _ _ hT hS, hR]
    simp only [eval_add, eval_mul, eval_C]
  have b₁ : R.eval 1 < B := by rw [← val]; exact Nat.le_of_ble_eq_true h₁
  have c := ck_sound (val B) b₁ h₂
  have d₁ : X ^ n ∣ red p R - red p (cp n (S'.getD j 0)) := by
    rw [X_pow_dvd_iff]
    intro i hi
    have := congrArg (Nat.cast (R := ZMod p)) (c i hi)
    rw [ZMod.natCast_mod] at this
    simp only [red, coeff_sub, coe_mapRingHom, coeff_map, eq_natCast, this, sub_self]
  have d₀ (i : Fin N) : X ^ n ∣ P i - red p (cp (n + 1) (S.getD i 0)) :=
    (pow_dvd_pow X n.le_succ).trans (hP i)
  have d₂ : X ^ n ∣ derivative (P j) - red p (derivative (cp (n + 1) s)) := by
    rw [red_derivative, ← derivative_sub]
    exact pow_sub_one_dvd_derivative_of_pow_dvd (hP j)
  have hk' : red p (C (p - k)) = -(k : (ZMod p)[X]) := by
    have e₁ : red p (C (p - k)) = ((p - k : ℕ) : (ZMod p)[X]) := by simp [red]
    have e₂ : ((p : ℕ) : (ZMod p)[X]) = 0 := CharP.cast_eq_zero _ p
    rw [e₁, Nat.cast_sub hk, e₂, zero_sub]
  have e₃ : (e * derivative (P j) - k * derivative e * P j + ∑ i, P i * t i j) -
      red p (cp n (S'.getD j 0)) =
      e * (derivative (P j) - red p (derivative (cp (n + 1) s))) -
        k * derivative e * (P j - red p (cp (n + 1) s)) +
        ∑ i, t i j * (P i - red p (cp (n + 1) (S.getD i 0))) +
        (red p R - red p (cp n (S'.getD j 0))) := by
    rw [hR]
    simp only [map_add, map_mul, map_sum, hk', ← ht, ← he, red_derivative, mul_sub,
      Finset.sum_sub_distrib, mul_comm (P _)]
    ring
  rw [Rep, e₃]
  exact dvd_add (dvd_add (dvd_sub (d₂.mul_left _) ((d₀ j).mul_left _))
    (Finset.dvd_sum fun i _ => (d₀ i).mul_left _)) d₁

end
end QED.Quadrature.ObservableMod
end
