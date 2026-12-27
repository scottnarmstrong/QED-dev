/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.List.GetD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Rows of polynomials modulo 251

A test for `decide +kernel` of the recursion `P' = E P' - k E' P + P T` for rows of polynomials
with coefficients modulo 251, up to a power of the variable. A polynomial is stored as one number,
with one coefficient in each byte. For a product the coefficients are spread over the digits of a
larger base `B`, so that one multiplication of numbers gives all coefficients.

* `cp n c`: the polynomial with the lowest `n` bytes of `c` as coefficients.
* `wd`, `dd`: the values of `cp` and of its derivative at `B`.
* `ck`, `ck_sound`: the comparison of the digits of a value with stored bytes.
* `stepTest`, `step_sound`: one step of the recursion.
-/

@[expose] public section

open Polynomial
namespace QED.FourLoop.QuenchedLoop.Num.Red.Indep
noncomputable section

/-- The polynomial with the lowest `n` bytes of `c` as coefficients. -/
def cp (n c : ℕ) : ℕ[X] :=
  Nat.rec (fun _ => 0) (fun _ ih c => C (c % 256) + X * ih (c / 256)) n c

/-- The value of `cp n c` at `B`. -/
def wd (B n c : ℕ) : ℕ := Nat.rec (fun _ => 0) (fun _ ih c =>
  Nat.add (Nat.mod c 256) (Nat.mul B (ih (Nat.div c 256)))) n c

/-- The value of `i P + X P'` at `B`, for `P = cp n c`. -/
def dd (B n i c : ℕ) : ℕ := Nat.rec (fun _ _ => 0) (fun _ ih i c =>
  Nat.add (Nat.mul i (Nat.mod c 256)) (Nat.mul B (ih (Nat.succ i) (Nat.div c 256)))) n i c

/-- The digits of `V` in the base `B` are, modulo 251, the lowest `n` bytes of `c`. -/
def ck (B n V c : ℕ) : Bool := Nat.rec (fun _ _ => true) (fun _ ih V c =>
  and (Nat.beq (Nat.mod (Nat.mod V B) 251) (Nat.mod c 256)) (ih (Nat.div V B) (Nat.div c 256)))
  n V c

/-- The value at `B` of the sum of the products of the polynomials with the numbers in two lists.
The zeros of the first list are skipped. -/
def dotc (B q n : ℕ) (T S : List ℕ) : ℕ := List.rec (fun _ => 0) (fun t _ ih S =>
  List.rec 0 (fun s S _ => cond (Nat.beq t 0) (ih S)
    (Nat.add (Nat.mul (wd B q t) (wd B n s)) (ih S))) S) T S

/-- The value at `B` of the polynomial `j` of the next row. The factor `-k` is `251 - k`. -/
def nextVal (B q n k E : ℕ) (T S : List ℕ) (s : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul (wd B (Nat.succ q) E) (dd B n 1 (Nat.div s 256)))
    (Nat.mul (Nat.sub 251 k) (Nat.mul (dd B q 1 (Nat.div E 256)) (wd B (Nat.succ n) s))))
      (dotc B (Nat.succ q) (Nat.succ n) T S)

/-- **The test of one step** from the row `S`, with `n + 1` coefficients, to the row `S'`, with `n`
coefficients. -/
def stepTest (B q n k E : ℕ) (T : List (List ℕ)) (S S' : List ℕ) : Bool :=
  and (Nat.ble k 251) (and (Nat.beq S.length 29) ((List.range 29).all fun j =>
    and (Nat.beq (T.getD j []).length 29)
      (and (Nat.ble (Nat.succ (nextVal 1 q n k E (T.getD j []) S (S.getD j 0))) B)
        (ck B n (nextVal B q n k E (T.getD j []) S (S.getD j 0)) (S'.getD j 0)))))

/-! ### The meaning of the operations -/

theorem cp_succ (n c : ℕ) : cp (n + 1) c = C (c % 256) + X * cp n (c / 256) := rfl

theorem cp_zero (n : ℕ) : cp n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cp_succ, Nat.zero_div, ih]; simp

theorem cp_one (n : ℕ) : cp (n + 1) 1 = 1 := by
  rw [cp_succ, show 1 / 256 = 0 from rfl, cp_zero]; simp

theorem wd_eq (B n c : ℕ) : wd B n c = (cp n c).eval B := by
  induction n generalizing c with
  | zero => simp [wd, cp]
  | succ n ih =>
    have h : wd B (n + 1) c = c % 256 + B * wd B n (c / 256) := rfl
    rw [h, ih, cp_succ]; simp

theorem dd_eq (B n i c : ℕ) : dd B n i c =
    (C i * cp n c + X * derivative (cp n c)).eval B := by
  induction n generalizing i c with
  | zero => simp [dd, cp]
  | succ n ih =>
    have h : dd B (n + 1) i c = i * (c % 256) + B * dd B n (i + 1) (c / 256) := rfl
    rw [h, ih, cp_succ]
    simp
    ring

theorem dd_one (B n c : ℕ) : dd B n 1 (c / 256) = (derivative (cp (n + 1) c)).eval B := by
  rw [dd_eq, cp_succ]; simp

/-- The sum of the products of the polynomials with the numbers in two lists. -/
def dotp (q n : ℕ) : List ℕ → List ℕ → ℕ[X]
  | t :: T, s :: S => cp q t * cp n s + dotp q n T S
  | _, _ => 0

theorem dotc_eq (B q n : ℕ) : ∀ T S : List ℕ, dotc B q n T S = (dotp q n T S).eval B
  | [], S => by cases S <;> simp [dotc, dotp]
  | t :: T, [] => by simp [dotc, dotp]
  | t :: T, s :: S => by
    have h : dotc B q n (t :: T) (s :: S) = cond (Nat.beq t 0) (dotc B q n T S)
      (wd B q t * wd B n s + dotc B q n T S) := rfl
    rw [h, dotp, eval_add, eval_mul, ← wd_eq, ← wd_eq, ← dotc_eq B q n T S]
    rcases t with _ | t
    · simp [wd_eq, cp_zero]
    · rfl

theorem dotp_sum (q n : ℕ) : ∀ (N : ℕ) (T S : List ℕ), T.length = N → S.length = N →
    dotp q n T S = ∑ i : Fin N, cp q (T.getD i 0) * cp n (S.getD i 0)
  | 0, [], [], _, _ => by simp [dotp]
  | N + 1, t :: T, s :: S, h, h' => by
    rw [dotp, Fin.sum_univ_succ, dotp_sum q n N T S (by simpa using h) (by simpa using h')]
    simp

theorem ck_sound {B : ℕ} : ∀ {n V c : ℕ} {P : ℕ[X]}, V = P.eval B → P.eval 1 < B →
    ck B n V c = true → ∀ i < n, P.coeff i % 251 = (cp n c).coeff i
  | 0, _, _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, V, c, P, hV, hB, h, i, hi => by
    have h' : (Nat.beq (V % B % 251) (c % 256) && ck B n (V / B) (c / 256)) = true := h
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

/-! ### One step -/

/-- The reduction of the coefficients modulo 251. -/
def red : ℕ[X] →+* (ZMod 251)[X] := mapRingHom (Nat.castRingHom (ZMod 251))

/-- The polynomial `P` is given by the lowest `n` bytes of `c`, up to `X ^ n`. -/
def Rep (n c : ℕ) (P : (ZMod 251)[X]) : Prop := X ^ n ∣ P - red (cp n c)

theorem red_derivative (P : ℕ[X]) : red (derivative P) = derivative (red P) :=
  (derivative_map P _).symm

theorem step_sound {B q n k E : ℕ} {T : List (List ℕ)} {S S' : List ℕ}
    (h : stepTest B q n k E T S S' = true) {e : (ZMod 251)[X]}
    {t : Fin 29 → Fin 29 → (ZMod 251)[X]} {P : Fin 29 → (ZMod 251)[X]}
    (he : e = red (cp (q + 1) E))
    (ht : ∀ i j : Fin 29, t i j = red (cp (q + 1) ((T.getD j []).getD i 0)))
    (hP : ∀ j : Fin 29, Rep (n + 1) (S.getD j 0) (P j)) (j : Fin 29) :
    Rep n (S'.getD j 0) (e * derivative (P j) - k * derivative e * P j + ∑ i, P i * t i j) := by
  rw [stepTest, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hk, hS, h⟩ := h
  have h₀ := h j (List.mem_range.mpr j.2)
  rw [Bool.and_eq_true, Bool.and_eq_true] at h₀
  obtain ⟨hT, h₁, h₂⟩ := h₀
  replace hk : k ≤ 251 := Nat.le_of_ble_eq_true hk
  replace hS := Nat.eq_of_beq_eq_true hS
  replace hT := Nat.eq_of_beq_eq_true hT
  set s := S.getD j 0
  set R : ℕ[X] := cp (q + 1) E * derivative (cp (n + 1) s) +
    C (251 - k) * (derivative (cp (q + 1) E) * cp (n + 1) s) +
      ∑ i : Fin 29, cp (q + 1) ((T.getD j []).getD i 0) * cp (n + 1) (S.getD i 0) with hR
  have val (B : ℕ) : nextVal B q n k E (T.getD j []) S s = R.eval B := by
    have : nextVal B q n k E (T.getD j []) S s = wd B (q + 1) E * dd B n 1 (s / 256) +
      (251 - k) * (dd B q 1 (E / 256) * wd B (n + 1) s) +
        dotc B (q + 1) (n + 1) (T.getD j []) S := rfl
    rw [this, dd_one, dd_one, wd_eq, wd_eq, dotc_eq, dotp_sum _ _ 29 _ _ hT hS, hR]
    simp only [eval_add, eval_mul, eval_C]
  have b₁ : R.eval 1 < B := by rw [← val]; exact Nat.le_of_ble_eq_true h₁
  have c := ck_sound (val B) b₁ h₂
  have d₁ : X ^ n ∣ red R - red (cp n (S'.getD j 0)) := by
    rw [X_pow_dvd_iff]
    intro i hi
    have := congrArg (Nat.cast (R := ZMod 251)) (c i hi)
    rw [ZMod.natCast_mod] at this
    simp only [red, coeff_sub, coe_mapRingHom, coeff_map, eq_natCast, this, sub_self]
  have d₀ (i : Fin 29) : X ^ n ∣ P i - red (cp (n + 1) (S.getD i 0)) :=
    (pow_dvd_pow X n.le_succ).trans (hP i)
  have d₂ : X ^ n ∣ derivative (P j) - red (derivative (cp (n + 1) s)) := by
    rw [red_derivative, ← derivative_sub]
    exact pow_sub_one_dvd_derivative_of_pow_dvd (hP j)
  have hk' : red (C (251 - k)) = -(k : (ZMod 251)[X]) := by
    have e₁ : red (C (251 - k)) = ((251 - k : ℕ) : (ZMod 251)[X]) := by simp [red]
    have e₂ : ((251 : ℕ) : (ZMod 251)[X]) = 0 := CharP.cast_eq_zero _ 251
    rw [e₁, Nat.cast_sub hk, e₂, zero_sub]
  have e₃ : (e * derivative (P j) - k * derivative e * P j + ∑ i, P i * t i j) -
      red (cp n (S'.getD j 0)) =
      e * (derivative (P j) - red (derivative (cp (n + 1) s))) -
        k * derivative e * (P j - red (cp (n + 1) s)) +
        ∑ i, t i j * (P i - red (cp (n + 1) (S.getD i 0))) +
        (red R - red (cp n (S'.getD j 0))) := by
    rw [hR]
    simp only [map_add, map_mul, map_sum, hk', ← ht, ← he, red_derivative, mul_sub,
      Finset.sum_sub_distrib, mul_comm (P _)]
    ring
  rw [Rep, e₃]
  exact dvd_add (dvd_add (dvd_sub (d₂.mul_left _) ((d₀ j).mul_left _))
    (Finset.dvd_sum fun i _ => (d₀ i).mul_left _)) d₁

end
end QED.FourLoop.QuenchedLoop.Num.Red.Indep
end
