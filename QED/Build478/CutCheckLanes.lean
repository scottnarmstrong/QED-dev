/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.CutCheckCore
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Values of integer polynomials at a power of two, and numbers side by side
-/

@[expose] public section

namespace QED.FourLoop.GroupV.CutCheck

open Polynomial
open QED.FourLoop.Passage.Leg (polL polL_nil polL_cons)

/-! ### A small polynomial that vanishes modulo a power of the base -/

/-- If all coefficients are smaller than `B`, and the value at `B` is divisible by `B ^ K`, then
the first `K` coefficients vanish. -/
theorem X_pow_dvd_of_eval {B : ℤ} {K : ℕ} : ∀ {p : ℤ[X]}, (∀ n, |p.coeff n| < B) →
    B ^ K ∣ p.eval B → X ^ K ∣ p := by
  induction K with
  | zero => intro p _ _; simp
  | succ K ih =>
    intro p hp h
    have hB : 0 < B := lt_of_le_of_lt (abs_nonneg _) (hp 0)
    have hs : p.eval B = p.divX.eval B * B + p.coeff 0 := by
      conv_lhs => rw [← divX_mul_X_add p]
      simp
    have h0 : p.coeff 0 = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd (m := B) ?_ (hp 0)
      have h1 : B ∣ p.eval B := (dvd_pow_self B (Nat.succ_ne_zero K)).trans h
      rw [hs] at h1
      exact (Int.dvd_add_right (Dvd.intro_left _ rfl)).mp h1
    have h2 : B ^ K ∣ p.divX.eval B := by
      rw [hs, h0, add_zero, pow_succ] at h
      exact Int.dvd_of_mul_dvd_mul_right hB.ne' h
    have h3 := ih (fun n => by rw [coeff_divX]; exact hp (n + 1)) h2
    rw [← divX_mul_X_add p, h0, C_0, add_zero, pow_succ]
    exact mul_dvd_mul_right h3 X

/-! ### The size of a list of coefficients -/

theorem norm_cons (c : ℤ) (p : List ℤ) : norm (c :: p) = norm p + c.natAbs := by
  cases c <;> rfl

/-- The coefficients of a product are bounded by the product of the sizes. -/
theorem abs_coeff_mul_le (p : List ℤ) {q : ℤ[X]} {b : ℕ} (hq : ∀ n, |q.coeff n| ≤ b) :
    ∀ n, |(polL p * q).coeff n| ≤ (norm p * b : ℕ) := by
  induction p with
  | nil => intro n; simp [norm]
  | cons c p ih =>
    intro n
    rw [polL_cons, add_mul, coeff_add, coeff_C_mul, norm_cons, mul_assoc]
    have h1 : |c * q.coeff n| ≤ c.natAbs * (b : ℤ) := by
      rw [abs_mul, Int.abs_eq_natAbs c]
      exact mul_le_mul_of_nonneg_left (hq n) (by positivity)
    have h2 : |(X * (polL p * q)).coeff n| ≤ ((norm p * b : ℕ) : ℤ) := by
      cases n with
      | zero => rw [coeff_X_mul_zero, abs_zero]; exact Int.natCast_nonneg _
      | succ n => rw [coeff_X_mul]; exact ih n
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by push_cast; ring

theorem abs_coeff_le (p : List ℤ) (n : ℕ) : |(polL p).coeff n| ≤ (norm p : ℤ) := by
  have h := abs_coeff_mul_le p (q := 1) (b := 1) (fun n => by
    rw [coeff_one]; split_ifs <;> simp) n
  simpa using h

/-! ### The value of a list of coefficients -/

/-- For small coefficients `horn` is the value plus a high power of the base. -/
theorem horn_spec {w : ℕ} : ∀ {p : List ℤ}, norm p < 2 ^ w → 1 ≤ horn w p ∧
    (horn w p : ℤ) = (polL p).eval ((2 : ℤ) ^ w) + 2 ^ (w * (32 + p.length)) := by
  intro p
  induction p with
  | nil =>
    intro _
    have h : horn w [] = 2 ^ (w * 32) := Nat.one_shiftLeft _
    rw [h]
    exact ⟨Nat.one_le_two_pow, by simp⟩
  | cons c p ih =>
    intro h
    rw [norm_cons] at h
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hs : (2 : ℤ) ^ (w * (32 + (c :: p).length)) =
        2 ^ (w * (32 + p.length)) * 2 ^ w := by
      rw [← pow_add, List.length_cons]; congr 1
    have hz : 2 ^ w ≤ horn w p * 2 ^ w := Nat.le_mul_of_pos_left _ h1
    rw [polL_cons, eval_add, eval_C, eval_mul, eval_X, hs]
    cases c with
    | ofNat a =>
      have e : horn w (Int.ofNat a :: p) = horn w p * 2 ^ w + a := by
        rw [← Nat.shiftLeft_eq]; rfl
      refine ⟨by rw [e]; have := Nat.two_pow_pos w; omega, ?_⟩
      rw [e]; push_cast; rw [h2, Int.ofNat_eq_natCast]; ring
    | negSucc a =>
      have e : horn w (Int.negSucc a :: p) = horn w p * 2 ^ w - (a + 1) := by
        rw [← Nat.shiftLeft_eq]; rfl
      have ha : (Int.negSucc a).natAbs = a + 1 := rfl
      rw [ha] at h
      refine ⟨by rw [e]; omega, ?_⟩
      rw [e, Nat.cast_sub (by omega)]; push_cast; rw [h2, Int.negSucc_eq]; ring

/-- Modulo a power of the base, `horn` is the value. -/
theorem horn_modEq {w K : ℕ} {p : List ℤ} (h : norm p < 2 ^ w) (hK : K ≤ 32) :
    (horn w p : ℤ) ≡ (polL p).eval ((2 : ℤ) ^ w) [ZMOD 2 ^ (w * K)] := by
  rw [(horn_spec h).2]
  refine (Int.modEq_iff_dvd.mpr ?_).symm
  rw [add_sub_cancel_left]
  exact pow_dvd_pow _ (Nat.mul_le_mul_left _ (by omega))

theorem low_eq (w K y : ℕ) : low w K y = y % 2 ^ (w * K) := rfl

theorem low_lt (w K y : ℕ) : low w K y < 2 ^ (w * K) := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem low_modEq (w K y : ℕ) : (low w K y : ℤ) ≡ y [ZMOD 2 ^ (w * K)] := by
  rw [low_eq]; push_cast; exact Int.mod_modEq _ _

theorem part_lt (w K c den : ℕ) (p : List ℤ) : part w K c den p < 2 ^ (w * K) := by
  cases p with
  | nil => exact Nat.two_pow_pos _
  | cons a p => exact low_lt _ _ _

theorem part_modEq {w K c den : ℕ} {p : List ℤ} (h : norm p < 2 ^ w) (hK : K ≤ 32) :
    (part w K c den p : ℤ) ≡ (c / den : ℕ) * (polL p).eval ((2 : ℤ) ^ w)
      [ZMOD 2 ^ (w * K)] := by
  cases p with
  | nil => simp [part]
  | cons a p =>
    refine (low_modEq _ _ _).trans ?_
    change ((c / den * horn w (a :: p) : ℕ) : ℤ) ≡ _ [ZMOD _]
    rw [Nat.cast_mul]
    exact (horn_modEq h hK).mul_left _

theorem opposite_le (w K k y : ℕ) : opposite w K k y ≤ 2 ^ (w * K) := by
  unfold opposite unlessZero
  cases Nat.beq y 0
  · exact Nat.sub_le _ _
  · exact Nat.zero_le _

theorem opposite_modEq (w K k y : ℕ) :
    (opposite w K k y : ℤ) ≡ -((2 : ℤ) ^ w) ^ k * y [ZMOD 2 ^ (w * K)] := by
  unfold opposite unlessZero
  cases h : Nat.beq y 0
  · change ((2 ^ (w * K) - low w K (y <<< (w * k)) : ℕ) : ℤ) ≡ _ [ZMOD _]
    rw [Nat.cast_sub (low_lt _ _ _).le]
    have h1 : ((2 ^ (w * K) : ℕ) : ℤ) ≡ 0 [ZMOD 2 ^ (w * K)] := by
      push_cast; exact Int.modEq_zero_iff_dvd.mpr dvd_rfl
    refine (h1.sub (low_modEq w K _)).trans ?_
    have e : (0 : ℤ) - y * 2 ^ (w * k) = -((2 : ℤ) ^ w) ^ k * y := by rw [pow_mul]; ring
    rw [Nat.shiftLeft_eq]; push_cast; rw [e]
  · have h := Nat.eq_of_beq_eq_true h
    subst h
    simp

/-! ### Numbers side by side -/

/-- The numbers `f s` side by side, as a sum. -/
def lanes (w cap : ℕ) (f : Slot → ℕ) : List Slot → ℕ
  | [] => 0
  | s :: S => f s + 2 ^ (w * (s.K + cap + 1)) * lanes w cap f S

theorem packAt_eq (w cap : ℕ) (f : Slot → ℕ) (S : List Slot) :
    ∀ k, packAt w cap f S k = 2 ^ k * lanes w cap f S := by
  induction S with
  | nil => intro k; rfl
  | cons s S ih =>
    intro k
    have h1 : packAt w cap f (s :: S) k = Bool.rec
        (f s <<< k + packAt w cap f S (k + w * (s.K + (cap + 1))))
        (packAt w cap f S (k + w * (s.K + (cap + 1)))) (Nat.beq (f s) 0) := rfl
    rw [h1, ih, Nat.shiftLeft_eq, lanes, ← Nat.add_assoc, pow_add]
    cases h : Nat.beq (f s) 0
    · ring
    · rw [Nat.eq_of_beq_eq_true h]; ring

theorem pack_eq (w cap : ℕ) (f : Slot → ℕ) (S : List Slot) :
    pack w cap f S = lanes w cap f S := by
  rw [pack, packAt_eq, pow_zero, one_mul]

theorem lanes_add (w cap : ℕ) (f g : Slot → ℕ) (S : List Slot) :
    lanes w cap f S + lanes w cap g S = lanes w cap (fun s => f s + g s) S := by
  induction S with
  | nil => rfl
  | cons s S ih => simp only [lanes, ← ih]; ring

theorem lanes_mul (w cap x : ℕ) (f : Slot → ℕ) (S : List Slot) :
    lanes w cap f S * x = lanes w cap (fun s => f s * x) S := by
  induction S with
  | nil => exact Nat.zero_mul _
  | cons s S ih => simp only [lanes, ← ih]; ring

theorem lanes_zero (w cap : ℕ) (S : List Slot) : lanes w cap (fun _ => 0) S = 0 := by
  induction S with
  | nil => rfl
  | cons s S ih => simp only [lanes, ih]; rfl

private theorem land_split {n a b m M : ℕ} (ha : a < 2 ^ n) (hm : m < 2 ^ n)
    (h : (a + 2 ^ n * b) &&& (m + 2 ^ n * M) = 0) : a &&& m = 0 ∧ b &&& M = 0 := by
  have hp := Nat.two_pow_pos n
  constructor
  · have h1 := congrArg (· % 2 ^ n) h
    simpa only [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hm, Nat.zero_mod] using h1
  · have h1 := congrArg (· / 2 ^ n) h
    simpa only [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha,
      Nat.div_eq_of_lt hm, Nat.zero_add, Nat.zero_div] using h1

/-- If the masked digits vanish and every number has enough room, then each number is divisible by
the power of the base that belongs to its orders. -/
theorem dvd_of_mask {w cap : ℕ} {f : Slot → ℕ} {S : List Slot}
    (hf : ∀ s ∈ S, f s < 2 ^ (w * (s.K + cap + 1)))
    (h : lanes w cap f S &&& mask w cap S = 0) : ∀ s ∈ S, 2 ^ (w * s.K) ∣ f s := by
  rw [mask, pack_eq] at h
  induction S with
  | nil => simp
  | cons s S ih =>
    have hm : 2 ^ (w * s.K) - 1 < 2 ^ (w * (s.K + cap + 1)) := by
      have h1 : 2 ^ (w * s.K) ≤ 2 ^ (w * (s.K + cap + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
      have := Nat.two_pow_pos (w * s.K)
      omega
    obtain ⟨h1, h2⟩ := land_split (hf s (by simp)) hm h
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rw [Nat.and_two_pow_sub_one_eq_mod] at h1
      exact Nat.dvd_of_mod_eq_zero h1
    · exact ih (fun t ht => hf t (by simp [ht])) h2 t ht

end QED.FourLoop.GroupV.CutCheck
