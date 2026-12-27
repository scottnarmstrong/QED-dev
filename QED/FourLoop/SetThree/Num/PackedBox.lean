/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.CompactCert.Arith
public import QED.FourLoop.SetThree.Num.PackedLoad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reading a packed coefficient of a certificate

A certificate stores the coefficient of a master as a number `g`, whose digits at the positions given
by a box `B` are the coefficients of the polynomial `B.val g` in the squared mass `T` and `d - 4`.
`loadB` computes the value of this polynomial at a large point from the digits of `g`, as `loadN` does
for the packed polynomials with a header.

* `loadB_ok`: the result represents `B.val g`.
-/

@[expose] public section

open Filter Topology
open QED.Algebra.CompactCert QED.DimReg.GaussCert
open QED.FourLoop.QuenchedLoop.Num.Red

namespace QED.FourLoop.SetThree.Num

/-- The first `n` coefficients in a number: `H` bits at each multiple of `W`. -/
def boxRow (W H : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n + 1, x => ((x % 2 ^ H : ℕ) - (2 ^ (H - 1) : ℕ) : ℤ) :: boxRow W H n (x >>> W)

/-- Reads a packed polynomial of the box `B`, in the variables `T` and `d - 4`. As in `headK`, a
remainder is put below the digits. -/
noncomputable def loadB (X Y M N : ℕ) (B : Box) (g : ℕ) (c : Po → Bool) : Bool :=
  force (Nat.add (Nat.shiftLeft g (nat_lit 64)) (Nat.mod g (nat_lit 2305843009213693951))) fun x =>
    force (Nat.shiftLeft (nat_lit 1) B.H) fun P =>
    force (Nat.shiftLeft (nat_lit 1) (Nat.pred B.H)) fun h =>
    force (Nat.mod (Nat.mul N (Nat.mul h (oneV X B.D))) M) fun o =>
    force (Nat.mod (rowsV (rowV P B.W X x B.D) o Y (Nat.mul B.W (Nat.succ B.D)) B.E (nat_lit 64))
      M) fun v =>
    force (Nat.add (Nat.mul B.E (Nat.mul h (Nat.shiftLeft (nat_lit 1) B.D)))
      (Nat.mod x (nat_lit 2147483648))) fun b => c ⟨v, b, Nat.succ B.D⟩

theorem rowV_box (H W X x : ℕ) : ∀ n k : ℕ, (rowV (2 ^ H) W X x n k : ℤ) =
    valS X (boxRow W H n (x >>> k)) + (2 ^ (H - 1) : ℕ) * oneV X n
  | 0, _ => rfl
  | n + 1, k => by
    have h1 : rowV (2 ^ H) W X x (n + 1) k =
        (x >>> k) % 2 ^ H + X * rowV (2 ^ H) W X x n (k + W) := by
      change (x >>> k) % 2 ^ H + X * force (k + W) (rowV (2 ^ H) W X x n) = _
      rw [force_eq]
    have h2 : oneV X (n + 1) = X * oneV X n + 1 := rfl
    rw [h1, h2, boxRow, valS_cons, Nat.cast_add, Nat.cast_mul, rowV_box H W X x n,
      Nat.shiftRight_add]
    push_cast; ring

/-- The coefficients of `H` bits from the first `D` digits of `W` bits. -/
def cutRow (W H D : ℕ) (r : List ℤ) : List ℤ :=
  (r.take D).map fun a => (a + (2 ^ (W - 1) : ℕ)) % (2 ^ H : ℕ) - (2 ^ (H - 1) : ℕ)

theorem cutRow_digits {W H : ℕ} (h : H ≤ W) : ∀ D n x : ℕ, D ≤ n →
    cutRow W H D (digitsOf W n x) = boxRow W H D x
  | 0, _, _, _ => rfl
  | D + 1, 0, _, h1 => absurd h1 (by omega)
  | D + 1, n + 1, x, h1 => by
    have ih := cutRow_digits h D n (x >>> W) (by omega)
    rw [cutRow] at ih
    rw [digitsOf_succ, cutRow, List.take_succ_cons, List.map_cons, ih, boxRow]
    congr 2
    rw [sub_add_cancel, ← Int.natCast_mod, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h)]

theorem nrmS_box (W H : ℕ) : ∀ n x : ℕ,
    nrmS (boxRow W H n x) + 2 ^ (H - 1) ≤ 2 ^ (H - 1) * 2 ^ n
  | 0, _ => by simp [boxRow, nrmS]
  | n + 1, x => by
    have h1 := nrmS_box W H n (x >>> W)
    have h2 := digit_le H x
    rw [boxRow, nrmS_cons, pow_succ, ← mul_assoc]
    omega

theorem length_box (W H : ℕ) : ∀ n x : ℕ, (boxRow W H n x).length = n
  | 0, _ => rfl
  | n + 1, x => by rw [boxRow, List.length_cons, length_box W H n]

open QED.Quadrature.ListPoly (ev ev_nil ev_cons)

theorem ev_box (W H : ℕ) (s : ℝ) : ∀ n x : ℕ, ev (boxRow W H n x) s =
    ∑ i ∈ Finset.range n, ((((x / 2 ^ (W * i) % 2 ^ H : ℕ) : ℤ) - 2 ^ (H - 1) : ℤ) : ℝ) * s ^ i
  | 0, _ => rfl
  | n + 1, x => by
    rw [boxRow, ev_cons, ev_box W H s n, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) ?_
    · rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, pow_succ,
        show W + W * i = W * (i + 1) by ring]
      ring
    · simp

theorem pv_box {W H D : ℕ} (h : H ≤ W) (t s : ℝ) : ∀ k x : ℕ,
    pv ((rowsOf W (D + 1) k x).map (cutRow W H D)) t s =
      ∑ j ∈ Finset.range k, (∑ i ∈ Finset.range D,
        ((((x / 2 ^ (W * i + W * (D + 1) * j) % 2 ^ H : ℕ) : ℤ) - 2 ^ (H - 1) : ℤ) : ℝ) * s ^ i) *
          t ^ j
  | 0, _ => rfl
  | k + 1, x => by
    rw [rowsOf_succ, List.map_cons, pv_cons, cutRow_digits h _ _ _ (Nat.le_succ D), pv_box h t s k,
      Finset.sum_range_succ', Finset.mul_sum, add_comm, ev_box]
    refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) (by simp)
    rw [pow_succ', mul_left_comm]
    refine congrArg (· * _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
      show W * (D + 1) + (W * i + W * (D + 1) * j) = W * i + W * (D + 1) * (j + 1) by ring]

section

variable {W D J : ℕ}

theorem offset_ok {V o h M : ℕ} (hM : 0 < M) (a : ℤ) (e : (V : ℤ) = a + (h * o : ℕ)) :
    ((V + (M - 1) * (h * o) % M : ℕ) : ℤ) ≡ a [ZMOD M] := by
  have h1 : (((M - 1) * (h * o) % M : ℕ) : ℤ) ≡ -(h * o : ℕ) [ZMOD M] := by
    rw [Int.natCast_mod]
    refine (Int.mod_modEq _ _).trans ?_
    rw [Nat.cast_mul, Nat.cast_sub hM]
    exact Int.modEq_iff_dvd.2 ⟨-(h * o : ℕ), by push_cast; ring⟩
  rw [Nat.cast_add, e]
  simpa using (Int.ModEq.refl (a + (h * o : ℕ))).add h1

/-- **The loader for the coefficients of a certificate.** -/
theorem loadB_ok {B : Box} (hB : B.ok = true) (hF : B.F = 1) (g : ℕ) :
    Gives W D J (loadB (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) B g)
      fun t s => B.val g s t 1 := by
  intro c h
  have hH : B.H ≤ B.W := by
    rw [Box.ok, Bool.and_eq_true] at hB
    exact (Nat.le_add_right _ _).trans (Nat.le_of_ble_eq_true hB.2)
  simp only [loadB, force_eq] at h
  simp only [Nat.shiftLeft_eq', Nat.one_shiftLeft, Nat.mul_eq, mod_def', Nat.pred_eq_sub_one,
    Nat.add_eq, Nat.succ_eq_add_one] at h
  set x := g <<< 64 + g % 2305843009213693951 with hx
  have h1 : x >>> 64 = g := by
    rw [hx, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega
  refine ⟨_, h, ?_⟩
  have h2 := rows_rp (W := W) (D := D) (J := J) (w := B.W) (n := B.D + 1) (k := B.E) (x := x)
    (l := 64) (o := (2 ^ (W * D * J) - 1) * (2 ^ (B.H - 1) * oneV (2 ^ W + 1) B.D) %
      2 ^ (W * D * J)) (B := 2 ^ (B.H - 1) * 2 ^ B.D) (B' := x % 2147483648)
    (f := rowV (2 ^ B.H) B.W (2 ^ W + 1) x B.D) (g := cutRow B.W B.H B.D) (fun l => ?_)
    (fun y => ?_) (fun y => ?_)
  · refine h2.of_eq fun t s => ?_
    rw [h1, pv_box hH, Box.val, boxSum, hF, Finset.sum_range_one, pow_zero, mul_one]
    refine Finset.sum_congr rfl fun j _ => congrArg (· * _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [Box.coeff, mul_zero, add_zero]
    rfl
  · rw [cutRow_digits hH _ _ _ (Nat.le_succ _)]
    exact offset_ok (Nat.two_pow_pos _) _ (by exact_mod_cast rowV_box B.H B.W (2 ^ W + 1) x B.D l)
  · rw [cutRow_digits hH _ _ _ (Nat.le_succ _)]
    exact (Nat.le_add_right _ _).trans (nrmS_box B.W B.H B.D y)
  · rw [cutRow_digits hH _ _ _ (Nat.le_succ _), length_box]
    exact Nat.le_succ _

end

end QED.FourLoop.SetThree.Num

end
