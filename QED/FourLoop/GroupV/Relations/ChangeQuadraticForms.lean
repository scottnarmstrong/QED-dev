/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.ChangeMatrixRows

/-!
# Change Quadratic Forms

Encoding quadratic forms and bounding their coefficients after a change of variables.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert
namespace QED.FourLoop.GroupV.Relations.ChangeProof

/-- The coefficient of the mixed monomial with momentum indices `i` and `j`. -/
def mixed (u v : Fin 5 → ℤ) (i j : Fin 5) : ℤ :=
  u i * v j + v i * u j

/-- Coefficients of the product of two linear forms, followed by the
constant and parameter coefficients. The indices are the packed lane numbers. -/
def quadAt (u v : Fin 5 → ℤ) (a b : ℤ) : ℕ → ℤ
  | 0 => u 0 * v 0
  | 1 => mixed u v 0 1
  | 2 => u 1 * v 1
  | 4 => mixed u v 0 2
  | 5 => mixed u v 1 2
  | 8 => u 2 * v 2
  | 9 => mixed u v 0 3
  | 10 => mixed u v 1 3
  | 11 => mixed u v 0 4
  | 12 => mixed u v 1 4
  | 13 => mixed u v 2 3
  | 15 => mixed u v 2 4
  | 18 => u 3 * v 3
  | 20 => mixed u v 3 4
  | 22 => u 4 * v 4
  | 23 => a
  | 24 => b
  | _ => 0

/-- The coefficient vector of the two linear forms and their constant terms. -/
def quad (u v : Fin 5 → ℤ) (a b : ℤ) (l : Fin 25) : ℤ := quadAt u v a b l

private theorem quad_encode_base (B : ℤ) (u v : Fin 5 → ℤ) (a b : ℤ) :
    encode B (quad u v a b) =
      (∑ i : Fin 5, u i * B ^ eL i) * (∑ i : Fin 5, v i * B ^ eL i) + a * B ^ 23 + b * B ^ 24 := by
  unfold encode
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ, Fin.val_zero, quad, eL]
  norm_num [quadAt, mixed, List.getD]
  ring

/-- The encoding of the quadratic coefficient vector is the packed polynomial. -/
theorem quad_encode (u v : Fin 5 → ℤ) (a b : ℤ) :
    encode LBase (quad u v a b) = lin u * lin v + a * 2 ^ 736 + b * 2 ^ 768 := by
  have h : ∀ n m : ℕ, n = 32 * m → (2 : ℤ) ^ n = LBase ^ m := fun n m h => by rw [h, pow_mul]
  rw [quad_encode_base, h 736 23 rfl, h 768 24 rfl]
  rfl

/-- The coefficient of the monomial of two momenta in the product of two linear forms, doubled on
the diagonal, is the symmetric expression `mixed`. -/
theorem quad_hit (u v : Fin 5 → ℤ) (a b : ℤ) (i j : Fin 5) :
    (if i = j then 2 else 1) * quadAt u v a b (eL i + eL j) = mixed u v i j := by
  fin_cases i <;> fin_cases j <;> norm_num [quadAt, mixed, eL, List.getD] <;> ring

/-- The lane of every monomial of two momenta is below `23`. -/
theorem big_lanes : ∀ i j : Fin 5, eL i + eL j < 23 := by decide

/-- Bounds quadratic coefficients using the input coefficient bounds. -/
theorem quad_bound {u v : Fin 5 → ℤ} {a b M C : ℤ} (hM : 0 ≤ M)
    (hu : ∀ i, |u i| ≤ M) (hv : ∀ i, |v i| ≤ M)
    (ha : |a| ≤ C) (hb : |b| ≤ C) (hMC : 2 * (M * M) ≤ C) (l : Fin 25) :
    |quad u v a b l| ≤ C := by
  have hp i j : |u i * v j| ≤ M * M := by
    rw [abs_mul]
    exact mul_le_mul (hu i) (hv j) (abs_nonneg _) hM
  have hd i : |u i * v i| ≤ C := by
    have hnn : 0 ≤ M * M := mul_nonneg hM hM
    exact (hp i i).trans (by omega)
  have hm i j : |mixed u v i j| ≤ C := by
    unfold mixed
    have h := abs_add_le (u i * v j) (v i * u j)
    rw [mul_comm (v i) (u j)] at h ⊢
    have hi := hp i j
    have hj := hp j i
    omega
  have hC : 0 ≤ C := ha.trans' (abs_nonneg _)
  have hl := l.isLt
  change |quadAt u v a b l.val| ≤ C
  generalize l.val = n at *
  interval_cases n <;> simp only [quadAt, abs_zero, ha, hb, hd, hm, hC]

/-- The quadratic coefficient vector of a host variable. -/
def varCoeff (w : Var) : Fin 25 → ℤ :=
  quad (fun i => w.u.getD i 0) (fun i => w.v.getD i 0) w.a w.b

/-- The coefficient vector of a host variable after substitution by the matrix. -/
def pullCoeff (x : List ℕ) (w : Var) : Fin 25 → ℤ :=
  quad (fun i => pullX 4 (matX x) w.u i) (fun i => pullX 4 (matX x) w.v i) w.a w.b

/-- The packed form is congruent modulo `2 ^ 800` to the value of the linear form with these
coefficients. -/
theorem packF_mod (u : List ℤ) :
    (packF u : ℤ) ≡ lin (fun i => u.getD i 0) [ZMOD 2 ^ 800] := by
  unfold packF
  rw [sum_range_eq_fin]
  exact (toM_spec _).trans (by simp only [lin, LBase, pow_mul]; rfl)

/-- The packed polynomial of a variable is below `2 ^ 800`. -/
theorem qOf_lt (w : Var) : qOf w < 2 ^ 800 := Nat.mod_lt _ (by positivity)
/-- A packed form is below `2 ^ 800`. -/
theorem packF_lt (u : List ℤ) : packF u < 2 ^ 800 := by
  have key : ∀ (n : ℕ) (z : ℤ), (z % 2 ^ n).toNat < 2 ^ n := fun n z => by
    rw [Int.toNat_lt (Int.emod_nonneg _ (by positivity))]
    push_cast
    exact Int.emod_lt_of_pos z (by positivity)
  exact key _ _

/-- The packed polynomial of a variable is congruent modulo `2 ^ 800` to the positional sum of
its coefficients. -/
theorem qOf_mod (w : Var) :
    (qOf w : ℤ) ≡ encode LBase (varCoeff w) [ZMOD 2 ^ 800] := by
  unfold qOf varCoeff
  rw [Int.natCast_mod, Int.natCast_pow, show ((2 : ℕ) : ℤ) = 2 from rfl,
    Nat.cast_add, Nat.cast_mul, quad_encode]
  simpa only [add_assoc] using
    (Int.mod_modEq ..).trans (((packF_mod w.u).mul (packF_mod w.v)).add
      (toM_spec (w.a * 2 ^ 736 + w.b * 2 ^ 768)))

private theorem hvOf_u (w : Var) (i : Fin 5) :
    ((hvOf w).u.getD i 0 : ℤ) ≡ w.u.getD i 0 [ZMOD 2 ^ 800] := by
  have he : (hvOf w).u.getD i 0 = toM (w.u.getD i 0) := by
    change ((List.range 5).map fun i => toM (w.u.getD i 0)).getD i 0 = _
    simp [List.getD_eq_getElem?_getD, i.isLt]
  rw [he]
  exact toM_spec _

private theorem hvOf_v (w : Var) (i : Fin 5) :
    ((hvOf w).v.getD i 0 : ℤ) ≡ w.v.getD i 0 [ZMOD 2 ^ 800] := by
  have he : (hvOf w).v.getD i 0 = toM (w.v.getD i 0) := by
    change ((List.range 5).map fun i => toM (w.v.getD i 0)).getD i 0 = _
    simp [List.getD_eq_getElem?_getD, i.isLt]
  rw [he]
  exact toM_spec _

/-- The packed substitution agrees with the signed coefficient encoding modulo the word base. -/
theorem pull_mod {x : List ℕ} (hx : rowsOk x = true) (w : Var) :
    (pull (hvOf w) x : ℤ) ≡ encode LBase (pullCoeff x w) [ZMOD 2 ^ 800] := by
  obtain ⟨hl, hm, _⟩ := rows_spec hx
  have hu : ((hvOf w).u).length = 5 := rfl
  have hv : ((hvOf w).v).length = 5 := rfl
  unfold pullCoeff
  rw [quad_encode]
  change (↑(dotN (hvOf w).u x * dotN (hvOf w).v x + (hvOf w).c) : ℤ) ≡ _ [ZMOD 2 ^ 800]
  rw [Nat.cast_add, Nat.cast_mul]
  change _ + (toM (w.a * 2 ^ 736 + w.b * 2 ^ 768) : ℤ) ≡ _ [ZMOD 2 ^ 800]
  simpa only [add_assoc] using
    ((dot_mod hl hm hu (hvOf_u w)).mul (dot_mod hl hm hv (hvOf_v w))).add
      (toM_spec (w.a * 2 ^ 736 + w.b * 2 ^ 768))

/-- A sum of five products of numbers bounded by `B` and by `C` is at most `5 * (B * C)` in
absolute value. -/
theorem bound_linComb {u v : Fin 5 → ℤ} {B C : ℤ}
    (hB : 0 ≤ B) (hu : ∀ i, |u i| ≤ B) (hv : ∀ i, |v i| ≤ C) :
    |∑ i, u i * v i| ≤ 5 * (B * C) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => B * C) fun i _ => ?_).trans ?_
  · rw [abs_mul]
    exact mul_le_mul (hu i) (hv i) (abs_nonneg _) hB
  · simp

end QED.FourLoop.GroupV.Relations.ChangeProof
