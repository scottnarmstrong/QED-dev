/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedPoly
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kernel check of a table of expansions against differential equations

A function of the momentum `s` has the expansion `∑ n, s ^ n x_n / (r_0 ⋯ r_n)`, where the `x_n`
and the `r_n` are polynomials in `ε` with integer coefficients (`serP`). `rowK` checks that three
such tables satisfy a differential equation (`MRow`) up to a given order in `s`, and `rowK_ok` is
the meaning of the check. The numbers of `RedPoly` are used with `s` as the variable of finite
order and with `ε` as the other variable.
-/

@[expose] public section

open Polynomial QED.Algebra.CompactCert QED.DimReg.GaussCert QED.FourLoop.QuenchedLoop.Num.Red
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)

namespace QED.FourLoop.QuenchedLoop.Num

/-! ### Polynomials in `s` for a fixed `ε` -/

/-- The polynomial in `s` with the coefficients of `p`, for a fixed `ε`. -/
noncomputable def pvP (p : List (List ℤ)) (ε : ℝ) : ℝ[X] :=
  p.foldr (fun r P => C (ev r ε) + X * P) 0

theorem pvP_eval (p : List (List ℤ)) (s ε : ℝ) : (pvP p ε).eval s = pv p s ε := by
  induction p with
  | nil => simp [pvP]
  | cons r p ih =>
    have h : pvP (r :: p) ε = C (ev r ε) + X * pvP p ε := rfl
    rw [h, pv_cons, eval_add, eval_C, eval_mul, eval_X, ih]

/-- **The expansion of a table**: the coefficient of `s ^ n` is `x_n / (r_0 ⋯ r_n)`. -/
noncomputable def serP : List (List ℤ) → List (List ℤ) → ℝ → ℝ[X]
  | [], _, _ => 0
  | r :: rs, l, ε => C (ev r ε)⁻¹ * (C (ev (l.headD []) ε) + X * serP rs l.tail ε)

/-- The product of the denominators. -/
noncomputable def denV (rs : List (List ℤ)) (ε : ℝ) : ℝ := (rs.map (ev · ε)).prod

/-- The table times the product of the denominators. For `b = true` the coefficient of `s ^ m` has
the factor `n + m`. -/
noncomputable def serV (b : Bool) : List (List ℤ) → List (List ℤ) → ℕ → ℝ → ℝ → ℝ
  | [], _, _, _, _ => 0
  | _ :: rs, l, n, s, ε => ev (l.headD []) ε * denV rs ε * (if b then n else 1 : ℕ) +
      s * serV b rs l.tail (n + 1) s ε

theorem denV_cons (r : List ℤ) (rs : List (List ℤ)) (ε : ℝ) :
    denV (r :: rs) ε = ev r ε * denV rs ε := rfl

theorem serV_false (ε : ℝ) (s : ℝ) : ∀ (rs l : List (List ℤ)) (n : ℕ), denV rs ε ≠ 0 →
    serV false rs l n s ε = denV rs ε * (serP rs l ε).eval s
  | [], _, _, _ => by simp [serV, serP]
  | r :: rs, l, n, h => by
    rw [denV_cons] at h ⊢
    have h1 := left_ne_zero_of_mul h
    rw [serV, serP, serV_false ε s rs l.tail (n + 1) (right_ne_zero_of_mul h)]
    simp only [eval_mul, eval_add, eval_C, eval_X]
    field_simp
    simp

theorem serV_true (ε : ℝ) (s : ℝ) : ∀ (rs l : List (List ℤ)) (n : ℕ), denV rs ε ≠ 0 →
    serV true rs l n s ε = denV rs ε *
      (s * (derivative (serP rs l ε)).eval s + n * (serP rs l ε).eval s)
  | [], _, _, _ => by simp [serV, serP]
  | r :: rs, l, n, h => by
    rw [denV_cons] at h ⊢
    have h1 := left_ne_zero_of_mul h
    rw [serV, serP, serV_true ε s rs l.tail (n + 1) (right_ne_zero_of_mul h)]
    simp only [derivative_mul, derivative_add, derivative_C, derivative_X, eval_mul, eval_add,
      eval_C, eval_X, zero_mul, zero_add, one_mul]
    field_simp
    simp only [ite_true]
    push_cast
    ring

/-! ### The kernel functions -/

section Kernel

variable (W D J : ℕ)

/-- Reads a polynomial. -/
noncomputable def rdK (p : List (List ℤ)) (c : Po → Bool) : Bool :=
  loadK (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) p c

/-- The product. -/
noncomputable def muK (p q : Po) (c : Po → Bool) : Bool := mulK (2 ^ (W * D * J)) p q c

/-- The number for `s ^ i`. -/
def sPow (i : ℕ) : Po := ⟨2 ^ (W * D * i), 1, 0⟩

/-- The numbers for `serV` and for the product of the denominators. -/
noncomputable def serK (b : Bool) : List (List ℤ) → List (List ℤ) → ℕ → (Po → Po → Bool) → Bool
  | [], _, _, c => c .o (.nat 1)
  | r :: rs, l, n, c => serK b rs l.tail (n + 1) fun G P =>
      rdK W D J [r] fun r => muK W D J r P fun P' =>
        rdK W D J [l.headD []] fun x => muK W D J x P fun y =>
          muK W D J y (.nat (bif b then n else 1)) fun y =>
            muK W D J (sPow W D 1) G fun G => addK y G fun G => c G P'

/-- Subtracts the products of the polynomials of a list with the tables. -/
noncomputable def subK (rs : List (List ℤ)) (tab : ℕ → List (List ℤ)) :
    List (ℕ × ℕ × List (List ℤ)) → Po → (Po → Bool) → Bool
  | [], a, c => c a
  | (b, v, p) :: L, a, c => serK W D J false rs (tab b) 0 fun G _ =>
      rdK W D J p fun p => muK W D J p G fun p => muK W D J (sPow W D v) p fun p =>
        negK (2 ^ (W * D * J) - 1) p fun p => addK a p fun a => subK rs tab L a c

end Kernel

/-- **A differential equation** `s · s ^ w q g' = ∑ s ^ w p g_b + ∑ s ^ v p g_c`. The coefficients
are polynomials in `s` and `ε`. The list `own` contains the functions of the same block, `low` the
functions of earlier blocks. `M` is the order in `s` that is wanted. -/
structure MRow where
  /-- The power of `s` in the equations of the block. -/
  w : ℕ
  /-- The order. -/
  M : ℕ
  /-- The coefficient of the derivative. -/
  q : List (List ℤ)
  /-- The functions of the block. -/
  own : List (ℕ × List (List ℤ))
  /-- The functions of earlier blocks, with the power of `s`. -/
  low : List (ℕ × ℕ × List (List ℤ))

/-- All functions on the right side, with the power of `s`. -/
def MRow.all (R : MRow) : List (ℕ × ℕ × List (List ℤ)) :=
  (R.own.map fun e => (e.1, R.w, e.2)) ++ R.low

/-- The sum of the products of the coefficients with the expansions `P`. -/
noncomputable def sumP (P : ℕ → ℝ[X]) (L : List (ℕ × ℕ × List (List ℤ))) (ε : ℝ) : ℝ[X] :=
  (L.map fun e => X ^ e.2.1 * pvP e.2.2 ε * P e.1).sum

/-- The test at the end of a check. -/
def testK (W D J : ℕ) (a : Po) : Bool :=
  Nat.beq (Nat.mod a.v (2 ^ (W * D * J))) 0 && Nat.blt a.e D && Nat.blt (2 * a.n) (2 ^ W)

/-- **The check of a differential equation** for the table of number `a`. -/
noncomputable def rowK (W D : ℕ) (rs : List (List ℤ)) (tab : ℕ → List (List ℤ)) (R : MRow)
    (a : ℕ) : Bool :=
  serK W D (R.w + R.M + 1) true rs (tab a) 0 fun G _ =>
    rdK W D (R.w + R.M + 1) R.q fun q => muK W D (R.w + R.M + 1) q G fun q =>
      muK W D (R.w + R.M + 1) (sPow W D R.w) q fun q =>
        subK W D (R.w + R.M + 1) rs tab R.all q fun a =>
          testK W D (R.w + R.M + 1) a

section Sound

variable {W D J : ℕ}

theorem rdK_ok (p : List (List ℤ)) : Gives W D J (rdK W D J p) (pv p) := loadK_ok p

theorem sPow_ok (i : ℕ) : Rp W D J (sPow W D i) fun s _ => s ^ i :=
  ⟨2 ^ (W * D * i), ⟨[(0, i, 1)], by simp [pow_mul], by simp [sPow], by simp [sPow], by
    funext s ε
    simp⟩, by simp [sPow]⟩

/-- The product of two numbers, for functions. -/
theorem muK_ok {p q : Po} {a b : ℝ → ℝ → ℝ} (h : Rp W D J p a) (h' : Rp W D J q b) :
    Gives W D J (muK W D J p q) (a * b) := mulK_ok h h'

theorem serK_ok (b : Bool) : ∀ (rs l : List (List ℤ)) (n : ℕ) (c : Po → Po → Bool),
    serK W D J b rs l n c = true → ∃ G P, c G P = true ∧ Rp W D J G (serV b rs l n) ∧
      Rp W D J P fun _ ε => denV rs ε
  | [], l, n, c, h => ⟨_, _, h, Rp.zero, (nat_ok 1).of_eq fun _ _ => by simp [denV]⟩
  | r :: rs, l, n, c, h => by
    obtain ⟨G, P, h1, hG, hP⟩ := serK_ok b rs l.tail (n + 1) _ h
    obtain ⟨r', h2, hr⟩ := rdK_ok _ _ h1
    obtain ⟨P', h3, hP'⟩ := muK_ok hr hP _ h2
    obtain ⟨x, h4, hx⟩ := rdK_ok _ _ h3
    obtain ⟨y, h5, hy⟩ := muK_ok hx hP _ h4
    obtain ⟨z, h6, hz⟩ := muK_ok hy (nat_ok _) _ h5
    obtain ⟨u, h7, hu⟩ := muK_ok (sPow_ok 1) hG _ h6
    obtain ⟨t, h8, ht⟩ := addK_ok hz hu _ h7
    refine ⟨t, P', h8, ht.of_eq fun s ε => ?_, hP'.of_eq fun s ε => ?_⟩
    · simp only [Pi.add_apply, Pi.mul_apply, pv_cons, pv_nil, serV, mul_zero, add_zero, pow_one]
      cases b <;> rfl
    · simp [pv_cons, denV_cons]

/-- The sum over a list of functions. -/
noncomputable def sumV (rs : List (List ℤ)) (tab : ℕ → List (List ℤ))
    (L : List (ℕ × ℕ × List (List ℤ))) (s ε : ℝ) : ℝ :=
  (L.map fun e => s ^ e.2.1 * (pv e.2.2 s ε * serV false rs (tab e.1) 0 s ε)).sum

theorem subK_ok (rs : List (List ℤ)) (tab : ℕ → List (List ℤ)) :
    ∀ (L : List (ℕ × ℕ × List (List ℤ))) (a : Po) (f : ℝ → ℝ → ℝ) (c : Po → Bool), Rp W D J a f →
      subK W D J rs tab L a c = true →
        ∃ a', c a' = true ∧ Rp W D J a' fun s ε => f s ε - sumV rs tab L s ε
  | [], a, f, c, hf, h => ⟨a, h, hf.of_eq fun s ε => by simp [sumV]⟩
  | (b, v, p) :: L, a, f, c, hf, h => by
    obtain ⟨G, _, h1, hG, -⟩ := serK_ok false rs (tab b) 0 _ h
    obtain ⟨p', h2, hp⟩ := rdK_ok _ _ h1
    obtain ⟨x, h3, hx⟩ := muK_ok hp hG _ h2
    obtain ⟨y, h4, hy⟩ := muK_ok (sPow_ok v) hx _ h3
    obtain ⟨z, h5, hz⟩ := negK_ok hy _ h4
    obtain ⟨u, h6, hu⟩ := addK_ok hf hz _ h5
    obtain ⟨a', h7, ha⟩ := subK_ok rs tab L u _ c hu h6
    refine ⟨a', h7, ha.of_eq fun s ε => ?_⟩
    simp only [sumV, List.map_cons, List.sum_cons, Pi.add_apply, Pi.neg_apply, Pi.mul_apply]
    ring

/-- A combination `evL` as a polynomial in the second variable. -/
private theorem exists_poly (l : List (ℕ × ℕ × ℤ)) (ε : ℝ) :
    ∃ Q : ℝ[X], ∀ s, Q.eval s = evL l ε s := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons t l ih =>
    obtain ⟨Q, h⟩ := ih
    exact ⟨C (t.2.2 * ε ^ t.1) * X ^ t.2.1 + Q, fun s => by simp [h]⟩

theorem sumV_eq {rs : List (List ℤ)} {ε : ℝ} (h0 : denV rs ε ≠ 0) (tab : ℕ → List (List ℤ))
    (s : ℝ) (L : List (ℕ × ℕ × List (List ℤ))) : sumV rs tab L s ε = denV rs ε *
      (sumP (fun b => serP rs (tab b) ε) L ε).eval s := by
  induction L with
  | nil => simp [sumV, sumP]
  | cons e L ih =>
    have e3 : sumV rs tab (e :: L) s ε = s ^ e.2.1 * (pv e.2.2 s ε *
      serV false rs (tab e.1) 0 s ε) + sumV rs tab L s ε := rfl
    have e4 : sumP (fun b => serP rs (tab b) ε) (e :: L) ε = X ^ e.2.1 * pvP e.2.2 ε *
      serP rs (tab e.1) ε + sumP (fun b => serP rs (tab b) ε) L ε := rfl
    rw [e3, e4, ih, serV_false ε s _ _ _ h0, eval_add]
    simp only [eval_mul, eval_pow, eval_X, pvP_eval]
    ring

/-- **The meaning of the test**: the polynomial is divisible by `s ^ J`. -/
theorem dvd_of_test {z : Po} {f : ℝ → ℝ → ℝ} (hz : Rp W D J z f) (h : testK W D J z = true)
    {ε c : ℝ} (hc : c ≠ 0) {P : ℝ[X]} (hP : ∀ s, f s ε = c * P.eval s) : X ^ J ∣ P := by
  simp only [testK, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨l, hl⟩ := hz.divisible le_rfl (Nat.dvd_of_mod_eq_zero h.1.1) h.1.2 h.2
  obtain ⟨Q, hQ⟩ := exists_poly l (ε - 1)
  have key : C c * P = X ^ J * Q := Polynomial.funext fun s => by
    rw [eval_mul, eval_C, ← hP, hl, eval_mul, eval_pow, eval_X, hQ]
  rw [← (isUnit_C.2 (IsUnit.mk0 _ hc)).dvd_mul_left, key]
  exact dvd_mul_right _ _

/-- **The meaning of the check**: the expansions satisfy the differential equation up to the order
`w + M`. -/
theorem rowK_ok {rs : List (List ℤ)} {tab : ℕ → List (List ℤ)} {R : MRow} {a : ℕ}
    (h : rowK W D rs tab R a = true) {ε : ℝ} (h0 : denV rs ε ≠ 0) :
    X ^ (R.w + (R.M + 1)) ∣ X * (X ^ R.w * pvP R.q ε) * derivative (serP rs (tab a) ε) -
      sumP (fun b => serP rs (tab b) ε) R.all ε := by
  obtain ⟨G, _, h1, hG, -⟩ := serK_ok true rs (tab a) 0 _ h
  obtain ⟨q, h2, hq⟩ := rdK_ok _ _ h1
  obtain ⟨x, h3, hx⟩ := muK_ok hq hG _ h2
  obtain ⟨y, h4, hy⟩ := muK_ok (sPow_ok R.w) hx _ h3
  obtain ⟨z, h5, hz⟩ := subK_ok rs tab _ _ _ _ hy h4
  refine dvd_of_test (ε := ε) hz h5 h0 fun s => ?_
  simp only [Pi.mul_apply, serV_true ε s _ _ _ h0, sumV_eq h0]
  simp only [eval_mul, eval_sub, eval_X, eval_pow, pvP_eval]
  push_cast
  ring

/-- **The check of a linear relation** `s ^ v q u = ∑ s ^ v' p g_b` up to the order `J`, where `u`
is given by a table of its own. -/
noncomputable def combK (W D J : ℕ) (rs : List (List ℤ)) (tab : ℕ → List (List ℤ))
    (u : List (List ℤ)) (v : ℕ) (q : List (List ℤ)) (L : List (ℕ × ℕ × List (List ℤ))) : Bool :=
  serK W D J false rs u 0 fun G _ => rdK W D J q fun q => muK W D J q G fun q =>
    muK W D J (sPow W D v) q fun q => subK W D J rs tab L q fun a => testK W D J a

theorem combK_ok {rs : List (List ℤ)} {tab : ℕ → List (List ℤ)} {u q : List (List ℤ)} {v : ℕ}
    {L : List (ℕ × ℕ × List (List ℤ))} (h : combK W D J rs tab u v q L = true) {ε : ℝ}
    (h0 : denV rs ε ≠ 0) :
    X ^ J ∣ X ^ v * pvP q ε * serP rs u ε - sumP (fun b => serP rs (tab b) ε) L ε := by
  obtain ⟨G, _, h1, hG, -⟩ := serK_ok false rs u 0 _ h
  obtain ⟨q, h2, hq⟩ := rdK_ok _ _ h1
  obtain ⟨x, h3, hx⟩ := muK_ok hq hG _ h2
  obtain ⟨y, h4, hy⟩ := muK_ok (sPow_ok v) hx _ h3
  obtain ⟨z, h5, hz⟩ := subK_ok rs tab _ _ _ _ hy h4
  refine dvd_of_test (ε := ε) hz h5 h0 fun s => ?_
  simp only [Pi.mul_apply, serV_false ε s _ _ _ h0, sumV_eq h0]
  simp only [eval_mul, eval_sub, eval_X, eval_pow, pvP_eval]
  ring

end Sound

end QED.FourLoop.QuenchedLoop.Num

end
