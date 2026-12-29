/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.JointColumns

/-!
# The test of the joint of the two rows at `t = 1`

In `JointAtOneData` the finite parts of the two rows differ by the adjoint operator of the equations
of the path, applied to `y`, and by a remainder. The numbers of the test are the fields of
`JointNumbers`. `JointNumbers.columnTest` compares the first Taylor coefficients for one function of
the path, and `JointNumbers.columnTest_sound` gives the equation of the joint. The kernel needs less
time if the functions are tested in several blocks (`JointNumbers.block_sound`).
-/

open Finset Polynomial
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.LoopB.Passage (evN evN_sub evZ evZ_cons)
open QED.Algebra.RowCert (posI negI)
open QED.Quadrature.ComplexPanel (bindN bindN_eq bindZ bindZ_eq)

@[expose] public section

namespace QED.FourLoop.GroupV.Rows

noncomputable section

/-! ### The identity -/

/-- If the first Taylor coefficients at `1` agree, then the polynomials agree up to a multiple of
`(X - 1) ^ (K + 1)`. -/
theorem exists_remainder {A B Z G : ℚ[X]} {d : ℕ → ℚ} {K : ℕ}
    (h : ∀ k ≤ K, ratTaylor k A - ratTaylor k B = ((k : ℚ) - K) * ratTaylor k Z +
        Nat.rec 0 (fun k _ => ratTaylor k G) k + d k) :
    ∃ w : ℚ[X], A - B = (X - 1) * (derivative Z + G) - (K : ℚ[X]) * Z +
      (∑ k ∈ range (K + 1), C (d k) * (X - 1) ^ k + (X - 1) ^ (K + 1) * w) := by
  have hX : taylor (1 : ℚ) (X - 1) = X := by
    rw [map_sub, taylor_X, taylor_one, C_1, add_sub_cancel_right]
  have hd : taylor (1 : ℚ) (derivative Z) = derivative (taylor 1 Z) := by
    rw [taylor_apply, taylor_apply, derivative_comp]
    simp
  have h1 : X ^ (K + 1) ∣ taylor (1 : ℚ) (A - B - ((X - 1) * (derivative Z + G) - (K : ℚ[X]) * Z +
      ∑ k ∈ range (K + 1), C (d k) * (X - 1) ^ k)) := by
    rw [X_pow_dvd_iff]
    intro k hk
    have h2 := h k (Nat.lt_succ_iff.1 hk)
    have h3 : taylor (1 : ℚ) (∑ k ∈ range (K + 1), C (d k) * (X - 1) ^ k) =
        ∑ k ∈ range (K + 1), C (d k) * X ^ k := by
      rw [map_sum]
      exact sum_congr rfl fun j _ => by rw [taylor_mul, taylor_C, taylor_pow, hX]
    have h4 : (∑ j ∈ range (K + 1), C (d j) * X ^ j : ℚ[X]).coeff k = d k := by
      simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq, ite_eq_left (mem_range.2 hk)]
    have h5 : (X * (derivative (taylor (1 : ℚ) Z) + taylor 1 G)).coeff k =
        k * ratTaylor k Z + Nat.rec 0 (fun k _ => ratTaylor k G) k := by
      cases k with
      | zero => simp
      | succ k =>
        rw [coeff_X_mul, coeff_add, coeff_derivative]
        push_cast
        rw [ratTaylor]
        exact congrArg₂ _ (mul_comm _ _) rfl
    have h6 : taylor (1 : ℚ) ((K : ℚ[X]) * Z) = (K : ℚ[X]) * taylor 1 Z := by
      rw [taylor_mul, ← C_eq_natCast, taylor_C]
    rw [map_sub, map_sub, map_add, map_sub, taylor_mul, hX, map_add, hd, h3, h6, coeff_sub,
      coeff_sub, coeff_add, coeff_sub, h4, h5, coeff_natCast_mul]
    change ratTaylor k A - ratTaylor k B - (_ - (K : ℚ) * ratTaylor k Z + d k) = 0
    rw [h2]
    ring
  obtain ⟨w, hw⟩ := h1
  refine ⟨taylor (-1) w, ?_⟩
  have h7 := congrArg (taylor (-1 : ℚ)) hw
  rw [taylor_taylor, neg_add_cancel, taylor_zero, taylor_mul, taylor_pow, taylor_X, C_neg, C_1,
    ← sub_eq_add_neg] at h7
  rw [← h7]
  ring

/-- The sum over the entries of a column, for a function `Φ` of the coefficients. -/
private theorem sum_entL {Φ : List ℤ → ℤ[X]} (h0 : Φ [] = 0) (i : ℕ)
    {l : List (ℕ × List (List ℤ))} :
    ∀ {n : ℕ},
    incr l n = true → (l.map fun p => if p.1 = i then Φ (p.2.getD 0 []) else 0).sum =
      Φ (entL i l) := by
  induction l with
  | nil => intro _ _; simp [entL, h0]
  | cons p l ih =>
    intro n h
    obtain ⟨_, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    have h3 : entL i (p :: l) = bif Nat.beq p.1 i then p.2.getD 0 [] else entL i l := rfl
    rw [List.map_cons, List.sum_cons, h3]
    by_cases hi : p.1 = i
    · have h4 : (l.map fun p => if p.1 = i then Φ (p.2.getD 0 []) else 0).sum = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
        have h5 : p.1 + 1 ≤ q.1 := incr_le h2 q hq
        exact ite_eq_right (by omega)
      rw [h4, ite_eq_left hi, Nat.beq_eq.to_iff.2 hi, add_zero, Bool.cond_true]
    · have h4 : Nat.beq p.1 i = false := Bool.eq_false_iff.2 fun h => hi (Nat.eq_of_beq_eq_true h)
      rw [ite_eq_right hi, h4, zero_add, Bool.cond_false, ih h2]

/-- The sum over the entries of a column as a sum over all functions. -/
theorem entrySum_eq {n : ℕ} (Y : ITree (List ℤ)) {l : List (ℕ × List (List ℤ))}
    (h : incr l 0 = true) (hl : ∀ p ∈ l, p.1 < n) :
    entrySum Y l = ∑ i : Fin n, polL (Y.get i) * taylor 1 (polL (entL i l)) := by
  have h1 (i : Fin n) : polL (Y.get i) * taylor 1 (polL (entL i l)) =
      (l.map fun p => if p.1 = (i : ℕ) then polL (Y.get p.1) * taylor 1 (polL (p.2.getD 0 [])) else
        0).sum := by
    rw [← sum_entL (Φ := fun l => polL (Y.get i) * taylor 1 (polL l)) (by simp) (i : ℕ) h]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    split_ifs with h2
    · rw [h2]
    · rfl
  simp only [h1]
  clear h h1
  induction l with
  | nil => simp [entrySum]
  | cons p l ih =>
    obtain ⟨h2, h3⟩ := List.forall_mem_cons.1 hl
    simp only [List.map_cons, List.sum_cons, sum_add_distrib]
    rw [← ih h3, sum_eq_single (⟨p.1, h2⟩ : Fin n) (fun i _ hi => ite_eq_right fun h =>
      hi (Fin.ext h.symm))
      fun h => absurd (mem_univ _) h, ite_eq_left rfl]
    rfl

/-! ### The test of a function -/

/-- `M` times the weight of the function `i` in the list of the remainder, whose members are the
number of the function, the denominator and the numerator. -/
def remainderNumerator (M i : ℕ) (ws : List (ℕ × ℕ × List ℤ)) :
    ℤ := List.rec 0 (fun e _ ih => bif Nat.beq e.1 i then
  Int.add (Int.mul (at' 0 e.2.2 0) (Int.ofNat (Nat.div M e.2.1))) ih else ih) ws

/-- All denominators divide `M`. -/
def denominatorsDivide (M : ℕ) (ws : List (ℕ × ℕ × List ℤ)) :
    Bool := ws.all fun e => Nat.beq (Nat.mul e.2.1 (Nat.div M e.2.1)) M

private theorem remainderNumerator_eq {M : ℕ} (hM : 0 < M) (i : ℕ) :
    ∀ {ws : List (ℕ × ℕ × List ℤ)}, denominatorsDivide M ws = true →
      (remainderNumerator M i ws : ℚ) =
    M * (ws.map fun e => if e.1 = i then (e.2.2.getD 0 0 : ℚ) / e.2.1 else 0).sum
  | [], _ => by simp [remainderNumerator]
  | e :: ws, h => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    have h1 : e.2.1 * (M / e.2.1) = M := Nat.eq_of_beq_eq_true h1
    have h3 := remainderNumerator_eq hM i h2
    have h4 : remainderNumerator M i (e :: ws) = bif Nat.beq e.1 i then
      Int.add (Int.mul (at' 0 e.2.2 0) (Int.ofNat (Nat.div M e.2.1))) (remainderNumerator M i ws)
        else remainderNumerator M i ws := rfl
    rw [h4, List.map_cons, List.sum_cons, mul_add, ← h3]
    cases h5 : Nat.beq e.1 i with
    | false => rw [ite_eq_right (Nat.ne_of_beq_eq_false h5), mul_zero, zero_add]; rfl
    | true =>
      have he : (e.2.1 : ℚ) ≠ 0 := by
        rintro h6
        rw [Nat.cast_eq_zero] at h6
        rw [h6, zero_mul] at h1
        omega
      have h7 : ((M / e.2.1 : ℕ) : ℚ) = M * (e.2.1 : ℚ)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ he, mul_comm]
        exact_mod_cast h1
      rw [ite_eq_left (Nat.eq_of_beq_eq_true h5)]
      change ((at' 0 e.2.2 0 * ((M / e.2.1 : ℕ) : ℤ) + remainderNumerator M i ws : ℤ) : ℚ) = _
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, h7, at'_eq]
      ring

/-- The test `c` of the list of the values of `f`, which are computed first. -/
def withValues (f : ℕ → ℤ) (ks : List ℕ) : (List ℤ → Bool) → Bool :=
  List.rec (motive := fun _ => (List ℤ → Bool) → Bool) (fun c => c [])
    (fun k _ ih c => bindZ (f k) fun a => ih fun L => c (a :: L)) ks

/-- What `withValues` computes. -/
theorem withValues_eq (f : ℕ → ℤ) :
    ∀ (ks : List ℕ) (c : List ℤ → Bool), withValues f ks c = c (ks.map f)
  | [], _ => rfl
  | k :: ks, c => by
    change bindZ (f k) (fun a => withValues f ks fun L => c (a :: L)) = _
    rw [bindZ_eq, withValues_eq f ks]; rfl

/-- The numbers of the test: the pole order `K`, the Taylor coefficients `pA`, `pB` of the parts
of the two rows, the row `Y`, the list `ws` of the remainder, the common denominators `dA`, `dB`
of the matrices, the factors `uA`, `uB`, `uY` that give all three terms the denominator `M`, the
base `B` with the bounds `H` and `m`. The binomial tables have the length `len`. -/
structure JointNumbers where
  K : ℕ
  len : ℕ
  Y : ITree (List ℤ)
  pA : ITree (List ℤ)
  pB : ITree (List ℤ)
  ws : List (ℕ × ℕ × List ℤ)
  dA : ℕ
  dB : ℕ
  uA : ℕ
  uB : ℕ
  uY : ℕ
  M : ℕ
  B : ℕ
  H : ℕ
  m : ℕ

variable (D : JointNumbers)

/-- The list of `K + 1` zeros. -/
def JointNumbers.zeros : List ℤ := firstValues (D.K + 1) fun _ => 0

/-- What remains for the sum over the entries of the path system, times `t - 1`: the coefficient
`k`. -/
def JointNumbers.remaining (i : ℕ) (ε L R : List ℤ) (k : ℕ) : ℤ :=
  Int.sub (Int.sub (Int.sub (Int.mul D.uA (at' 0 L k)) (Int.mul D.uB (at' 0 R k)))
    (Int.mul D.uY (Int.mul (Int.sub k D.K) (mulCf (D.Y.get i) ε k)))) (bif Nat.beq k D.K then
      remainderNumerator D.M i D.ws else 0)

/-- The comparison at the number `B`. -/
def JointNumbers.compare (t : List ℤ) (P N S : ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a t _ =>
    and (Nat.beq (Int.natAbs a) 0) (and (and (t.all fun a =>
    Nat.blt (Int.natAbs a) D.H) (Nat.blt (Nat.mul D.uY (Nat.mul D.m S)) D.H))
      (Nat.beq (Nat.mod (Nat.add (evN posI D.B t) (Nat.mul D.uY N)) (Nat.pow D.B D.K))
        (Nat.mod (Nat.add (evN negI D.B t) (Nat.mul D.uY P)) (Nat.pow D.B D.K))))) t

/-- **The test of the function `i`**; `f` is its column in the path system, `a` and `b` are its
columns in the matrices. -/
def JointNumbers.columnTest (U : ITree (ℕ × ℕ)) (i : ℕ) (f : Col)
    (a b : List (ℕ × ℕ × List ℤ)) :
    Bool :=
  withTaylor (f.e.getD 0 []) (binomialTables (D.K + 1) D.len) fun ε =>
    withColumnSum (binomialTables (D.K + 1) D.len) D.dA D.pA a D.zeros fun L =>
  withColumnSum (binomialTables (D.K + 1) D.len) D.dB D.pB b D.zeros fun R =>
    withValues (D.remaining i ε L R) (List.range (D.K + 1)) fun t =>
  withEntrySum D.B U f.ent 0 0 0 fun P N S => D.compare t P N S

/-- The row `y`, with the denominator `q`, as polynomials in `t`. -/
def JointNumbers.solution (q : ℚ) (i : ℕ) :
    ℚ[X] := taylor (-1) (C q⁻¹ * (polL (D.Y.get i)).map (Int.castRingHom ℚ))

/-- The remainder: the coefficient `k` for the function `i`. Only the coefficient `K` is not zero.
-/
def JointNumbers.remainder (i k : ℕ) :
    ℚ := if k = D.K then (D.ws.map fun e => if e.1 = i then (e.2.2.getD 0 0 : ℚ) / e.2.1 else 0).sum
      else 0

private theorem taylor_solution (q : ℚ) (i : ℕ) :
    taylor 1 (D.solution q i) = C q⁻¹ * (polL (D.Y.get i)).map (Int.castRingHom ℚ) := by
  rw [JointNumbers.solution, taylor_taylor, add_neg_cancel, taylor_zero]

private theorem ratTaylor_solution (q : ℚ) (i k : ℕ) (l : List ℤ) :
    ratTaylor k (D.solution q i * (polL l).map (Int.castRingHom ℚ)) =
    q⁻¹ * ((polL (D.Y.get i) * taylor 1 (polL l)).coeff k : ℤ) := by
  rw [ratTaylor, taylor_mul, taylor_solution, taylor_map_int, mul_assoc, ← Polynomial.map_mul,
    coeff_C_mul, coeff_map]
  rfl

private theorem ratTaylor_sum {ι : Type} (k : ℕ) (s : Finset ι) (f : ι → ℚ[X]) :
    ratTaylor k (∑ j ∈ s, f j) = ∑ j ∈ s, ratTaylor k (f j) := by
  rw [ratTaylor, map_sum, finsetSum_coeff]; rfl

variable {D}

/-- The meaning of the comparison. -/
private theorem JointNumbers.compare_sound {t : ℕ → ℤ} {P N S : ℕ} {q : ℤ[X]} (hH : 2 * D.H ≤ D.B)
    (hP : (P : ℤ) - N = q.eval (D.B : ℤ)) (hS : ∀ k, |q.coeff k| ≤ D.m * S)
    (h : D.compare (firstValues (D.K + 1) t) P N S = true) :
    t 0 = 0 ∧ ∀ k < D.K, t (k + 1) = D.uY * q.coeff k := by
  have h0 : firstValues (D.K + 1) t = t 0 :: firstValues D.K fun k => t (k + 1) := by
    rw [firstValues, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
  rw [h0] at h
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
  obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).to_iff.1 h2
  obtain ⟨h2, h4⟩ := (Bool.and_eq_true _ _).to_iff.1 h2
  refine ⟨Int.natAbs_eq_zero.1 (Nat.eq_of_beq_eq_true h1), ?_⟩
  set l := firstValues D.K fun k => t (k + 1) with hl
  have h4 : D.uY * (D.m * S) < D.H := Nat.blt_eq.to_iff.1 h4
  have h5 : (polL l - C (D.uY : ℤ) * q).eval (D.B : ℤ) =
      ((evN posI D.B l + D.uY * N : ℕ) : ℤ) - ((evN negI D.B l + D.uY * P : ℕ) : ℤ) := by
    rw [eval_sub, eval_mul, eval_C, ← evZ_eq, ← evN_sub, ← hP]
    push_cast
    ring
  have h6 : (D.B : ℤ) ^ D.K ∣ (polL l - C (D.uY : ℤ) * q).eval (D.B : ℤ) := by
    rw [h5]
    have h7 : (evN negI D.B l + D.uY * P) ≡ (evN posI D.B l + D.uY * N) [MOD D.B ^ D.K] :=
      (Nat.eq_of_beq_eq_true h3).symm
    exact_mod_cast (Nat.modEq_iff_dvd.1 h7)
  intro k hk
  have h7 (k : ℕ) (hk : k < D.K) : (polL l).coeff k = t (k + 1) := by
    rw [coeff_polL, hl, firstValues_getD _ hk]
  have h8 := coeff_zero_of_dvd D.K (fun k hk => ?_) h6 k hk
  · rw [coeff_sub, coeff_C_mul, h7 k hk, sub_eq_zero] at h8
    exact h8
  · rw [coeff_sub, coeff_C_mul]
    have h9 : |(polL l).coeff k| < D.H := by
      rw [h7 k hk, Int.abs_eq_natAbs]
      exact_mod_cast Nat.blt_eq.to_iff.1 (List.all_eq_true.1 h2 (t (k + 1)) (List.mem_map.2 ⟨k,
        List.mem_range.2 hk, rfl⟩))
    have h10 : |(D.uY : ℤ) * q.coeff k| < D.H := by
      rw [abs_mul, Nat.abs_cast]
      refine (mul_le_mul_of_nonneg_left (hS k) (Int.natCast_nonneg _)).trans_lt ?_
      exact_mod_cast h4
    have h11 := abs_sub ((polL l).coeff k) ((D.uY : ℤ) * q.coeff k)
    have h12 : (2 * D.H : ℤ) ≤ D.B := by exact_mod_cast hH
    linarith

/-- **The soundness of the test**: the equation of the joint for the function `i`. -/
theorem JointNumbers.columnTest_sound {n i NA NB : ℕ} {S : List Col}
    {a b : List (ℕ × ℕ × List ℤ)} {PA PB : ℕ → ℚ[X]} {qA qB qY : ℚ} (hA0 : 0 < D.dA)
    (hB0 : 0 < D.dB) (hM : 0 < D.M) (hw : denominatorsDivide D.M D.ws = true) (hH : 2 * D.H ≤ D.B)
    (hm : ∀ i, absSum (D.Y.get i) ≤ D.m)
    (hA : ∀ j < NA, HasTaylor (D.K + 1) (C qA * PA j) (D.pA.get j))
    (hB : ∀ j < NB, HasTaylor (D.K + 1) (C qB * PB j) (D.pB.get j)) (ha : ∀ e ∈ a, e.1 < NA)
    (hb : ∀ e ∈ b, e.1 < NB) (h1 : (D.uA * D.dA * qA : ℚ) = D.M) (h2 : (D.uB * D.dB * qB : ℚ) = D.M)
    (h3 : (D.uY * qY : ℚ) = D.M) (hS : incr (S.getD i default).ent 0 = true)
    (hn : ∀ p ∈ (S.getD i default).ent, p.1 < n)
    (h : D.columnTest (D.Y.map (packedValues D.B)) i (S.getD i default) a b = true) :
    ∃ w : ℚ[X], (a.map fun e => PA e.1 * entryPolynomial e.2).sum - (b.map fun e =>
      PB e.1 * entryPolynomial e.2).sum =
        (X - 1) * (derivative (D.solution qY i * (polL (eqLead S i)).map (Int.castRingHom ℚ)) +
          ∑ l : Fin n, D.solution qY l * (polL (eqCoef S l i)).map (Int.castRingHom ℚ)) -
        (D.K : ℚ[X]) * (D.solution qY i * (polL (eqLead S i)).map (Int.castRingHom ℚ)) +
        (∑ k ∈ range (D.K + 1), C (D.remainder i k) * (X - 1) ^ k + (X - 1) ^ (D.K + 1) * w) := by
  have hM' : (D.M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hY' : qY ≠ 0 := by rintro rfl; rw [mul_zero] at h3; exact hM' h3.symm
  obtain ⟨L, h4, h5⟩ := withColumnSum_sound hA0 hA ha (withTaylor_sound h)
  obtain ⟨R, h6, h7⟩ := withColumnSum_sound hB0 hB hb h5
  rw [withValues_eq] at h7
  obtain ⟨P, N, S', h7, h16, h17⟩ := withEntrySum_sound hm h7
  rw [Nat.cast_zero, sub_zero, zero_add] at h16
  obtain ⟨h18, h19⟩ := D.compare_sound hH h16 (fun k => by simpa using h17 k) h7
  refine exists_remainder fun k hk => ?_
  have hk' : k < D.K + 1 := Nat.lt_succ_of_le hk
  have h8 : D.remaining i (firstValues (D.K + 1) fun r =>
    taylorCoeff r ((S.getD i default).e.getD 0 [])) (firstValues (D.K + 1) L) (firstValues (D.K +
    1) R) k =
      D.uY * (Nat.rec 0 (fun k _ => (entrySum D.Y (S.getD i default).ent).coeff k) k : ℤ) := by
    cases k with
    | zero => rw [h18]; simp
    | succ k => exact h19 k (by omega)
  have h9 (q : ℚ) (P : ℕ → ℚ[X]) (r : List (ℕ × ℕ × List ℤ)) : ratTaylor k (r.map fun e =>
    C q * P e.1 * entryPolynomial e.2).sum =
      q * ratTaylor k (r.map fun e => P e.1 * entryPolynomial e.2).sum := by
    rw [show (r.map fun e => C q * P e.1 * entryPolynomial e.2) = r.map fun e =>
      C q * (P e.1 * entryPolynomial e.2) by simp only [mul_assoc],
      List.sum_map_mul_left, ratTaylor, taylor_mul, taylor_C, coeff_C_mul]
    rfl
  have h10 := h4 k hk'
  have h11 := h6 k hk'
  rw [Int.cast_zero, zero_add, h9] at h10 h11
  have h12 : (polL (D.Y.get i) * polL (firstValues (D.K + 1) fun r =>
    taylorCoeff r ((S.getD i default).e.getD 0 []))).coeff k =
      (polL (D.Y.get i) * taylor 1 (polL (eqLead S i))).coeff k :=
    coeff_mul_congr_of_le (fun _ _ => rfl) fun j hj => by
      rw [coeff_polL, firstValues_getD _ (by omega)]; rfl
  have h13 : (Nat.rec 0 (fun k _ => ratTaylor k (∑ l : Fin n,
    D.solution qY l * (polL (eqCoef S l i)).map (Int.castRingHom ℚ))) k : ℚ) =
      qY⁻¹ * ((Nat.rec 0 (fun k _ => (entrySum D.Y (S.getD i default).ent).coeff k) k : ℤ) :
        ℚ) := by
    cases k with
    | zero => simp
    | succ k =>
      change ratTaylor k _ = qY⁻¹ * (((entrySum D.Y (S.getD i default).ent).coeff k : ℤ) : ℚ)
      rw [entrySum_eq D.Y hS hn, ratTaylor_sum, finsetSum_coeff, Int.cast_sum, mul_sum]
      exact sum_congr rfl fun l _ => ratTaylor_solution D qY l k _
  have h14 : (((bif Nat.beq k D.K then remainderNumerator D.M i D.ws else 0 : ℤ)) : ℚ) =
      D.M * D.remainder i k := by
    rw [JointNumbers.remainder]
    by_cases hkK : k = D.K
    · rw [ite_eq_left hkK, hkK, Nat.beq_refl, Bool.cond_true, remainderNumerator_eq hM i hw]
    · rw [ite_eq_right hkK, show Nat.beq k D.K = false from Bool.eq_false_iff.2 fun h =>
        hkK (Nat.eq_of_beq_eq_true h), Bool.cond_false,
        mul_zero, Int.cast_zero]
  rw [JointNumbers.remaining, at'_eq, at'_eq, firstValues_getD _ hk', firstValues_getD _ hk',
    mulCf_eq, h12] at h8
  have h15 := congrArg (Int.cast : ℤ → ℚ) h8
  change (((D.uA : ℤ) * L k - (D.uB : ℤ) * R k - (D.uY : ℤ) * (((k : ℤ) - (D.K : ℤ)) *
    (polL (D.Y.get i) * taylor 1 (polL (eqLead S i))).coeff k) - (bif Nat.beq k D.K then
      remainderNumerator D.M i D.ws else 0) : ℤ) : ℚ) =
      ((_ : ℤ) : ℚ) at h15
  rw [Int.cast_sub _ (bif Nat.beq k D.K then remainderNumerator D.M i D.ws else 0), h14] at h15
  rw [h13, ratTaylor_solution]
  generalize (Nat.rec 0 (fun k _ => (entrySum D.Y (S.getD i default).ent).coeff k) k : ℤ) =
    g at h15 ⊢
  push_cast at h15
  rw [h10, h11] at h15
  refine mul_left_cancel₀ hM' ?_
  have h20 : (D.M : ℚ) * qY⁻¹ = D.uY := by rw [← h3, mul_assoc, mul_inv_cancel₀ hY', mul_one]
  calc _ = (D.uA * D.dA * qA : ℚ) * ratTaylor k (a.map fun e => PA e.1 * entryPolynomial e.2).sum -
        (D.uB * D.dB * qB : ℚ) * ratTaylor k (b.map fun e => PB e.1 * entryPolynomial e.2).sum := by
          rw [h1, h2]; ring
    _ = _ := by
      rw [show ∀ a b c d : ℚ, D.M * (a * (qY⁻¹ * b) + qY⁻¹ * c + d) = D.M * qY⁻¹ * (a * b + c) +
        D.M * d from
        fun a b c d => by ring, h20]
      linear_combination h15

/-- The tests of the functions from the number `i` on. -/
def JointNumbers.columnsTest (U : ITree (ℕ × ℕ)) (S : List Col) :
    MatrixRows → MatrixRows → ℕ → Bool :=
  List.rec (motive := fun _ => MatrixRows → MatrixRows → ℕ → Bool) (fun _ _ _ =>
    true) (fun f _ ih A B i =>
    List.rec (motive := fun _ => Bool) false (fun a A _ => List.rec (motive := fun _ =>
      Bool) false (fun b B _ =>
      and (D.columnTest U i f a b) (bindN (Nat.succ i) fun i => ih A B i)) B) A) S

/-- The tests of consecutive functions. -/
theorem JointNumbers.columnsTest_sound {U : ITree (ℕ × ℕ)} :
    ∀ {S : List Col} {A B : MatrixRows} {k : ℕ}, D.columnsTest U S A B k = true →
    ∀ i < S.length, D.columnTest U (k + i) (S.getD i default) (A.getD i []) (B.getD i []) = true
  | [], _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | f :: S, [], _, _, h, _, _ => absurd h Bool.false_ne_true
  | f :: S, a :: A, [], _, h, _, _ => absurd h Bool.false_ne_true
  | f :: S, a :: A, b :: B, k, h, i, hi => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    rw [bindN_eq] at h2
    cases i with
    | zero => exact h1
    | succ i =>
      have h3 := columnsTest_sound h2 i (Nat.lt_of_succ_lt_succ hi)
      rw [show k + (i + 1) = Nat.succ k + i by omega]
      exact h3

/-- The tests of the functions from the number `a` to `a + k - 1`. The kernel needs less time for
several small blocks. -/
theorem JointNumbers.block_sound {S : List Col} {A B : MatrixRows} {a k : ℕ}
    (h : withPacked D.B D.Y (fun U => D.columnsTest U ((S.drop a).take k) (A.drop a) (B.drop a) a) =
        true)
    {i : ℕ} (h1 : a ≤ i) (h2 : i < a + k) (h3 : i < S.length) :
    D.columnTest (D.Y.map (packedValues D.B)) i (S.getD i default) (A.getD i []) (B.getD i []) =
      true := by
  rw [withPacked_eq] at h
  have h4 := columnsTest_sound h (i - a) (by rw [List.length_take, List.length_drop]; omega)
  have h5 : ((S.drop a).take k).getD (i - a) default = S.getD i default := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      Nat.add_sub_cancel' h1,
      ← List.getD_eq_getElem?_getD]
  have h6 (L : MatrixRows) : (L.drop a).getD (i - a) [] = L.getD i [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_sub_cancel' h1,
      ← List.getD_eq_getElem?_getD]
  rw [h5, h6, h6, Nat.add_sub_cancel' h1] at h4
  exact h4

end

end QED.FourLoop.GroupV.Rows
