/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowJump
public import QED.FourLoop.Passage.RowDeriv
public import QED.FourLoop.Passage.RowEndLeg
public import QED.FourLoop.Passage.RowStored
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A test for the jump of a row at a singular point

At the point `C / Q` the rows of the two adjacent legs are sums of singular terms, up to rows that
tend to zero (`tendsto_rest`). `Legs.jointOk_jump` allows a jump of the row: the part without
logarithm and root may change by `x - C / Q` times the adjoint operator of the system, applied to a
row `y / (x - C / Q) ^ K`. Here `y` is the row `0` of the table `T` of the singular terms, and the
test computes with integers, for each function `i` alone, in the variable `u = Q x - C`:

* `jumpDiff`: the difference of both sides, a polynomial in `u`, and `jumpCf`: its coefficients;
* `jumpTest`: the coefficients below `K` vanish;
* `jumpEta`: the coefficient `K`, which is the error for the function `i`;
* `Stored.joint_jump`: **the joint**, for a stored row.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Polynomial Finset Filter Topology Matrix
open QED.FourLoop.Passage.Packed (Head terms rowQ)

noncomputable section

/-! ### Coefficients -/

/-- The coefficient `k` of a product. -/
def mulCf (a b : List ℤ) (k : ℕ) : ℤ :=
  Nat.rec 0 (fun i ih => Int.add (Int.mul (at' 0 a i) (at' 0 b (Nat.sub k i))) ih) (Nat.succ k)

/-- `mulCf a b k` is the coefficient `k` of the product of the polynomials with the coefficients `a`
and `b`. -/
theorem mulCf_eq (a b : List ℤ) (k : ℕ) : mulCf a b k = (polL a * polL b).coeff k := by
  have h1 (n : ℕ) : (Nat.rec 0 (fun i ih => Int.add (Int.mul (at' 0 a i) (at' 0 b (Nat.sub k i)))
      ih) n : ℤ) = ∑ i ∈ range n, a.getD i 0 * b.getD (k - i) 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sum_range_succ, ← ih, ← at'_eq, ← at'_eq]
      exact Int.add_comm _ _
  refine (h1 (k + 1)).trans ?_
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_polL]

/-- The terms without logarithm and root, from the row `r` of the table on. -/
def headPol (T : Tab) (Q d K i : ℕ) : List Head → ℕ → ℤ[X]
  | [], _ => 0
  | H :: P, r => (if H.s = 0 ∧ H.t = 0 then
      C ((Q : ℤ) ^ (H.k + d + 1)) * (X ^ (K - H.k) * polL (T.at r i 0)) else 0) +
        headPol T Q d K i P (r + 1)

/-- The coefficient `k` of `headPol`. -/
def headCf (T : Tab) (Q d K i k : ℕ) (P : List Head) : ℕ → ℤ :=
  List.rec (fun _ => 0) (fun H _ ih r => Int.add
    (bif and (and (Nat.beq H.s 0) (Nat.beq H.t 0)) (Nat.ble (Nat.sub K H.k) k) then
      Int.mul (Int.ofNat (Nat.pow Q (Nat.succ (Nat.add H.k d))))
        (at' 0 (T.at r i 0) (Nat.sub k (Nat.sub K H.k))) else 0) (ih (Nat.succ r))) P

/-- `headCf` is the coefficient `k` of the polynomial `headPol`. -/
theorem headCf_eq (T : Tab) (Q d K i k : ℕ) : ∀ (P : List Head) (r : ℕ),
    headCf T Q d K i k P r = (headPol T Q d K i P r).coeff k
  | [], _ => by simp [headPol, headCf]
  | H :: P, r => by
    rw [headPol, coeff_add, ← headCf_eq T Q d K i k P (r + 1)]
    refine congrArg (· + headCf T Q d K i k P (r + 1)) ?_
    by_cases h1 : H.s = 0 ∧ H.t = 0
    · rw [ite_eq_left h1, coeff_C_mul, coeff_X_pow_mul', coeff_polL, h1.1, h1.2, ← at'_eq]
      by_cases h2 : K - H.k ≤ k
      · rw [ite_eq_left h2, show Nat.ble (Nat.sub K H.k) k = true from Nat.ble_eq.mpr h2]
        change Int.ofNat (Q ^ (H.k + d + 1)) * _ = _
        rw [Int.ofNat_eq_natCast, Nat.cast_pow]; rfl
      · have h3 : Nat.ble (Nat.sub K H.k) k = false :=
          Bool.eq_false_iff.2 fun h3 => h2 (Nat.le_of_ble_eq_true h3)
        rw [ite_eq_right h2, mul_zero, h3]
        rfl
    · have h2 : and (Nat.beq H.s 0) (Nat.beq H.t 0) = false := by
        rw [Bool.eq_false_iff, Ne, Bool.and_eq_true]
        exact fun h => h1 ⟨Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2⟩
      rw [ite_eq_right h1, h2, coeff_zero]
      rfl

/-! ### The test -/

variable (S : List Col) (T : Tab) (C₀ Q d K : ℕ) (P P' : List Head)

/-- The sum of the products of `y` with the entries of the column. -/
def adjPol (l : List (ℕ × List (List ℤ))) : ℤ[X] :=
  (l.map fun p => polL (T.at 0 p.1 0) * polL (cvFin C₀ 1 Q (p.2.getD 0 []) d)).sum

/-- The coefficient `k` of `adjPol`. -/
def adjCf (k : ℕ) (l : List (ℕ × List (List ℤ))) : ℤ := List.rec 0 (fun p _ ih =>
  Int.add (mulCf (T.at 0 p.1 0) (cvFin C₀ 1 Q (at' [] p.2 0) d) k) ih) l

/-- `adjCf` is the coefficient `k` of the polynomial `adjPol`. -/
theorem entCf_eq (k : ℕ) (l : List (ℕ × List (List ℤ))) :
    adjCf T C₀ Q d k l = (adjPol T C₀ Q d l).coeff k := by
  induction l with
  | nil => simp [adjCf, adjPol]
  | cons p l ih =>
    rw [adjPol, List.map_cons, List.sum_cons, coeff_add, ← adjPol, ← ih, ← mulCf_eq, ← at'_eq]
    rfl

/-- The product of `y` with the leading coefficient. -/
def topPol (i : ℕ) : ℤ[X] := polL (T.at 0 i 0) * polL (cvFin C₀ 1 Q (eqLead S i) d)

/-- The jump minus the adjoint operator, applied to `y`, for the function `i`. -/
def jumpDiff (i : ℕ) : ℤ[X] :=
  headPol T Q d K i P 1 - headPol T Q d K i P' (1 + P.length) -
    (C ((Q : ℤ) ^ (K + 1)) * (X * derivative (topPol S T C₀ Q d i) -
      C (K : ℤ) * topPol S T C₀ Q d i) +
        C ((Q : ℤ) ^ K) * (X * adjPol T C₀ Q d (S.getD i default).ent))

/-- The coefficient `k` of `jumpDiff`. -/
def jumpCf (i k : ℕ) : ℤ :=
  Int.sub (Int.sub (headCf T Q d K i k P 1) (headCf T Q d K i k P' (Nat.add 1 P.length)))
    (Int.add (Int.mul (Int.ofNat (Nat.pow Q (Nat.succ K))) (Int.mul (Int.sub (Int.ofNat k)
      (Int.ofNat K)) (mulCf (T.at 0 i 0) (cvFin C₀ 1 Q (eqLead S i) d) k)))
        (Int.mul (Int.ofNat (Nat.pow Q K)) (Nat.rec 0 (fun k _ =>
          adjCf T C₀ Q d k (S.getD i default).ent) k)))

/-- `jumpCf` is the coefficient `k` of the polynomial `jumpDiff`. -/
theorem jumpCf_eq (i k : ℕ) :
    jumpCf S T C₀ Q d K P P' i k = (jumpDiff S T C₀ Q d K P P' i).coeff k := by
  have h1 : (X * derivative (topPol S T C₀ Q d i)).coeff k =
      k * (topPol S T C₀ Q d i).coeff k := by
    cases k with
    | zero => simp
    | succ k => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  have h2 : (X * adjPol T C₀ Q d (S.getD i default).ent).coeff k = (Nat.rec 0 (fun k _ =>
      adjCf T C₀ Q d k (S.getD i default).ent) k : ℤ) := by
    cases k with
    | zero => simp
    | succ k => rw [coeff_X_mul, ← entCf_eq]
  rw [jumpDiff, coeff_sub, coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul, coeff_sub, h1, h2,
    coeff_C_mul, ← headCf_eq, ← headCf_eq, topPol, ← mulCf_eq, ← sub_mul]
  change _ - _ - (((Q ^ (K + 1) : ℕ) : ℤ) * _ + ((Q ^ K : ℕ) : ℤ) * _) = _
  push_cast
  rfl

/-- The terms without logarithm and root have poles of the order at most `K`, and the square root
occurs at most once. -/
def polesOk (K : ℕ) (P : List Head) : Bool := P.all fun H =>
  and (Nat.ble H.s 1) (or (Nat.blt 0 H.s) (or (Nat.blt 0 H.t) (Nat.ble H.k K)))

/-- **The test of the jump** for the function `i`: the degrees in the system are at most `d`, and
the coefficients below `K` vanish. -/
def jumpTest (N i : ℕ) : Bool :=
  and (and (Nat.ble (eqLead S i).length (d + 1)) ((S.getD i default).ent.all fun p =>
    and (Nat.blt p.1 N) (Nat.ble (p.2.getD 0 []).length (d + 1))))
      (allBelow (fun k => decide (jumpCf S T C₀ Q d K P P' i k = 0)) K)

/-- **The error** for the function `i`; `n` is the denominator of the table. -/
def jumpEta (n i : ℕ) : ℚ := |(jumpCf S T C₀ Q d K P P' i K : ℚ)| / (n * Q ^ (d + 1))

/-! ### The meaning -/

variable {S T C₀ Q d K P P'} {n N : ℕ}

/-- If the heads pass `polesOk`, then the value of `headPol` at `u` is `Q ^ (K + d + 1)` times the
sum, over the heads without logarithm and root, of `(u / Q) ^ (K - k)` times the entry of the table
at `u`. -/
theorem aeval_headPol {i : ℕ} (hQ : 0 < Q) (u : ℝ) : ∀ (P : List Head) (r : ℕ),
    polesOk K P = true → aeval u (headPol T Q d K i P r) = (Q : ℝ) ^ (K + d + 1) *
      ∑ t : Fin P.length, if P[t].s = 0 ∧ P[t].t = 0 then
        (u / Q) ^ (K - P[t].k) * evp (T.at (r + t) i 0) u else 0
  | [], _, _ => by simp [headPol]
  | H :: P, r, h => by
    have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    obtain ⟨-, h1⟩ := (Bool.and_eq_true _ _).to_iff.1 h1
    rw [headPol, map_add, aeval_headPol hQ u P (r + 1) h2]
    have h3 : (∑ t : Fin (H :: P).length, if (H :: P)[t].s = 0 ∧ (H :: P)[t].t = 0 then
        (u / Q) ^ (K - (H :: P)[t].k) * evp (T.at (r + t) i 0) u else 0) =
          (if H.s = 0 ∧ H.t = 0 then (u / Q) ^ (K - H.k) * evp (T.at r i 0) u else 0) +
            ∑ t : Fin P.length, if P[t].s = 0 ∧ P[t].t = 0 then
              (u / Q) ^ (K - P[t].k) * evp (T.at (r + 1 + t) i 0) u else 0 := by
      refine (Fin.sum_univ_succ _).trans (congrArg₂ _ rfl (sum_congr rfl fun t _ => ?_))
      have h4 : r + (t.succ : ℕ) = r + 1 + t := by rw [Fin.val_succ]; omega
      rw [h4]; rfl
    rw [h3, mul_add]
    congr 1
    split_ifs with h4
    · have h5 : H.k ≤ K := by
        simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h1
        omega
      simp only [map_mul, map_pow, aeval_X, aeval_polL, map_natCast]
      rw [div_pow, show K + d + 1 = (H.k + d + 1) + (K - H.k) by omega]
      rw [pow_add _ (H.k + d + 1)]
      field_simp
    · simp

/-- The polynomial `cvFin C₀ 1 Q l d` at `Q * x - C₀` is `Q ^ d` times the polynomial with the
coefficients `l` at `x`, if `l` has at most `d + 1` entries. -/
theorem aeval_cv (hQ : 0 < Q) {l : List ℤ} (hl : l.length ≤ d + 1) (x : ℝ) :
    aeval (Q * x - C₀) (polL (cvFin C₀ 1 Q l d)) = Q ^ d * evp l x := by
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [aeval_cvFin hQ _ l d hl]
  congr 2
  field_simp
  push_cast
  ring

/-- The part without logarithm and root of the singular terms. -/
theorem finPart_terms (hQ : 0 < Q) (P : List Head) (r : ℕ) (hP : polesOk K P = true) (x : ℝ)
    (s : Ord fun _ : Fin N => 0) :
    finPart (terms T C₀ Q n r P) (C₀ / Q) K x s = aeval (Q * x - C₀) (headPol T Q d K s.1 P r) /
      (n * Q ^ (K + d + 1)) := by
  obtain ⟨i, a, ha⟩ := s
  obtain rfl : a = 0 := Nat.lt_one_iff.1 ha
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have h2 : x - C₀ / Q = (Q * x - C₀) / Q := by field_simp
  rw [aeval_headPol hQ _ P r hP, mul_comm (n : ℝ), mul_div_mul_left _ _ (pow_ne_zero _ hQ'),
    finPart, sum_div]
  refine sum_congr rfl fun t _ => ?_
  change (if P[t].s = 0 ∧ P[t].t = 0 then (x - C₀ / Q) ^ (K - P[t].k) *
    (rowQ T (r + t) (Q * x - (C₀ : ℤ)) _ / n) else 0) = _
  split_ifs
  · rw [h2, rowQ, Tab.at, at'_eq, at'_eq, at'_eq, Int.cast_natCast, mul_div_assoc]
  · rw [zero_div]

/-- The row `y`, the row `0` of the table. -/
def jumpRow (T : Tab) (C₀ Q n : ℕ) (x : ℝ) (s : Ord fun _ : Fin N => 0) : ℝ :=
  evp (T.at 0 s.1 0) (Q * x - C₀) / n

/-- The row `jumpRow` is analytic at every point. -/
theorem analyticAt_jumpRow (p : ℝ) : AnalyticAt ℝ (jumpRow (N := N) T C₀ Q n) p :=
  analyticAt_pi_iff.2 fun s => by
    have := Packed.analyticAt_evp (p := p) (a := C₀) (b := Q) (T.at 0 s.1 0)
    simp only [Int.cast_natCast] at this
    exact this.div_const

/-- **The identity of the jump**, from the test. -/
theorem jump_eq (hS : incrs S = true) (hQ : 0 < Q) (hn : 0 < n) (hP : polesOk K P = true)
    (hP' : polesOk K P' = true) (h : ∀ i < N, jumpTest S T C₀ Q d K P P' N i = true) (x : ℝ)
    (s : Ord fun _ : Fin N => 0) :
    finPart (terms T C₀ Q n 1 P) (C₀ / Q) K x s -
      finPart (terms T C₀ Q n (1 + P.length) P') (C₀ / Q) K x s =
        adjRow (eqE S) (eqM S) (C₀ / Q) K (jumpRow T C₀ Q n) x s + (x - C₀ / Q) ^ K *
          (aeval (Q * x - C₀) (divX^[K] (jumpDiff S T C₀ Q d K P P' s.1)) /
            (n * Q ^ (d + 1))) := by
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ht := h s.1 s.1.2
  simp only [jumpTest, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq] at ht
  obtain ⟨⟨h1, h2⟩, h3⟩ := ht
  set u : ℝ := Q * x - C₀ with hu
  have hx : x - C₀ / Q = u / Q := by rw [hu]; field_simp
  -- the first coefficients vanish
  have h4 : ∀ (k : ℕ) (p : ℤ[X]), (∀ i < k, p.coeff i = 0) → p = X ^ k * divX^[k] p := by
    intro k
    induction k with
    | zero => intro p _; simp
    | succ k ih =>
      intro p hp
      have h5 := ih p.divX fun i hi => by rw [coeff_divX]; exact hp _ (by omega)
      conv_lhs => rw [← divX_mul_X_add p, hp 0 (by omega), C_0, add_zero, h5]
      rw [Function.iterate_succ_apply]
      ring
  have h5 := h4 K (jumpDiff S T C₀ Q d K P P' s.1) fun k hk => by
    rw [← jumpCf_eq]; exact of_decide_eq_true (allBelow_sound h3 k hk)
  have h6 := congrArg (aeval u) h5
  rw [map_mul, map_pow, aeval_X] at h6
  -- the leading coefficient
  have h7 (z : ℝ) : jumpRow T C₀ Q n z s * eqE S s z =
      aeval (Q * z - C₀) (topPol S T C₀ Q d s.1) / (n * Q ^ d) := by
    rw [topPol, map_mul, aeval_polL, aeval_cv hQ h1, jumpRow, eqE]
    field_simp
  have h8 : HasDerivAt (fun z => jumpRow T C₀ Q n z s * eqE S s z)
      (aeval u (derivative (topPol S T C₀ Q d s.1)) * Q / (n * Q ^ d)) x := by
    simp only [h7]
    refine HasDerivAt.div_const ?_ _
    have h9 : HasDerivAt (fun z : ℝ => (Q : ℝ) * z - C₀) Q x := by
      simpa using ((hasDerivAt_id x).const_mul (Q : ℝ)).sub_const (C₀ : ℝ)
    exact ((topPol S T C₀ Q d s.1).hasDerivAt_aeval u).comp x h9
  -- the entries
  have h9 : ∑ l, jumpRow T C₀ Q n x l * eqM S l s x =
      aeval u (adjPol T C₀ Q d (S.getD s.1 default).ent) / (n * Q ^ d) := by
    have hinc : ∀ p ∈ S, incr p.ent 0 = true := incrs_sound hS
    have h10 : incr (S.getD s.1 default).ent 0 = true := by
      rcases lt_or_ge (s.1 : ℕ) S.length with h11 | h11
      · rw [List.getD_eq_getElem _ _ h11]; exact hinc _ (List.getElem_mem _)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h11]; rfl
    rw [Fintype.sum_sigma]
    have h12 (i : Fin N) : ∑ a, jumpRow T C₀ Q n x ⟨i, a⟩ * eqM S ⟨i, a⟩ s x =
        ((S.getD s.1 default).ent.map fun p => if p.1 = (i : ℕ) then
          evp (T.at 0 i 0) u / n * evp (p.2.getD 0 []) x else 0).sum := by
      refine (Fin.sum_univ_one _).trans ?_
      change evp (T.at 0 i 0) (Q * x - C₀) / n * evp (entL i (S.getD s.1 default).ent) x = _
      rw [← sum_entL i x h10, ← List.sum_map_mul_left]
      simp only [mul_ite, mul_zero, ← hu]
    simp only [h12]
    clear h10 h12 h3 h5 h6
    generalize (S.getD s.1 default).ent = l at h2 ⊢
    induction l with
    | nil => simp [adjPol]
    | cons p l ih =>
      obtain ⟨h13, h14⟩ := List.forall_mem_cons.1 h2
      have h15 : aeval u (adjPol T C₀ Q d (p :: l)) =
          evp (T.at 0 p.1 0) u * (Q ^ d * evp (p.2.getD 0 []) x) +
            aeval u (adjPol T C₀ Q d l) := by
        rw [adjPol, List.map_cons, List.sum_cons, map_add, map_mul, aeval_polL, hu,
          aeval_cv hQ h13.2, adjPol]
      simp only [List.map_cons, List.sum_cons, sum_add_distrib]
      rw [ih h14, h15, sum_eq_single (⟨p.1, h13.1⟩ : Fin N)
        (fun i _ hi => ite_eq_right fun h => hi (Fin.ext h.symm))
        fun h => absurd (mem_univ _) h, ite_eq_left rfl]
      field_simp
  generalize aeval u (divX^[K] (jumpDiff S T C₀ Q d K P P' s.1)) = W at h6 ⊢
  rw [finPart_terms (d := d) hQ P 1 hP, finPart_terms (d := d) hQ P' _ hP', adjRow, h8.deriv, h9,
    h7, hx, ← hu]
  simp only [jumpDiff, map_sub, map_add, map_mul, map_pow, aeval_X,
    map_natCast] at h6
  generalize aeval u (headPol T Q d K s.1 P 1) = A at h6 ⊢
  generalize aeval u (headPol T Q d K s.1 P' (1 + P.length)) = A' at h6 ⊢
  generalize aeval u (derivative (topPol S T C₀ Q d s.1)) = B at h6 ⊢
  generalize aeval u (topPol S T C₀ Q d s.1) = B' at h6 ⊢
  generalize aeval u (adjPol T C₀ Q d (S.getD s.1 default).ent) = E at h6 ⊢
  clear_value u
  rw [div_pow]
  field_simp
  linear_combination (Q ^ (2 * d + 2) * Q ^ K : ℝ) * h6

/-- The constant coefficient after `k` applications of `divX` is the coefficient `k`. -/
theorem coeff_iterate_divX (k : ℕ) : ∀ p : ℤ[X], (divX^[k] p).coeff 0 = p.coeff k := by
  induction k with
  | zero => intro p; rfl
  | succ k ih => intro p; rw [Function.iterate_succ_apply, ih, coeff_divX]

/-- If the heads pass `polesOk K`, then each has the square root at most once, and a term without
logarithm and root has a pole of the order at most `K`. -/
theorem polesOk_sound {P : List Head} (h : polesOk K P = true) (t : Fin P.length) :
    P[t].s ≤ 1 ∧ (P[t].s = 0 → P[t].t = 0 → P[t].k ≤ K) := by
  have h1 := List.all_eq_true.1 h _ (List.getElem_mem t.2)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h1
  refine ⟨h1.1, fun h2 h3 => ?_⟩
  change P[t.1].s = 0 at h2
  change P[t.1].t = 0 at h3
  change P[t.1].k ≤ K
  omega

namespace Stored

variable {D : Stored} {m₁ m₂ R R' : ℕ}

/-- **A joint at a singular point where the row jumps.** The row `0` of the table is `y`, then
follow the rows of the terms on the left and on the right. -/
theorem joint_jump {k : ℕ} (hl : Legs (D.row N) (eqE D.sys) (eqM D.sys)) (hS : incrs D.sys = true)
    (h1 : withCols 1 D.cs (fun S => sumTest S m₁ m₂) = true) (hk : k + 1 < D.K)
    (hp : D.pt (k + 1) = (C₀, Q)) (hQ : 0 < Q) (hn : 0 < n)
    (hB : centred C₀ Q R (D.leg k) = true) (hB' : centred C₀ Q R' (D.leg (k + 1)) = true)
    (hF : FinChecks N D.cs (D.leg k)) (hF' : FinChecks N D.cs (D.leg (k + 1)))
    (hP : polesOk K (heads (D.leg k)) = true) (hP' : polesOk K (heads (D.leg (k + 1))) = true)
    (ht : headTests N D.sys m₁ T n (D.leg k) 1 = true)
    (ht' : headTests N D.sys m₁ T n (D.leg (k + 1)) (1 + (heads (D.leg k)).length) = true)
    (hj : ∀ i < N, jumpTest D.sys T C₀ Q d K (heads (D.leg k)) (heads (D.leg (k + 1))) N i = true)
    (he : D.errTest N (k + 1) (jumpEta D.sys T C₀ Q d K (heads (D.leg k))
      (heads (D.leg (k + 1))) n) = true) :
    (D.row N).JointOk (eqE D.sys) (eqM D.sys) k := by
  obtain ⟨b1, b2, b3⟩ := centred_sound hB
  obtain ⟨_, b4, b5⟩ := centred_sound hB'
  rw [withCols_eq] at h1
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hR : (0 : ℝ) < R := by exact_mod_cast b2
  have hR' : (0 : ℝ) < R' := by exact_mod_cast b4
  have hpt : (D.row N).p (k + 1) = C₀ / Q := by rw [p_eq, hp]
  have hr := tendsto_rest (o := fun _ : Fin N => 0) h1 hn
    (fun B hB => ⟨(hF.sound B hB).1, b3 B hB⟩) ht
  have hr' := tendsto_rest (o := fun _ : Fin N => 0) h1 hn
    (fun B hB => ⟨(hF'.sound B hB).1, b5 B hB⟩) ht'
  have herr := err_le (N := N) he
  rw [← hpt] at hr hr'
  refine hl.jointOk_jump (N := K) (Q := terms T C₀ Q n 1 (heads (D.leg k)))
    (Q' := terms T C₀ Q n (1 + (heads (D.leg k)).length) (heads (D.leg (k + 1))))
    (y := jumpRow T C₀ Q n) (w := fun x s => aeval (Q * x - C₀ : ℝ) (divX^[K] (jumpDiff D.sys T C₀
      Q d K (heads (D.leg k)) (heads (D.leg (k + 1))) s.1)) / (n * Q ^ (d + 1)))
    (Nat.lt_of_succ_lt hk) rfl (div_pos hR hQ') (div_pos hR' hQ')
    (fun s => Packed.analyticAt_evp' _) (hr.mono_left (nhdsWithin_mono _ fun x hx => ne_of_lt hx))
    (hr'.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx)) (.of_forall fun x => ?_)
    (.of_forall fun x => ?_) (fun t => Packed.analyticAt_terms _ _ _)
    (fun t => Packed.analyticAt_terms _ _ _) (fun t => (polesOk_sound hP t).1)
    (fun t => (polesOk_sound hP' t).1) (fun t => (polesOk_sound hP t).2)
    (fun t => (polesOk_sound hP' t).2) (analyticAt_jumpRow _) ?_
    (.of_forall fun x s => ?_) (fun s => ?_) herr
  · rw [lam_fin (Nat.lt_of_succ_lt hk)]
    exact (sub_add_cancel _ _).symm
  · rw [lam_fin hk]
    exact (sub_add_cancel _ _).symm
  · refine analyticAt_pi_iff.2 fun s => AnalyticAt.div_const ?_
    refine AnalyticAt.aeval_polynomial ?_ _
    fun_prop
  · rw [hpt]
    exact jump_eq hS hQ hn hP hP' hj x s
  · refine le_of_eq ?_
    rw [hpt, mul_div_cancel₀ _ hQ'.ne', sub_self, jumpEta, jumpCf_eq, ← coeff_iterate_divX K,
      abs_div, abs_of_pos (show (0 : ℝ) < n * Q ^ (d + 1) by positivity)]
    push_cast
    congr 2
    rw [← coeff_zero_eq_aeval_zero']
    simp

end Stored

/-! ### An example

The equation `x * F' = -F` with the solution `1 / x`, at the point `1`. With `y = 1` and `K = 1`
the row may jump by `-(1 + u) / u`, where `u = x - 1`: the product with the solution is `-1 / u`,
and its finite part is zero. -/

namespace JumpExample

/-- The system. -/
def sys : List Col := [⟨[[0, 1]], [(0, [[-1]])]⟩]

/-- The test, for the row `y` and for the row `l / u` on the right. -/
def run (y l : List ℤ) : Bool := jumpTest sys [[[y, l]]] 1 1 1 1 [] [⟨0, 0, 1⟩] 1 0

/-- The error. -/
def eta (y l : List ℤ) : ℚ := jumpEta sys [[[y, l]]] 1 1 1 1 [] [⟨0, 0, 1⟩] 1 0

example : run [1] [1, 1] = true := by decide +kernel
example : eta [1] [1, 1] = 0 := by decide +kernel
example : run [2] [1, 1] = false := by decide +kernel
example : run [1] [1, 3] = true := by decide +kernel
example : eta [1] [1, 3] = 2 := by decide +kernel

end JumpExample

end

end QED.FourLoop.Passage.Leg
