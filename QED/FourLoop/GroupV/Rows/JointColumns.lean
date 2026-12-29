/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.ChangeTest
public import QED.FourLoop.GroupV.Rows.TaylorTest

/-!
# The columns of a row at the joint `t = 1`

The finite part of a row at `t = 1`, written for the functions of the path, is a product of the
parts of the row with a column of the matrix of the change of the functions. `withColumnSum`
computes its first Taylor coefficients at `1`, `sum_rows_eq_sum_column` says that it is a sum over
the entries of the column, and `partsTest` tests the stored Taylor coefficients of the parts
themselves.
-/

open Finset Polynomial
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.LoopB.Passage (evN evN_sub evZ evZ_cons)
open QED.Algebra.RowCert (posI negI)
open QED.Quadrature.ComplexPanel (bindN bindN_eq bindZ bindZ_eq)
open QED.FourLoop.Passage.Packed (Head)

@[expose] public section

namespace QED.FourLoop.GroupV.Rows

noncomputable section

/-! ### The rows -/

/-- The test `c` of the sum over the entries of a column of the matrix. The lists in `U` are the
first Taylor coefficients of the parts of the row, and `d` is a common denominator of the entries.
-/
def withColumnSum (bs : List (List ℕ)) (d : ℕ) (U : ITree (List ℤ)) (r : List (ℕ × ℕ × List ℤ)) :
    List ℤ → (List ℤ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℤ → (List ℤ → Bool) → Bool) (fun A c => c A)
    (fun e _ ih A c => List.rec (motive := fun _ => Bool) (ih A c) (fun a p _ =>
      bindN (Nat.div d e.2.1) fun q =>
      and (Nat.beq (Nat.mul e.2.1 q) d) (withTaylor e.2.2 bs fun τ => addTaylorProduct (Int.ofNat q)
        (a :: p) τ A 0 fun A => ih A c))
        (U.get e.1)) r

/-- The polynomial of an entry of the matrix, given by its denominator and its coefficients. -/
def entryPolynomial (g : ℕ × List ℤ) : ℚ[X] := C ((g.1 : ℚ)⁻¹) * (polL g.2).map (Int.castRingHom ℚ)

/-- The entry with the number `i` in a row of the matrix. -/
def matrixEntry (r : List (ℕ × ℕ × List ℤ)) (i : ℕ) : ℚ[X] := (r.map fun e => if e.1 = i then
  entryPolynomial e.2 else 0).sum

/-- The Taylor coefficient `k` at `1` of a polynomial over the rational numbers. -/
def ratTaylor (k : ℕ) (f : ℚ[X]) : ℚ := (taylor 1 f).coeff k

/-- The Taylor coefficients of a sum. -/
theorem ratTaylor_add (k : ℕ) (f g : ℚ[X]) :
    ratTaylor k (f + g) = ratTaylor k f + ratTaylor k g := by
      rw [ratTaylor, map_add, coeff_add]; rfl

/-- The change from integers to rational numbers commutes with the Taylor expansion. -/
theorem taylor_map_int (l : List ℤ) : taylor 1 ((polL l).map (Int.castRingHom ℚ)) =
    (taylor 1 (polL l)).map (Int.castRingHom ℚ) := by
  rw [taylor_apply, taylor_apply, map_comp]
  simp

/-- The first `m` Taylor coefficients of `F` at `1` are the numbers `p`. -/
def HasTaylor (m : ℕ) (F : ℚ[X]) (p : List ℤ) : Prop := ∀ k < m, ratTaylor k F = p.getD k 0

/-- The first Taylor coefficients of a product. -/
theorem HasTaylor.mul {m : ℕ} {F : ℚ[X]} {p : List ℤ} (h : HasTaylor m F p) (l : List ℤ)
    {k : ℕ} (hk : k < m) :
    ratTaylor k (F * (polL l).map (Int.castRingHom ℚ)) =
      ((polL p * taylor 1 (polL l)).coeff k : ℤ) := by
  have h1 : (((polL p * taylor 1 (polL l)).coeff k : ℤ) : ℚ) =
      ((polL p).map (Int.castRingHom ℚ) * (taylor 1 (polL l)).map (Int.castRingHom ℚ)).coeff k := by
    rw [← Polynomial.map_mul, coeff_map]; rfl
  rw [h1, ratTaylor, taylor_mul, taylor_map_int]
  refine coeff_mul_congr_of_le (fun j hj => ?_) fun _ _ => rfl
  rw [coeff_map, coeff_polL]
  exact h j (by omega)

private theorem HasTaylor.zero {m : ℕ} {F : ℚ[X]} (h : HasTaylor m F []) (G : ℚ[X]) {k : ℕ}
    (hk : k < m) :
    ratTaylor k (F * G) = 0 := by
  rw [ratTaylor, taylor_mul, coeff_mul_congr_of_le (p' := 0) (q' := taylor 1 G) (fun j hj =>
    ?_) fun _ _ => rfl, zero_mul, coeff_zero]
  rw [coeff_zero]
  have h1 := h j (by omega)
  rw [ratTaylor] at h1
  simpa using h1

/-- The numbers that `withColumnSum` computes are the first Taylor coefficients of the sum, times
`d`. -/
theorem withColumnSum_sound {m n d N : ℕ} (hd : 0 < d) {U : ITree (List ℤ)} {F : ℕ → ℚ[X]}
    (hF : ∀ j < N, HasTaylor m (F j) (U.get j)) :
    ∀ {r : List (ℕ × ℕ × List ℤ)} {f : ℕ → ℤ} {c : List ℤ → Bool}, (∀ e ∈ r, e.1 < N) →
      withColumnSum (binomialTables m n) d U r (firstValues m f) c = true →
        ∃ g : ℕ → ℤ, (∀ k < m, (g k : ℚ) = f k + d * ratTaylor k (r.map fun e =>
          F e.1 * entryPolynomial e.2).sum) ∧ c (firstValues m g) = true
  | [], f, c, _, h => ⟨f, fun k _ => by simp [ratTaylor], h⟩
  | e :: r, f, c, hr, h => by
    obtain ⟨hr1, hr2⟩ := List.forall_mem_cons.1 hr
    have h0 (k : ℕ) : ratTaylor k ((e :: r).map fun e => F e.1 * entryPolynomial e.2).sum =
        ratTaylor k (F e.1 * entryPolynomial e.2) + ratTaylor k (r.map fun e =>
          F e.1 * entryPolynomial e.2).sum := by
      rw [List.map_cons, List.sum_cons, ratTaylor_add]
    replace h : List.rec (motive := fun _ => Bool) (withColumnSum (binomialTables m n) d U r
      (firstValues m f) c) (fun a p _ =>
      bindN (Nat.div d e.2.1) fun q =>
        and (Nat.beq (Nat.mul e.2.1 q) d) (withTaylor e.2.2 (binomialTables m n) fun τ =>
        addTaylorProduct (Int.ofNat q) (a :: p) τ (firstValues m f) 0 fun A =>
          withColumnSum (binomialTables m n) d U r A c)) (U.get e.1) = true := h
    have hF1 := hF e.1 hr1
    cases h1 : U.get e.1 with
    | nil =>
      rw [h1] at h hF1
      obtain ⟨g, h2, h3⟩ := withColumnSum_sound hd hF hr2 h
      exact ⟨g, fun k hk => by rw [h2 k hk, h0, hF1.zero _ hk, zero_add], h3⟩
    | cons a p =>
      rw [h1] at h hF1
      replace h : (bindN (Nat.div d e.2.1) fun q =>
        and (Nat.beq (Nat.mul e.2.1 q) d) (withTaylor e.2.2 (binomialTables m n) fun τ =>
        addTaylorProduct (Int.ofNat q) (a :: p) τ (firstValues m f) 0 fun A =>
          withColumnSum (binomialTables m n) d U r A c)) = true := h
      rw [bindN_eq, Bool.and_eq_true] at h
      obtain ⟨h4, h5⟩ := h
      have h4 : e.2.1 * (d / e.2.1) = d := Nat.eq_of_beq_eq_true h4
      obtain ⟨g, h2, h3⟩ := withColumnSum_sound hd hF hr2 (addTaylorProduct_taylor (withTaylor_sound
        h5))
      refine ⟨g, fun k hk => ?_, h3⟩
      have he : (e.2.1 : ℚ) ≠ 0 := by
        rintro h6
        rw [Nat.cast_eq_zero] at h6
        rw [h6, zero_mul] at h4
        omega
      have h7 : ((d / e.2.1 : ℕ) : ℚ) = d * (e.2.1 : ℚ)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ he, mul_comm]
        exact_mod_cast h4
      have h8 : ratTaylor k (F e.1 * entryPolynomial e.2) =
          (e.2.1 : ℚ)⁻¹ * ((polL (a :: p) * taylor 1 (polL e.2.2)).coeff k : ℤ) := by
        rw [← hF1.mul e.2.2 hk, entryPolynomial, mul_left_comm, ratTaylor, taylor_mul, taylor_C,
          coeff_C_mul]; rfl
      rw [h2 k hk, h0, h8, show Int.ofNat (Nat.div d e.2.1) = ((d / e.2.1 : ℕ) : ℤ) from rfl,
        Int.cast_add, Int.cast_mul,
        Int.cast_natCast, h7]
      ring

/-! ### Rows and columns of the matrix -/

private theorem matrixEntry_eq (i : ℕ) {r : List (ℕ × ℕ × List ℤ)} (h : Increasing r) :
    matrixEntry r i = (findEntry i r).elim 0 entryPolynomial :=
      sum_ite_eq_findEntry i entryPolynomial h

/-- The sum over the rows is the sum over the entries of the column. -/
theorem sum_rows_eq_sum_column {l c : MatrixRows} {gl gc : ℕ → List (ℕ × ℕ × List ℤ)}
    {N n : ℕ} (hl : (List.range N).map gl = l) (hc : (List.range n).map gc = c)
    (h1 : entriesTest gc n l 0 = true) (h2 : entriesTest gl N c 0 = true) (F : ℕ → ℚ[X]) {i : ℕ}
    (hi : i < n) :
    ∑ j ∈ range N, F j * matrixEntry (l.getD j []) i = ((c.getD i []).map fun e =>
      F e.1 * entryPolynomial e.2).sum := by
  have h3 := (entriesTest_sound h2 i).1
  rw [← Fin.sum_univ_eq_sum_range (fun j => F j * matrixEntry (l.getD j []) i) N,
    ← sum_findEntry (N := N) (fun j g => F j * entryPolynomial g) (increasing_of_test h3).1
      fun p hp => ((increasing_of_test h3).2 p hp).2]
  refine sum_congr rfl fun j _ => ?_
  rw [matrixEntry_eq i (increasing_of_test (entriesTest_sound h1 j).1).1,
    findEntry_comm hl hc h1 h2 j.2 hi]
  cases findEntry (j : ℕ) (c.getD i []) with
  | none => simp
  | some g => rfl

/-! ### The parts of a row -/

/-- The list `p` contains the first Taylor coefficients of the parts, times the denominator. -/
def partsTest (T : Tab) (Q d K N : ℕ) (P : List Head) (p : ITree (List ℤ)) : Bool :=
  allBelow (fun j => allBelow (fun k => decide (at' 0 (p.get j) k = Int.mul (headCf T Q d K j k P 1)
    (Int.ofNat (Nat.pow Q k)))) (K + 1)) N

/-- A true test gives the first Taylor coefficients of the parts of a row. -/
theorem partsTest_sound {T : Tab} {Q d K N : ℕ} {P : List Head} {p : ITree (List ℤ)}
    (h : partsTest T Q d K N P p = true) {q : ℚ} (hq : q ≠ 0) {j : ℕ} (hj : j < N) :
    HasTaylor (K + 1) (C q * (C (1 / q) *
      ((headPol T Q d K j P 1).map (Int.castRingHom ℚ)).comp (C (Q : ℚ) * X - C (Q : ℚ))))
        (p.get j) := by
  intro k hk
  have h1 := of_decide_eq_true (allBelow_sound (allBelow_sound h j hj) k hk)
  rw [at'_eq, headCf_eq] at h1
  rw [h1, ← mul_assoc, ← C_mul, mul_one_div_cancel hq, C_1, one_mul, ratTaylor, taylor_apply,
    comp_assoc]
  have h2 : ((C (Q : ℚ) * X - C (Q : ℚ) : ℚ[X])).comp (X + C 1) = C (Q : ℚ) * X := by
    rw [sub_comp, mul_comp, C_comp, X_comp, C_1]; ring
  rw [h2]
  rw [comp_C_mul_X_coeff, coeff_map]
  change _ = ((_ * ((Q ^ k : ℕ) : ℤ) : ℤ) : ℚ)
  push_cast
  rfl

end

end QED.FourLoop.GroupV.Rows
