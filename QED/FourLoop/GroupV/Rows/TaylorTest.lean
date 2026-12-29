/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.FormTest
public import QED.FourLoop.Passage.RowJumpTest
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.List.GetD

/-!
# Taylor coefficients at `1` of stored polynomials

The joint of the two rows of a value at `t = 1` is an identity of polynomials modulo a power of
`t - 1`, hence one identity of numbers for each of the first Taylor coefficients at `t = 1`. This
file has the programs for these numbers, with their proofs.

* `taylorCoeff r l`: the Taylor coefficient `r` at `1` of the polynomial with the coefficients `l`;
* `withTaylor`: the program for these numbers, with tables of binomial coefficients;
* `addTaylorProduct`: adds a product of two truncated polynomials to a list of coefficients;
* `withEntrySum`: the sum over the entries of a column of the path system. It has many terms, so it
  is computed only at one large number `B`; by a bound of the coefficients (`coeff_zero_of_dvd`) the
  remainder modulo a power of `B` is enough.

The programs pass their results to a test `c`, so that the kernel computes each number once.
-/

open Finset Polynomial
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.LoopB.Passage (evN evN_sub evZ evZ_cons)
open QED.Algebra.RowCert (posI negI)
open QED.Quadrature.ComplexPanel (bindN bindN_eq bindZ bindZ_eq)

@[expose] public section

namespace QED.FourLoop.GroupV.Rows

noncomputable section

/-! ### Taylor coefficients at `1` -/

/-- The Taylor coefficient `r` at `1` of the polynomial with the coefficients `l`. -/
def taylorCoeff (r : ℕ) (l : List ℤ) : ℤ := (taylor 1 (polL l)).coeff r

/-- The binomial coefficients `k.choose r` for `k₀ ≤ k < k₀ + n`. -/
def binomialRow (r k₀ n : ℕ) : List ℕ := (List.range' k₀ n).map fun k => k.choose r

/-- The test `c` of the sum of the products of two lists; `P` and `N` are the sums of the positive
and of the negative terms so far. The value is `false` if the list of the factors is too short. -/
def dotTest (l : List ℤ) : List ℕ → ℕ → ℕ → (ℤ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → (ℤ → Bool) → Bool)
    (fun _ P N c => bindZ (Int.subNatNat P N) c)
    (fun a _ ih T P N c => List.rec (motive := fun _ => Bool) false (fun b T' _ =>
      Int.rec (motive := fun _ => Bool) (fun k => bindN (Nat.add P (Nat.mul k b)) fun P =>
        ih T' P N c)
        (fun k => bindN (Nat.add N (Nat.mul (Nat.succ k) b)) fun N => ih T' P N c) a) T) l

/-- The test of `dotTest` is the test of a Taylor coefficient. -/
private theorem dotTest_sound (r : ℕ) :
    ∀ (l : List ℤ) (k₀ n P N : ℕ) (c : ℤ → Bool), dotTest l (binomialRow r k₀ n) P N c = true →
    c ((P : ℤ) - N + ((1 + X) ^ k₀ * taylor 1 (polL l)).coeff r) = true
  | [], k₀, n, P, N, c, h => by
    replace h : bindZ (Int.subNatNat P N) c = true := h
    rw [bindZ_eq, Int.subNatNat_eq_coe] at h
    simpa using h
  | a :: l, k₀, 0, P, N, c, h => absurd h Bool.false_ne_true
  | a :: l, k₀, n + 1, P, N, c, h => by
    have h0 : binomialRow r k₀ (n + 1) = k₀.choose r :: binomialRow r (k₀ + 1) n := by
      rw [binomialRow, List.range'_succ, List.map_cons]; rfl
    rw [h0] at h
    have h1 : ((1 + X) ^ k₀ * taylor 1 (polL (a :: l))).coeff r =
        a * k₀.choose r + ((1 + X) ^ (k₀ + 1) * taylor 1 (polL l)).coeff r := by
      have h2 : (1 + X : ℤ[X]) ^ k₀ * taylor 1 (polL (a :: l)) =
          C a * (1 + X) ^ k₀ + (1 + X) ^ (k₀ + 1) * taylor 1 (polL l) := by
        rw [polL_cons, map_add, taylor_C, taylor_mul, taylor_X, C_1]
        ring
      rw [h2, coeff_add, coeff_C_mul, coeff_one_add_X_pow]
    rw [h1]
    cases a with
    | ofNat k =>
      replace h : bindN (Nat.add P (Nat.mul k (k₀.choose r))) (fun P =>
        dotTest l (binomialRow r (k₀ + 1) n) P N c) = true := h
      rw [bindN_eq] at h
      have h2 := dotTest_sound r l _ _ _ _ c h
      convert h2 using 2
      change _ = ((P + k * k₀.choose r : ℕ) : ℤ) - N + _
      push_cast [Int.ofNat_eq_natCast]; ring
    | negSucc k =>
      replace h : bindN (Nat.add N (Nat.mul (Nat.succ k) (k₀.choose r))) (fun N =>
        dotTest l (binomialRow r (k₀ + 1) n) P N c) = true := h
      rw [bindN_eq] at h
      have h2 := dotTest_sound r l _ _ _ _ c h
      convert h2 using 2
      change _ = (P : ℤ) - ((N + (k + 1) * k₀.choose r : ℕ) : ℤ) + _
      rw [Int.negSucc_eq]; push_cast; ring

/-- The test `c` of the first Taylor coefficients, one for each table in `bs`. -/
def withTaylor (l : List ℤ) (bs : List (List ℕ)) : (List ℤ → Bool) → Bool :=
  List.rec (motive := fun _ => (List ℤ → Bool) → Bool) (fun c => c [])
    (fun T _ ih c => dotTest l T 0 0 fun t => ih fun L => c (t :: L)) bs

/-- The tables of the binomial coefficients. -/
def binomialTables (m n : ℕ) : List (List ℕ) := (List.range m).map fun r => binomialRow r 0 n

private theorem withTaylor_map (l : List ℤ) (n : ℕ) :
    ∀ (rs : List ℕ) (c : List ℤ → Bool),
    withTaylor l (rs.map fun r => binomialRow r 0 n) c = true → c (rs.map fun r =>
      taylorCoeff r l) = true
  | [], c, h => h
  | r :: rs, c, h => by
    replace h : dotTest l (binomialRow r 0 n) 0 0 (fun t => withTaylor l (rs.map fun r =>
      binomialRow r 0 n) fun L => c (t :: L)) = true := h
    have h1 := dotTest_sound r l _ _ _ _ _ h
    rw [pow_zero, one_mul, Nat.cast_zero, sub_zero, zero_add] at h1
    exact withTaylor_map l n rs _ h1

/-- The list of the first `m` values of `f`. -/
def firstValues (m : ℕ) (f : ℕ → ℤ) : List ℤ := (List.range m).map f

/-- A test with `withTaylor` is the same test of the first Taylor coefficients. -/
theorem withTaylor_sound {l : List ℤ} {m n : ℕ} {c : List ℤ → Bool}
    (h : withTaylor l (binomialTables m n) c = true) :
    c (firstValues m fun r => taylorCoeff r l) = true := withTaylor_map l n _ c h

/-- The members of the list of the first values. -/
theorem firstValues_getD {m k : ℕ} (f : ℕ → ℤ) (hk : k < m) : (firstValues m f).getD k 0 = f k := by
  rw [firstValues, List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

/-! ### Products -/

/-- Only the first coefficients of the factors matter for the first coefficients of a product. -/
theorem coeff_mul_congr_of_le {R : Type} [CommRing R] {p p' q q' : R[X]} {k : ℕ}
    (h : ∀ j ≤ k, p.coeff j = p'.coeff j) (h' : ∀ j ≤ k, q.coeff j = q'.coeff j) :
    (p * q).coeff k = (p' * q').coeff k := by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun a ha => ?_
  have := mem_antidiagonal.1 ha
  rw [h _ (by omega), h' _ (by omega)]

/-- The test `c` of the list `A` plus `q` times the product of `y` and `τ`, from the coefficient
`k` on. -/
def addTaylorProduct (q : ℤ) (y τ : List ℤ) (A : List ℤ) : ℕ → (List ℤ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (List ℤ → Bool) → Bool) (fun _ c => c [])
    (fun a _ ih k c => bindZ (Int.add a (Int.mul q (mulCf y τ k))) fun b => ih (Nat.succ k) fun L =>
      c (b :: L)) A

private theorem addTaylorProduct_map (q : ℤ) (y τ : List ℤ) (f : ℕ → ℤ) :
    ∀ (n k : ℕ) (c : List ℤ → Bool),
    addTaylorProduct q y τ ((List.range' k n).map f) k c =
      c ((List.range' k n).map fun i => f i + q * (polL y * polL τ).coeff i)
  | 0, _, _ => rfl
  | n + 1, k, c => by
    have h1 : addTaylorProduct q y τ ((List.range' k (n + 1)).map f) k c =
      bindZ (Int.add (f k) (Int.mul q (mulCf y τ k))) fun b =>
          addTaylorProduct q y τ ((List.range' (k + 1) n).map f) (k + 1)
        fun L => c (b :: L) := by rw [List.range'_succ, List.map_cons]; rfl
    rw [h1, bindZ_eq, addTaylorProduct_map q y τ f n (k + 1), List.range'_succ, List.map_cons,
        mulCf_eq]
    rfl

/-- What `addTaylorProduct` computes. -/
theorem addTaylorProduct_eq (q : ℤ) (y τ : List ℤ) (f : ℕ → ℤ) (m : ℕ) (c : List ℤ → Bool) :
    addTaylorProduct q y τ (firstValues m f) 0 c = c (firstValues m fun i =>
      f i + q * (polL y * polL τ).coeff i) := by
  rw [firstValues, List.range_eq_range', addTaylorProduct_map q y τ f m 0 c, firstValues,
    List.range_eq_range']

/-- The step for a polynomial with the Taylor coefficients `τ`. -/
theorem addTaylorProduct_taylor {q : ℤ} {y l : List ℤ} {f : ℕ → ℤ} {m : ℕ}
    {c : List ℤ → Bool}
    (h : addTaylorProduct q y (firstValues m fun r => taylorCoeff r l) (firstValues m f) 0 c =
        true) :
    c (firstValues m fun i => f i + q * (polL y * taylor 1 (polL l)).coeff i) = true := by
  rw [addTaylorProduct_eq] at h
  refine Eq.trans (congrArg c ?_) h
  refine List.map_congr_left fun i hi => ?_
  rw [coeff_mul_congr_of_le (fun _ _ => rfl) fun j hj => ?_]
  rw [coeff_polL, firstValues_getD _ (lt_of_le_of_lt hj (List.mem_range.1 hi)), taylorCoeff]

/-! ### The adjoint operator -/

/-- The sum over the entries of a column, moved to `1`. -/
def entrySum (Y : ITree (List ℤ)) (l : List (ℕ × List (List ℤ))) : ℤ[X] :=
  (l.map fun p => polL (Y.get p.1) * taylor 1 (polL (p.2.getD 0 []))).sum

/-- The first Taylor coefficients are bounded by the value at `2` with the absolute values of the
coefficients. -/
private theorem abs_taylorCoeff_le (r : ℕ) :
    ∀ l : List ℤ, |(taylor 1 (polL l)).coeff r| ≤ (evN Int.natAbs 2 l : ℤ)
  | [] => by simp [evN]
  | c :: l => by
    have h1 : evN Int.natAbs 2 (c :: l) = c.natAbs + 2 * evN Int.natAbs 2 l := rfl
    have h2 : taylor 1 (polL (c :: l)) = C c + (X * taylor 1 (polL l) + taylor 1 (polL l)) := by
      rw [polL_cons, map_add, taylor_C, taylor_mul, taylor_X, C_1]; ring
    have h3 : |(C c : ℤ[X]).coeff r| ≤ (c.natAbs : ℤ) := by
      rw [coeff_C]
      split_ifs
      · rw [Int.abs_eq_natAbs]
      · simp
    have h4 : |(X * taylor 1 (polL l)).coeff r| ≤ (evN Int.natAbs 2 l : ℤ) := by
      cases r with
      | zero => simp
      | succ r => rw [coeff_X_mul]; exact abs_taylorCoeff_le r l
    rw [h2, h1, coeff_add, coeff_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have h5 := abs_taylorCoeff_le r l
    have h6 := (abs_add_le _ _).trans (add_le_add h3 ((abs_add_le _ _).trans (add_le_add h4 h5)))
    linarith

/-- The coefficients of a product. -/
private theorem abs_coeff_mul_le {q : ℤ[X]} {m : ℤ} (h : ∀ r, |q.coeff r| ≤ m) :
    ∀ (l : List ℤ) (k : ℕ),
    |(polL l * q).coeff k| ≤ absSum l * m
  | [], k => by simp [absSum]
  | c :: l, k => by
    have h1 : absSum (c :: l) = c.natAbs + absSum l := rfl
    have h2 : polL (c :: l) * q = C c * q + X * (polL l * q) := by rw [polL_cons]; ring
    have hm : 0 ≤ m := (abs_nonneg _).trans (h 0)
    have h3 : |(X * (polL l * q)).coeff k| ≤ absSum l * m := by
      cases k with
      | zero => simpa using mul_nonneg (Int.natCast_nonneg _) hm
      | succ k => rw [coeff_X_mul]; exact abs_coeff_mul_le h l k
    rw [h2, h1, coeff_add, coeff_C_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, Int.abs_eq_natAbs c]
    push_cast
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h k) (abs_nonneg _)) h3

/-- The value of the polynomial with the coefficients `l` at `B`. -/
theorem evZ_eq (B : ℕ) : ∀ l : List ℤ, evZ B l = (polL l).eval (B : ℤ)
  | [] => by simp [evZ]
  | c :: l => by rw [evZ_cons, evZ_eq B l, polL_cons, eval_add, eval_C, eval_mul, eval_X]

/-- The values of the lists at `B`, the positive and the negative part. -/
def packedValues (B : ℕ) (l : List ℤ) : ℕ × ℕ := (evN posI B l, evN negI B l)

/-- The test `c` of the tree of the values at `B`, which are computed first. -/
def withPacked (B : ℕ) (Y : ITree (List ℤ)) : (ITree (ℕ × ℕ) → Bool) → Bool :=
  ITree.rec (motive := fun _ => (ITree (ℕ × ℕ) → Bool) → Bool)
    (fun l c => bindN (evN posI B l) fun a => bindN (evN negI B l) fun b => c (.leaf (a, b)))
    (fun m _ _ l r c => l fun l => r fun r => c (.node m l r)) Y

/-- What `withPacked` computes. -/
theorem withPacked_eq (B : ℕ) :
    ∀ (Y : ITree (List ℤ)) (c : ITree (ℕ × ℕ) → Bool), withPacked B Y c = c (Y.map (packedValues B))
  | .leaf l, c => by
    change bindN _ (fun a => bindN _ fun b => c (.leaf (a, b))) = _
    rw [bindN_eq, bindN_eq]; rfl
  | .node m l r, c => by
    change withPacked B l (fun l => withPacked B r fun r => c (.node m l r)) = _
    rw [withPacked_eq B l, withPacked_eq B r]; rfl

/-- The test `c` of the sum over the entries of a column at the number `B`: its positive and its
negative part, and a bound of its coefficients. -/
def withEntrySum (B : ℕ) (U : ITree (ℕ × ℕ)) (l : List (ℕ × List (List ℤ))) :
    ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool) (fun P N S c => c P N S)
    (fun p _ ih P N S c => bindN (evN posI (Nat.succ B) (p.2.getD 0 [])) fun a =>
      bindN (evN negI (Nat.succ B) (p.2.getD 0 [])) fun b =>
      bindN (Nat.add S (evN Int.natAbs 2 (p.2.getD 0 []))) fun S =>
      Prod.rec (motive := fun _ => Bool) (fun u v =>
        bindN (Nat.add P (Nat.add (Nat.mul u a) (Nat.mul v b))) fun P =>
        bindN (Nat.add N (Nat.add (Nat.mul u b) (Nat.mul v a))) fun N => ih P N S c) (U.get p.1)) l

/-- The numbers that `withEntrySum` computes are the value of the sum at `B` and a bound of its
coefficients. -/
theorem withEntrySum_sound {B m : ℕ} {Y : ITree (List ℤ)} (hY : ∀ i, absSum (Y.get i) ≤ m) :
    ∀ {l : List (ℕ × List (List ℤ))} {P N S : ℕ} {c : ℕ → ℕ → ℕ → Bool},
      withEntrySum B (Y.map (packedValues B)) l P N S c = true →
      ∃ P' N' S' : ℕ, c P' N' S' = true ∧ (P' : ℤ) - N' = P - N + (entrySum Y l).eval (B : ℤ) ∧
        ∀ k, |(entrySum Y l).coeff k| + m * S ≤ m * S'
  | [], P, N, S, c, h => ⟨P, N, S, h, by simp [entrySum], fun k => by simp [entrySum]⟩
  | p :: l, P, N, S, c, h => by
    set q := p.2.getD 0 [] with hq
    replace h : (bindN (evN posI (Nat.succ B) q) fun a => bindN (evN negI (Nat.succ B) q) fun b =>
      bindN (Nat.add S (evN Int.natAbs 2 q)) fun S =>
      Prod.rec (motive := fun _ => Bool) (fun u v =>
        bindN (Nat.add P (Nat.add (Nat.mul u a) (Nat.mul v b))) fun P =>
        bindN (Nat.add N (Nat.add (Nat.mul u b) (Nat.mul v a))) fun N =>
          withEntrySum B (Y.map (packedValues B)) l P N S c)
          ((Y.map (packedValues B)).get p.1)) = true := h
    rw [bindN_eq, bindN_eq, bindN_eq, ITree.get_map] at h
    replace h : (bindN (Nat.add P (Nat.add (Nat.mul (evN posI B (Y.get p.1))
      (evN posI (Nat.succ B) q))
        (Nat.mul (evN negI B (Y.get p.1)) (evN negI (Nat.succ B) q)))) fun P =>
      bindN (Nat.add N (Nat.add (Nat.mul (evN posI B (Y.get p.1)) (evN negI (Nat.succ B) q))
        (Nat.mul (evN negI B (Y.get p.1)) (evN posI (Nat.succ B) q)))) fun N =>
          withEntrySum B (Y.map (packedValues B)) l P N (Nat.add S (evN Int.natAbs 2 q)) c) =
            true := h
    rw [bindN_eq, bindN_eq] at h
    obtain ⟨P', N', S', h1, h2, h3⟩ := withEntrySum_sound hY h
    have h4 : entrySum Y (p :: l) = polL (Y.get p.1) * taylor 1 (polL q) + entrySum Y l := by
      rw [entrySum, List.map_cons, List.sum_cons]; rfl
    refine ⟨P', N', S', h1, ?_, fun k => ?_⟩
    · have h5 := evN_sub B (Y.get p.1)
      have h6 := evN_sub (Nat.succ B) q
      rw [evZ_eq] at h5 h6
      rw [h2, h4, eval_add, eval_mul, taylor_eval, show (B : ℤ) + 1 =
        ((Nat.succ B : ℕ) : ℤ) by push_cast; rfl, ← h5, ← h6]
      change ((P + (_ * _ + _ * _) : ℕ) : ℤ) - ((N + (_ * _ + _ * _) : ℕ) : ℤ) + _ = _
      push_cast
      ring
    · have h5 := h3 k
      have h6 := (abs_coeff_mul_le (fun r => abs_taylorCoeff_le r q) (Y.get p.1) k).trans
        (mul_le_mul_of_nonneg_right (Int.ofNat_le.2 (hY p.1)) (Int.natCast_nonneg _))
      change _ + (m : ℤ) * ((S + evN Int.natAbs 2 q : ℕ) : ℤ) ≤ _ at h5
      rw [h4, coeff_add]
      have h7 := abs_add_le ((polL (Y.get p.1) * taylor 1 (polL q)).coeff k)
        ((entrySum Y l).coeff k)
      push_cast at h5 ⊢
      linarith

/-- The coefficients of a polynomial below `κ` vanish if they are small and the value at a large
number is divisible by a power of this number. -/
theorem coeff_zero_of_dvd {B : ℤ} :
    ∀ (κ : ℕ) {r : ℤ[X]}, (∀ k < κ, |r.coeff k| < B) → B ^ κ ∣ r.eval B →
    ∀ k < κ, r.coeff k = 0
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | κ + 1, r, hr, h, k, hk => by
    have h1 : r.eval B = r.divX.eval B * B + r.coeff 0 := by
      conv_lhs => rw [← divX_mul_X_add r]
      simp
    have h2 : r.coeff 0 = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd ?_ (hr 0 (Nat.succ_pos κ))
      have h3 : B ∣ r.eval B := (Dvd.intro_left (B ^ κ) (pow_succ B κ).symm).trans h
      rw [h1] at h3
      exact (Int.dvd_add_right (Dvd.intro_left _ rfl)).1 h3
    have hB : B ≠ 0 := ((abs_nonneg _).trans_lt (hr 0 (Nat.succ_pos κ))).ne'
    rcases k with _ | k
    · exact h2
    · rw [← coeff_divX]
      refine coeff_zero_of_dvd κ (fun k hk => by rw [coeff_divX]; exact hr _ (Nat.succ_lt_succ hk))
        ?_ k (by omega)
      rw [h1, h2, add_zero, pow_succ] at h
      exact Int.dvd_of_mul_dvd_mul_right hB h

end

end QED.FourLoop.GroupV.Rows
