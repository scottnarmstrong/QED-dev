/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactP1Common
public import QED.ThreeLoopE.SetEMastersI4PlanKron

/-!
# Set (e), master I₄: fast comparison of finite expressions

Finite expressions are expanded from the leaves, and equal monomials are
collected at every node.  The rational coefficients are packed integers over
powers of one fixed denominator.
-/

@[expose] public section

open Polynomial

namespace QED.ThreeLoopE

/-- Polynomial with the listed natural coefficients. -/
noncomputable def i4KronPoly : List ℕ → ℕ[X]
  | [] => 0
  | a :: p => C a + X * i4KronPoly p

/-- Packed value of a list of natural coefficients. -/
def i4KronPack : List ℕ → ℕ
  | [] => 0
  | a :: p => a + i4KronBase * i4KronPack p

/-- Sum of a list of natural coefficients. -/
def i4KronMass : List ℕ → ℕ
  | [] => 0
  | a :: p => a + i4KronMass p

private theorem kron_poly_pack (p : List ℕ) :
    (i4KronPoly p).eval i4KronBase = i4KronPack p := by
  induction p with
  | nil => simp [i4KronPoly, i4KronPack]
  | cons a p ih => simp [i4KronPoly, i4KronPack, ih]

private theorem kron_poly_mass (p : List ℕ) : (i4KronPoly p).eval 1 = i4KronMass p := by
  induction p with
  | nil => simp [i4KronPoly, i4KronMass]
  | cons a p ih => simp [i4KronPoly, i4KronMass, ih]

private theorem kron_poly_value (y : ℝ) (p : List ℕ) :
    aeval y (i4KronPoly p) = I4ExactPolynomial.value y (p.map (↑· : ℕ → ℚ)) := by
  induction p with
  | nil => simp [i4KronPoly, I4ExactPolynomial.value]
  | cons a p ih => simp [i4KronPoly, I4ExactPolynomial.value, ih]

/-- Coefficients of 24y²(1+y)⁴(1+2y)⁶. -/
def i4KronDen : List ℕ :=
  [0, 0, 24, 384, 2736, 11424, 30936, 56736, 71328, 60672, 33408, 10752, 1536]

/-- Cofactors of the denominators in 2y²(1+y)⁴(1+2y)⁶. -/
def i4KronCofactors : List (List ℚ × List ℕ) := [
  ([1], [0, 0, 2, 32, 228, 952, 2578, 4728, 5944, 5056, 2784, 896, 128]),
  ([0, 1], [0, 2, 32, 228, 952, 2578, 4728, 5944, 5056, 2784, 896, 128]),
  ([1, 1], [0, 0, 2, 30, 198, 754, 1824, 2904, 3040, 2016, 768, 128]),
  ([1, 2], [0, 0, 2, 28, 172, 608, 1362, 2004, 1936, 1184, 416, 64]),
  ([0, 1, 1], [0, 2, 30, 198, 754, 1824, 2904, 3040, 2016, 768, 128]),
  ([0, 2], [0, 1, 16, 114, 476, 1289, 2364, 2972, 2528, 1392, 448, 64]),
  ([2, 2], [0, 0, 1, 15, 99, 377, 912, 1452, 1520, 1008, 384, 64]),
  ([0, 2, 2], [0, 1, 15, 99, 377, 912, 1452, 1520, 1008, 384, 64]),
  ([0, 0, 1], [2, 32, 228, 952, 2578, 4728, 5944, 5056, 2784, 896, 128]),
  ([1, 2, 1], [0, 0, 2, 28, 170, 584, 1240, 1664, 1376, 640, 128]),
  ([1, 4, 4], [0, 0, 2, 24, 124, 360, 642, 720, 496, 192, 32]),
  ([0, 1, 2, 1], [0, 2, 28, 170, 584, 1240, 1664, 1376, 640, 128]),
  ([0, 0, 1, 1], [2, 30, 198, 754, 1824, 2904, 3040, 2016, 768, 128]),
  ([1, 3, 3, 1], [0, 0, 2, 26, 144, 440, 800, 864, 512, 128]),
  ([0, 0, 1, 2, 1], [2, 28, 170, 584, 1240, 1664, 1376, 640, 128]),
  ([1, 4, 6, 4, 1], [0, 0, 2, 24, 120, 320, 480, 384, 128]),
  ([0, 0, 1, 14, 85, 292, 620, 832, 688, 320, 64], [2, 4, 2])]

private theorem kron_cofactors_check :
    (i4KronCofactors.all fun q =>
      decide (I4ExactPolynomial.mul q.1 (q.2.map fun n : ℕ => 12 * (n : ℚ)) =
        i4KronDen.map (↑· : ℕ → ℚ))) = true := by
  decide +kernel

/-- The packed denominator. -/
def i4KronDenPack : ℕ := i4KronPack i4KronDen

/-- The coefficient sum of the denominator. -/
def i4KronDenMass : ℕ := i4KronMass i4KronDen

private theorem kron_den_ne {y : ℝ} (hy : 0 < y) : aeval y (i4KronPoly i4KronDen) ≠ 0 := by
  rw [kron_poly_value]
  exact (i4_exact_poly_value_positive hy (by decide +kernel)).ne'

/-- Compare two lists of rational coefficients. -/
def i4KronListEq : List ℚ → List ℚ → Bool
  | [], [] => true
  | a :: p, b :: q => decide (a.num = b.num) && Nat.beq a.den b.den && i4KronListEq p q
  | _, _ => false

private theorem kron_list_eq {p q : List ℚ} (h : i4KronListEq p q = true) : p = q := by
  induction p generalizing q with
  | nil => cases q with
    | nil => rfl
    | cons => exact Bool.noConfusion h
  | cons a p ih => cases q with
    | nil => exact Bool.noConfusion h
    | cons b q =>
      simp only [i4KronListEq, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [ih h.2, Rat.ext h.1.1 (Nat.eq_of_beq_eq_true h.1.2)]

/-- Find the cofactor of a denominator. -/
def i4KronFind (d : List ℚ) : List (List ℚ × List ℕ) → Option (List ℕ)
  | [] => none
  | q :: u => bif i4KronListEq d q.1 then some q.2 else i4KronFind d u

private theorem kron_find {d : List ℚ} {c : List ℕ} {u : List (List ℚ × List ℕ)}
    (h : i4KronFind d u = some c) : (d, c) ∈ u := by
  induction u with
  | nil => cases h
  | cons q u ih =>
    rw [i4KronFind] at h
    cases hq : i4KronListEq d q.1 with
    | true =>
      rw [hq] at h
      rw [kron_list_eq hq, ← Option.some.inj h]
      exact List.mem_cons_self
    | false =>
      rw [hq] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Positive part, negative part and mass of twelve times a rational polynomial. -/
def i4KronNumerator : List ℚ → Option (ℕ × ℕ × ℕ)
  | [] => some (0, 0, 0)
  | q :: p =>
    match i4KronNumerator p with
    | none => none
    | some (a, b, m) =>
      bif Nat.beq (12 / q.den * q.den) 12 then
        match q.num with
        | .ofNat n => some (n * (12 / q.den) + i4KronBase * a, i4KronBase * b,
            n * (12 / q.den) + m)
        | .negSucc n => some (i4KronBase * a, (n + 1) * (12 / q.den) + i4KronBase * b,
            (n + 1) * (12 / q.den) + m)
      else none

private theorem kron_numerator (y : ℝ) {p : List ℚ} {a b m : ℕ}
    (h : i4KronNumerator p = some (a, b, m)) :
    ∃ P N : ℕ[X], P.eval i4KronBase = a ∧ N.eval i4KronBase = b ∧ P.eval 1 + N.eval 1 = m ∧
      aeval y P - aeval y N = 12 * I4ExactPolynomial.value y p := by
  induction p generalizing a b m with
  | nil =>
    simp only [i4KronNumerator, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨0, 0, by simp, by simp, by simp, by simp [I4ExactPolynomial.value]⟩
  | cons q p ih =>
    rw [i4KronNumerator] at h
    split at h
    · cases h
    · rename_i a' b' m' hp
      obtain ⟨P, N, h₁, h₂, h₃, h₄⟩ := ih hp
      cases hd : Nat.beq (12 / q.den * q.den) 12 with
      | false => rw [hd] at h; cases h
      | true =>
        rw [hd] at h
        have hd' : ((12 / q.den : ℕ) : ℝ) * q.den = 12 := by
          exact_mod_cast Nat.eq_of_beq_eq_true hd
        have hq0 : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
        have hq : (q : ℝ) = (q.num : ℝ) / q.den := Rat.cast_def q
        have hv : 12 * (q : ℝ) = (q.num : ℝ) * (12 / q.den : ℕ) := by
          rw [hq, ← hd']
          field_simp
        dsimp only [Bool.cond_true] at h
        split at h
        · rename_i n hn
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨C (n * (12 / q.den)) + X * P, X * N, ?_, ?_, ?_, ?_⟩
          · simp [h₁]
          · simp [h₂]
          · simp only [eval_add, eval_mul, eval_C, eval_X, one_mul, ← h₃]
            ring
          · rw [hn] at hv
            simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at hv
            simp only [map_add, map_mul, aeval_X, I4ExactPolynomial.value,
              eq_natCast]
            simp only [map_natCast]
            linear_combination y * h₄ - hv
        · rename_i n hn
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨X * P, C ((n + 1) * (12 / q.den)) + X * N, ?_, ?_, ?_, ?_⟩
          · simp [h₁]
          · simp [h₂]
          · simp only [eval_add, eval_mul, eval_C, eval_X, one_mul, ← h₃]
            ring
          · rw [hn] at hv
            simp only [Int.cast_negSucc] at hv
            simp only [map_add, map_mul, aeval_X, I4ExactPolynomial.value,
              eq_natCast]
            push_cast at hv ⊢
            simp only [map_natCast, map_one]
            linear_combination y * h₄ - hv

/-- Packed form of a rational function whose denominator is tabulated. -/
def i4KronFraction (r : I4ExactRational) : Option I4Kron :=
  match i4KronFind r.denominator i4KronCofactors, i4KronNumerator r.numerator with
  | some c, some (a, b, m) =>
    some ⟨i4KronPack c * a, i4KronPack c * b, i4KronMass c * m, 1⟩
  | _, _ => none

private theorem kron_fraction {y : ℝ} (hy : 0 < y) {r : I4ExactRational} {c : I4Kron}
    (h : i4KronFraction r = some c) : c.Rep (i4KronPoly i4KronDen) y (r.value y) := by
  unfold i4KronFraction at h
  split at h
  · rename_i c' a b m hc hn
    rw [← Option.some.inj h]
    obtain ⟨P, N, h₁, h₂, h₃, h₄⟩ := kron_numerator y hn
    have hC := decide_eq_true_eq.mp (List.all_eq_true.mp kron_cofactors_check _ (kron_find hc))
    have hC' := congrArg (I4ExactPolynomial.value y) hC
    have hs : (c'.map fun n : ℕ => 12 * (n : ℚ)) =
        I4ExactPolynomial.scale 12 (c'.map (↑· : ℕ → ℚ)) := by
      simp [I4ExactPolynomial.scale]
    rw [i4_exact_poly_value_mul, hs, i4_exact_poly_value_scale, ← kron_poly_value,
      ← kron_poly_value] at hC'
    have hE := kron_den_ne hy
    have hD : I4ExactPolynomial.value y r.denominator ≠ 0 := by
      intro h0
      apply hE
      rw [← hC']
      simp only [h0, zero_mul]
    refine ⟨i4KronPoly c' * P, i4KronPoly c' * N, ?_, ?_, ?_, ?_⟩
    · simp [h₁, kron_poly_pack]
    · simp [h₂, kron_poly_pack]
    · simp only [eval_mul, ← mul_add, h₃, kron_poly_mass]
    · simp only [map_mul, pow_one, I4ExactRational.value]
      rw [← mul_sub, h₄, div_eq_div_iff hD hE, ← hC']
      push_cast
      ring
  · cases h

/-- Packed form of an integer constant. -/
def i4KronInteger : I4ExactRational → Option I4Kron
  | ⟨[q], [d]⟩ =>
    bif Nat.beq q.den 1 && (Nat.beq d.den 1 && decide (d.num = 1)) then
      match q.num with
      | .ofNat n => some ⟨n, 0, n, 0⟩
      | .negSucc n => some ⟨0, n + 1, n + 1, 0⟩
    else none
  | _ => none

private theorem kron_integer {y : ℝ} {r : I4ExactRational} {c : I4Kron}
    (h : i4KronInteger r = some c) : c.Rep (i4KronPoly i4KronDen) y (r.value y) := by
  unfold i4KronInteger at h
  split at h
  · rename_i q d
    cases hb : Nat.beq q.den 1 && (Nat.beq d.den 1 && decide (d.num = 1)) with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨h₁, h₂, h₃⟩ := hb
      have hd : d = 1 := Rat.ext h₃ (Nat.eq_of_beq_eq_true h₂)
      have hq : (q : ℝ) = (q.num : ℝ) := by
        rw [Rat.cast_def, Nat.eq_of_beq_eq_true h₁, Nat.cast_one, div_one]
      have hv : (⟨[q], [d]⟩ : I4ExactRational).value y = (q.num : ℝ) := by
        rw [hd, ← hq]
        simp [I4ExactRational.value, I4ExactPolynomial.value]
      rw [hv]
      dsimp only [Bool.cond_true] at h
      split at h
      · rename_i n hn
        rw [← Option.some.inj h, hn]
        exact ⟨C n, 0, by simp, by simp, by simp, by simp⟩
      · rename_i n hn
        rw [← Option.some.inj h, hn]
        refine ⟨0, C (n + 1), by simp, by simp, by simp, ?_⟩
        simp [Int.cast_negSucc]
  · cases h

/-- Packed form of a rational coefficient. -/
def i4KronLeaf (r : I4ExactRational) : Option I4Kron :=
  match i4KronInteger r with
  | some c => some c
  | none => i4KronFraction r

private theorem kron_leaf {y : ℝ} (hy : 0 < y) {r : I4ExactRational} {c : I4Kron}
    (h : i4KronLeaf r = some c) : c.Rep (i4KronPoly i4KronDen) y (r.value y) := by
  unfold i4KronLeaf at h
  split at h
  · rename_i c' hc
    rw [← Option.some.inj h]
    exact kron_integer hc
  · exact kron_fraction hy h

/-- Packed coefficients of sorted monomials. -/
abbrev I4KronTerms := List (List ℕ × I4Kron)

/-- Compare two keys. -/
def i4KronKeyEq : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: p, b :: q => Nat.beq a b && i4KronKeyEq p q
  | _, _ => false

/-- Lexicographic order of two keys. -/
def i4KronKeyLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: p, b :: q => bif Nat.beq a b then i4KronKeyLt p q else Nat.blt a b

private theorem kron_key_eq {p q : List ℕ} (h : i4KronKeyEq p q = true) : p = q := by
  induction p generalizing q with
  | nil => cases q with
    | nil => rfl
    | cons => exact Bool.noConfusion h
  | cons a p ih => cases q with
    | nil => exact Bool.noConfusion h
    | cons b q =>
      obtain ⟨h₁, h₂⟩ := (Bool.and_eq_true _ _).mp h
      rw [Nat.eq_of_beq_eq_true h₁, ih h₂]

/-- Insert an index in a sorted key. -/
def i4KronKeyInsert (i : ℕ) : List ℕ → List ℕ
  | [] => [i]
  | j :: u => bif Nat.ble i j then i :: j :: u else j :: i4KronKeyInsert i u

/-- Product of two sorted keys. -/
def i4KronKeyMul : List ℕ → List ℕ → List ℕ
  | [], v => v
  | i :: u, v => i4KronKeyInsert i (i4KronKeyMul u v)

private theorem kron_key_insert (g : ℕ → ℝ) (i : ℕ) (u : List ℕ) :
    ((i4KronKeyInsert i u).map g).prod = g i * (u.map g).prod := by
  induction u with
  | nil => simp [i4KronKeyInsert]
  | cons j u ih =>
    rw [i4KronKeyInsert]
    cases Nat.ble i j with
    | true => simp
    | false =>
      simp only [Bool.cond_false, List.map_cons, List.prod_cons, ih]
      ring

private theorem kron_key_mul (g : ℕ → ℝ) (u v : List ℕ) :
    ((i4KronKeyMul u v).map g).prod = (u.map g).prod * (v.map g).prod := by
  induction u with
  | nil => simp [i4KronKeyMul]
  | cons i u ih => rw [i4KronKeyMul, kron_key_insert, ih, List.map_cons, List.prod_cons, mul_assoc]

/-- Insert a term, adding coefficients of equal keys. -/
def i4KronInsert (k : List ℕ) (c : I4Kron) : I4KronTerms → I4KronTerms
  | [] => [(k, c)]
  | q :: u =>
    bif i4KronKeyEq k q.1 then (k, c.add i4KronDenPack i4KronDenMass q.2) :: u
    else bif i4KronKeyLt k q.1 then (k, c) :: q :: u
    else q :: i4KronInsert k c u

/-- Sum of two collections. -/
def i4KronAdd : I4KronTerms → I4KronTerms → I4KronTerms
  | [], v => v
  | q :: u, v => i4KronInsert q.1 q.2 (i4KronAdd u v)

/-- Negate all coefficients. -/
def i4KronNeg : I4KronTerms → I4KronTerms
  | [] => []
  | q :: u => (q.1, q.2.neg') :: i4KronNeg u

/-- Multiply by one term and add. -/
def i4KronMulTerm (k : List ℕ) (c : I4Kron) : I4KronTerms → I4KronTerms → I4KronTerms
  | [], w => w
  | q :: u, w => i4KronInsert (i4KronKeyMul k q.1) (c.mul q.2) (i4KronMulTerm k c u w)

/-- Product of two collections. -/
def i4KronMul : I4KronTerms → I4KronTerms → I4KronTerms
  | [], _ => []
  | q :: u, v => i4KronMulTerm q.1 q.2 v (i4KronMul u v)

/-- Power of a collection. -/
def i4KronPow (u : I4KronTerms) : ℕ → I4KronTerms
  | 0 => [([], ⟨1, 0, 1, 0⟩)]
  | 1 => u
  | n + 1 => i4KronMul (i4KronPow u n) u

/-- The collection represents the real number `r`. -/
def I4KronTermsRep (y : ℝ) (g : ℕ → ℝ) : I4KronTerms → ℝ → Prop
  | [], r => r = 0
  | q :: u, r => ∃ a b : ℝ, q.2.Rep (i4KronPoly i4KronDen) y a ∧ I4KronTermsRep y g u b ∧
      r = a * (q.1.map g).prod + b

section Sound

variable {y : ℝ} {g : ℕ → ℝ}

private theorem kron_insert (hy : 0 < y) {k : List ℕ} {c : I4Kron} {a : ℝ}
    (hc : c.Rep (i4KronPoly i4KronDen) y a) {u : I4KronTerms} {b : ℝ}
    (hu : I4KronTermsRep y g u b) :
    I4KronTermsRep y g (i4KronInsert k c u) (a * (k.map g).prod + b) := by
  induction u generalizing b with
  | nil => exact ⟨a, b, hc, hu, rfl⟩
  | cons q u ih =>
    rw [i4KronInsert]
    obtain ⟨a', b', h₁, h₂, rfl⟩ := hu
    cases h : i4KronKeyEq k q.1 with
    | true =>
      refine ⟨a + a', b', hc.add h₁ (kron_den_ne hy) (kron_poly_pack _) (kron_poly_mass _), h₂, ?_⟩
      rw [kron_key_eq h]
      ring
    | false =>
      cases i4KronKeyLt k q.1 with
      | true => exact ⟨a, _, hc, ⟨a', b', h₁, h₂, rfl⟩, rfl⟩
      | false => exact ⟨a', _, h₁, ih h₂, by ring⟩

private theorem kron_add (hy : 0 < y) {u v : I4KronTerms} {a b : ℝ}
    (hu : I4KronTermsRep y g u a) (hv : I4KronTermsRep y g v b) :
    I4KronTermsRep y g (i4KronAdd u v) (a + b) := by
  induction u generalizing a with
  | nil =>
    rw [show a = 0 from hu, zero_add]
    exact hv
  | cons q u ih =>
    obtain ⟨a', b', h₁, h₂, rfl⟩ := hu
    rw [add_assoc]
    exact kron_insert hy h₁ (ih h₂)

private theorem kron_neg {u : I4KronTerms} {a : ℝ} (hu : I4KronTermsRep y g u a) :
    I4KronTermsRep y g (i4KronNeg u) (-a) := by
  induction u generalizing a with
  | nil => exact neg_eq_zero.mpr hu
  | cons q u ih =>
    obtain ⟨a', b', h₁, h₂, rfl⟩ := hu
    exact ⟨-a', -b', h₁.neg, ih h₂, by ring⟩

private theorem kron_mul_term (hy : 0 < y) {k : List ℕ} {c : I4Kron} {a : ℝ}
    (hc : c.Rep (i4KronPoly i4KronDen) y a) {u w : I4KronTerms} {b d : ℝ}
    (hu : I4KronTermsRep y g u b) (hw : I4KronTermsRep y g w d) :
    I4KronTermsRep y g (i4KronMulTerm k c u w) (a * (k.map g).prod * b + d) := by
  induction u generalizing b with
  | nil =>
    rw [show b = 0 from hu, mul_zero, zero_add]
    exact hw
  | cons q u ih =>
    obtain ⟨a', b', h₁, h₂, rfl⟩ := hu
    have h := kron_insert hy (k := i4KronKeyMul k q.1) (hc.mul h₁) (ih h₂)
    rw [kron_key_mul] at h
    have e : a * (k.map g).prod * (a' * (q.1.map g).prod + b') + d =
        a * a' * ((k.map g).prod * (q.1.map g).prod) + (a * (k.map g).prod * b' + d) := by
      ring
    rw [e]
    exact h

private theorem kron_mul (hy : 0 < y) {u v : I4KronTerms} {a b : ℝ}
    (hu : I4KronTermsRep y g u a) (hv : I4KronTermsRep y g v b) :
    I4KronTermsRep y g (i4KronMul u v) (a * b) := by
  induction u generalizing a with
  | nil =>
    rw [show a = 0 from hu, zero_mul]
    exact rfl
  | cons q u ih =>
    obtain ⟨a', b', h₁, h₂, rfl⟩ := hu
    rw [add_mul]
    exact kron_mul_term hy h₁ hv (ih h₂)

private theorem kron_pow (hy : 0 < y) {u : I4KronTerms} {a : ℝ}
    (hu : I4KronTermsRep y g u a) (n : ℕ) :
    I4KronTermsRep y g (i4KronPow u n) (a ^ n) := by
  induction n using i4KronPow.induct with
  | case1 =>
    exact ⟨1, 0, ⟨1, 0, by simp, by simp, by simp, by simp⟩, rfl, by simp⟩
  | case2 => simpa [i4KronPow] using hu
  | case3 n hn ih =>
    rw [i4KronPow, pow_succ]
    · exact kron_mul hy ih hu
    · exact hn

end Sound

/-- Pack the resolved monomials of a primitive factor. -/
def i4KronMonomials : List I4ExactMonomial → Option I4KronTerms
  | [] => some []
  | q :: u =>
    match i4KronLeaf q.1, i4KronMonomials u with
    | some c, some v => some (i4KronInsert (i4KronKeyMul q.2 []) c v)
    | _, _ => none

private theorem kron_monomials {y : ℝ} (hy : 0 < y) (g : ℕ → ℝ) {u : List I4ExactMonomial}
    {v : I4KronTerms} (h : i4KronMonomials u = some v) :
    I4KronTermsRep y g v (i4ExactMonomialValue y g u) := by
  induction u generalizing v with
  | nil =>
    rw [← Option.some.inj h]
    exact rfl
  | cons q u ih =>
    unfold i4KronMonomials at h
    split at h
    · rename_i c w hc hw
      rw [← Option.some.inj h]
      have H := kron_insert hy (k := i4KronKeyMul q.2 []) (kron_leaf hy hc) (ih hw)
      rw [kron_key_mul, List.map_nil, List.prod_nil, mul_one] at H
      exact H
    · cases h

/-- Collected normal form of a finite expression. -/
def i4KronNormal : I4ExactFiniteValue → Option I4KronTerms
  | .rational r => i4KronMonomials [(r, [])]
  | .add A B =>
    match i4KronNormal A, i4KronNormal B with
    | some u, some v => some (i4KronAdd u v)
    | _, _ => none
  | .sub A B =>
    match i4KronNormal A, i4KronNormal B with
    | some u, some v => some (i4KronAdd (i4KronNeg v) u)
    | _, _ => none
  | .mul A B =>
    match i4KronNormal A, i4KronNormal B with
    | some u, some v => some (i4KronMul u v)
    | _, _ => none
  | .pow A n => (i4KronNormal A).map fun u => i4KronPow u n
  | A => (i4ExactP1FastResolve A).bind i4KronMonomials

theorem i4_kron_normal_sound {y : ℝ} (hy : 0 < y) {A : I4ExactFiniteValue} {u : I4KronTerms}
    (h : i4KronNormal A = some u) :
    I4KronTermsRep y (i4ExactP1Factor y) u (A.value y) := by
  induction A generalizing u with
  | rational r =>
    have H := kron_monomials hy (i4ExactP1Factor y) h
    simpa [i4ExactMonomialValue, I4ExactFiniteValue.value] using H
  | piSquared | zetaThree | logarithm | dilogarithm | trilogarithm =>
    obtain ⟨P, hP, h⟩ := Option.bind_eq_some_iff.mp h
    rw [i4_exact_p1_fast_resolve_sound hy _ P hP]
    exact kron_monomials hy _ h
  | add A B ihA ihB =>
    rw [i4KronNormal] at h
    split at h
    · rename_i hA hB
      rw [← Option.some.inj h]
      exact kron_add hy (ihA hA) (ihB hB)
    · cases h
  | sub A B ihA ihB =>
    rw [i4KronNormal] at h
    split at h
    · rename_i hA hB
      rw [← Option.some.inj h]
      have H := kron_add hy (kron_neg (ihB hB)) (ihA hA)
      rw [neg_add_eq_sub] at H
      exact H
    · cases h
  | mul A B ihA ihB =>
    rw [i4KronNormal] at h
    split at h
    · rename_i hA hB
      rw [← Option.some.inj h]
      exact kron_mul hy (ihA hA) (ihB hB)
    · cases h
  | pow A n ih =>
    obtain ⟨v, hv, h⟩ := Option.map_eq_some_iff.mp h
    rw [← h]
    exact kron_pow hy (ih hv) n

/-- Every coefficient of the collection is zero. -/
def i4KronAllZero : I4KronTerms → Bool
  | [] => true
  | q :: u => q.2.isZero && i4KronAllZero u

private theorem kron_all_zero {y : ℝ} {g : ℕ → ℝ} {u : I4KronTerms} {a : ℝ}
    (hu : I4KronTermsRep y g u a) (h : i4KronAllZero u = true) : a = 0 := by
  induction u generalizing a with
  | nil => exact hu
  | cons q u ih =>
    obtain ⟨h₁, h₂⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨a', b', k₁, k₂, rfl⟩ := hu
    rw [k₁.eq_zero h₁, ih k₂ h₂, zero_mul, zero_add]

/-- Test two finite expressions for equality on the positive half-line. -/
def i4KronEqual (A B : I4ExactFiniteValue) : Bool :=
  match i4KronNormal (.sub A B) with
  | some u => i4KronAllZero u
  | none => false

theorem i4_kron_equal_sound {y : ℝ} (hy : 0 < y) {A B : I4ExactFiniteValue}
    (h : i4KronEqual A B = true) : A.value y = B.value y := by
  unfold i4KronEqual at h
  split at h
  · rename_i u hu
    exact sub_eq_zero.mp (kron_all_zero (i4_kron_normal_sound hy hu) h)
  · exact Bool.noConfusion h

end QED.ThreeLoopE

end
