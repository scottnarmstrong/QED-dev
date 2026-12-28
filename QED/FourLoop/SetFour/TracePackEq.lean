/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TracePack
public import QED.FourLoop.SetFour.TraceRead

/-!
# Packed values determine a polynomial

`packHom M κ w` sends the variables of a polynomial to keys and powers of two. For `M = 2 ^ N - 1`
with odd `N` this loses nothing, if the exponents and the coefficients are small.

* `coeff_packHom`: the coefficients of a packed value;
* `eq_zero_of_packHom`: a polynomial with the packed value zero is zero;
* `eq_of_packHom`: two polynomials with the same packed value are equal;
* `isUnit_three`: the factor `3 ^ e` of the program is a unit;
* `sum_pos_inj`: digits in base `16` at different places are determined by their sum;
* `eq_of_fields`: **the same for three packed variables**, where all others are digits of the key.
-/

@[expose] public section

open Finset MvPolynomial

namespace QED.FourLoop.TraceModel

variable {σ : Type*} {κ w v : σ → ℕ} {B n N : ℕ}

/-- The coefficients of the packed value of a polynomial. -/
theorem coeff_packHom (M : ℕ) (p : MvPolynomial σ ℤ) (k : ℕ) :
    (packHom M κ w p).coeff k = ∑ m ∈ p.support with (m.sum fun i e => e * κ i) = k,
      ((p.coeff m : ℤ) : ZMod M) * 2 ^ m.sum fun i e => e * w i := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, sum_filter]
  refine sum_congr rfl fun m _ => ?_
  rw [packHom_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- **A polynomial with the packed value zero is zero.** The packed variables have the widths
`B * v i`. The pair of the key and of the place separates the monomials, and the places are below
`n`. -/
theorem eq_zero_of_packHom {p : MvPolynomial σ ℤ} (hw : ∀ i, w i = B * v i)
    (hi : ∀ m m' : σ →₀ ℕ, p.coeff m ≠ 0 → p.coeff m' ≠ 0 →
      (m.sum fun i e => e * κ i) = (m'.sum fun i e => e * κ i) →
        (m.sum fun i e => e * v i) = (m'.sum fun i e => e * v i) → m = m')
    (hn : ∀ m, p.coeff m ≠ 0 → (m.sum fun i e => e * v i) < n)
    (hc : ∀ m, |p.coeff m| < 2 ^ B) (hN : B * n < N) (ho : Odd N)
    (h : packHom (2 ^ N - 1) κ w p = 0) : p = 0 := by
  classical
  ext m
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra hm
  have h1 := coeff_packHom (κ := κ) (w := w) (2 ^ N - 1) p (m.sum fun i e => e * κ i)
  rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  refine hm (TracePack.eq_zero_of_digits (B := B) (n := n) (N := N) (e := 0)
    {m' ∈ p.support | (m'.sum fun i e => e * κ i) = m.sum fun i e => e * κ i}
    (fun m => p.coeff m) (fun m => m.sum fun i e => e * v i) ?_ ?_ (fun x _ => hc x) hN ho ?_ m
    (mem_filter.2 ⟨mem_support_iff.2 hm, rfl⟩))
  · intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := mem_filter.1 (mem_coe.1 hx)
    obtain ⟨hy1, hy2⟩ := mem_filter.1 (mem_coe.1 hy)
    exact hi x y (mem_support_iff.1 hx1) (mem_support_iff.1 hy1) (hx2.trans hy2.symm) hxy
  · exact fun x hx => hn x (mem_support_iff.1 (mem_filter.1 hx).1)
  · have e : (((2 ^ N - 1 : ℕ) : ℕ) : ℤ) = 2 ^ N - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow]
      push_cast
      rfl
    rw [pow_zero, one_mul, ← e, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    refine Eq.trans (sum_congr rfl fun m _ => ?_) h1.symm
    refine congrArg (((p.coeff m : ℤ) : ZMod (2 ^ N - 1)) * ·)
      (congrArg (fun k : ℕ => (2 : ZMod (2 ^ N - 1)) ^ k) ?_)
    rw [Finsupp.sum, Finsupp.sum, mul_sum]
    exact sum_congr rfl fun i _ => by rw [hw]; ring

/-- **Two polynomials with the same packed value are equal.** The exponents of both are in the set
`S`, on which the keys and the places separate, and their coefficients are in the fields. -/
theorem eq_of_packHom {p q : MvPolynomial σ ℤ} {S : Set (σ →₀ ℕ)} {c c' : ℤ}
    (hw : ∀ i, w i = B * v i)
    (hi : ∀ m ∈ S, ∀ m' ∈ S, (m.sum fun i e => e * κ i) = (m'.sum fun i e => e * κ i) →
      (m.sum fun i e => e * v i) = (m'.sum fun i e => e * v i) → m = m')
    (hn : ∀ m ∈ S, (m.sum fun i e => e * v i) < n)
    (hp : ∀ m, p.coeff m ≠ 0 → m ∈ S) (hq : ∀ m, q.coeff m ≠ 0 → m ∈ S)
    (hc : ∀ m, |p.coeff m| < c) (hc' : ∀ m, |q.coeff m| ≤ c') (hB : c + c' ≤ 2 ^ B)
    (hN : B * n < N) (ho : Odd N)
    (h : packHom (2 ^ N - 1) κ w p = packHom (2 ^ N - 1) κ w q) : p = q := by
  have h1 (m : σ →₀ ℕ) (hm : (p - q).coeff m ≠ 0) : m ∈ S := by
    by_cases h2 : p.coeff m = 0
    · exact hq m fun h3 => hm (by rw [coeff_sub, h2, h3, sub_zero])
    · exact hp m h2
  refine sub_eq_zero.1 (eq_zero_of_packHom hw (fun m m' h2 h3 => hi m (h1 m h2) m' (h1 m' h3))
    (fun m hm => hn m (h1 m hm)) (fun m => ?_) hN ho (by rw [map_sub, h, sub_self]))
  rw [coeff_sub]
  have h2 := abs_sub (p.coeff m) (q.coeff m)
  have h3 := hc m
  have h4 := hc' m
  linarith

/-- The factor `3 ^ e` of the program is a unit. -/
theorem isUnit_three (ho : Odd N) (e : ℕ) : IsUnit ((3 : ZMod (2 ^ N - 1)) ^ e) := by
  refine IsUnit.pow e ?_
  have h := (ZMod.isUnit_iff_coprime 3 (2 ^ N - 1)).2 ?_
  · exact_mod_cast h
  · have h1 := TracePack.isCoprime_three ho 1
    rw [Nat.coprime_comm, ← Nat.isCoprime_iff_coprime, Nat.cast_sub Nat.one_le_two_pow]
    simpa using h1

/-! ### Digits in the key and three packed variables -/

/-- **Digits in base `16` at different places are determined by their sum.** -/
theorem sum_pos_inj {K : Finset σ} {pos : σ → ℕ} (hpos : Set.InjOn pos K) {f f' : σ → ℕ}
    (hf : ∀ i ∈ K, f i < 16) (hf' : ∀ i ∈ K, f' i < 16)
    (h : ∑ i ∈ K, f i * 16 ^ pos i = ∑ i ∈ K, f' i * 16 ^ pos i) : ∀ i ∈ K, f i = f' i := by
  classical
  let c : ℕ → ℤ := fun p => ∑ i ∈ K with pos i = p, ((f i : ℤ) - f' i)
  have hc (i : σ) (hi : i ∈ K) : c (pos i) = (f i : ℤ) - f' i :=
    sum_eq_single_of_mem i (mem_filter.2 ⟨hi, rfl⟩) fun j hj hne =>
      absurd (hpos (mem_filter.1 hj).1 hi (mem_filter.1 hj).2) hne
  have hb (p : ℕ) : |c p| < 2 ^ 4 := by
    by_cases hp : ∃ i ∈ K, pos i = p
    · obtain ⟨i, hi, rfl⟩ := hp
      have h1 := hf i hi
      have h2 := hf' i hi
      rw [hc i hi, abs_lt]
      constructor <;> norm_num <;> omega
    · have h1 : c p = 0 := sum_eq_zero fun i hi =>
        absurd ⟨i, (mem_filter.1 hi).1, (mem_filter.1 hi).2⟩ hp
      rw [h1]
      norm_num
  have h1 : ∑ p ∈ range (K.sup pos + 1), c p * 2 ^ (4 * p) = 0 := by
    have h2 : ∑ p ∈ range (K.sup pos + 1), c p * 2 ^ (4 * p) =
        ∑ i ∈ K, ((f i : ℤ) - f' i) * 16 ^ pos i := by
      rw [← sum_fiberwise_of_maps_to (s := K) (t := range (K.sup pos + 1)) (g := pos)
        fun i hi => mem_range.2 (Nat.lt_succ_of_le (le_sup hi))]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [(mem_filter.1 hi).2, pow_mul]
      norm_num
    rw [h2]
    simp only [sub_mul, sum_sub_distrib]
    rw [sub_eq_zero]
    exact_mod_cast h
  intro i hi
  have h3 := TracePack.digits_eq_zero 4 c hb _ h1 (pos i)
    (Nat.lt_succ_of_le (le_sup hi))
  rw [hc i hi] at h3
  omega

/-- **Two polynomials with the same packed value are equal**, for the layout of the trace program.
The variables in `K` are digits of the key at the places `pos`. The variables `i₀`, `i₁`, `i₂` are
packed in this order, with less than `n₀`, `n₁`, `n₂` powers, in fields of `B` bits. -/
theorem eq_of_fields [DecidableEq σ] [Fintype σ] {p q : MvPolynomial σ ℤ} {K : Finset σ}
    {pos : σ → ℕ} {i₀ i₁ i₂ : σ} {n₀ n₁ n₂ : ℕ} {c c' : ℤ} (hpos : Set.InjOn pos K)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (hK : Kᶜ = {i₀, i₁, i₂})
    (hκ : ∀ i, κ i = if i ∈ K then 16 ^ pos i else 0) (hw : ∀ i ∈ K, w i = 0) (hw0 : w i₀ = B)
    (hw1 : w i₁ = B * n₀) (hw2 : w i₂ = B * (n₀ * n₁))
    (hp : ∀ m, p.coeff m ≠ 0 → (∀ i ∈ K, m i < 16) ∧ m i₀ < n₀ ∧ m i₁ < n₁ ∧ m i₂ < n₂)
    (hq : ∀ m, q.coeff m ≠ 0 → (∀ i ∈ K, m i < 16) ∧ m i₀ < n₀ ∧ m i₁ < n₁ ∧ m i₂ < n₂)
    (hc : ∀ m, |p.coeff m| < c) (hc' : ∀ m, |q.coeff m| ≤ c') (hB : c + c' ≤ 2 ^ B)
    (hN : B * (n₀ * n₁ * n₂) < N) (ho : Odd N)
    (h : packHom (2 ^ N - 1) κ w p = packHom (2 ^ N - 1) κ w q) : p = q := by
  let v : σ → ℕ := fun i => if i = i₀ then 1 else if i = i₁ then n₀ else if i = i₂ then n₀ * n₁
    else 0
  have hv0 : v i₀ = 1 := ite_eq_left rfl
  have hv1 : v i₁ = n₀ := by simp only [v, ite_eq_right h01.symm, ite_true]
  have hv2 : v i₂ = n₀ * n₁ := by
    simp only [v, ite_eq_right h02.symm, ite_eq_right h12.symm, ite_true]
  have hmem (i : σ) : i ∈ K ∨ i = i₀ ∨ i = i₁ ∨ i = i₂ := by
    by_cases hi : i ∈ K
    · exact .inl hi
    · have h1 := mem_compl.2 hi
      rw [hK] at h1
      simpa using Or.inr (a := i ∈ K) h1
  have hnot (i : σ) (hi : i ∈ ({i₀, i₁, i₂} : Finset σ)) : i ∉ K := mem_compl.1 (hK ▸ hi)
  have hvK (i : σ) (hi : i ∈ K) : v i = 0 := by
    have h0 : i ≠ i₀ := fun h => hnot i₀ (by simp) (h ▸ hi)
    have h1 : i ≠ i₁ := fun h => hnot i₁ (by simp) (h ▸ hi)
    have h2 : i ≠ i₂ := fun h => hnot i₂ (by simp) (h ▸ hi)
    simp only [v, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
  have hval (m : σ →₀ ℕ) : (m.sum fun i e => e * v i) = m i₀ + n₀ * (m i₁ + n₁ * m i₂) := by
    rw [Finsupp.sum_fintype m (fun i e => e * v i) (fun i => Nat.zero_mul _), ← sum_add_sum_compl K,
      sum_eq_zero (fun i hi => by rw [hvK i hi, mul_zero]), zero_add, hK,
      sum_insert (by simp [h01, h02]), sum_insert (by simp [h12]), sum_singleton, hv0, hv1, hv2]
    ring
  have hkey (m : σ →₀ ℕ) : (m.sum fun i e => e * κ i) = ∑ i ∈ K, m i * 16 ^ pos i := by
    rw [Finsupp.sum_fintype m (fun i e => e * κ i) (fun i => Nat.zero_mul _), ← sum_add_sum_compl K,
      sum_eq_zero (s := Kᶜ) (fun i hi => by
        rw [hκ, ite_eq_right (mem_compl.1 hi), mul_zero]), add_zero]
    exact sum_congr rfl fun i hi => by rw [hκ, ite_eq_left hi]
  refine eq_of_packHom (v := v) (n := n₀ * n₁ * n₂)
    (S := {m | (∀ i ∈ K, m i < 16) ∧ m i₀ < n₀ ∧ m i₁ < n₁ ∧ m i₂ < n₂}) (fun i => ?_) ?_ ?_
    hp hq hc hc' hB hN ho h
  · rcases hmem i with hi | rfl | rfl | rfl
    · rw [hw i hi, hvK i hi, mul_zero]
    · rw [hw0, hv0, mul_one]
    · rw [hw1, hv1]
    · rw [hw2, hv2]
  · rintro m ⟨a, a0, a1, a2⟩ m' ⟨b, b0, b1, b2⟩ h1 h2
    rw [hkey, hkey] at h1
    rw [hval, hval] at h2
    have h3 := sum_pos_inj hpos a b h1
    have h4 : m i₀ = m' i₀ := by
      have h5 := congrArg (· % n₀) h2
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a0, Nat.mod_eq_of_lt b0] using h5
    have h5 : m i₁ + n₁ * m i₂ = m' i₁ + n₁ * m' i₂ := by
      rw [h4] at h2
      exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt a0) (Nat.add_left_cancel h2)
    have h6 : m i₁ = m' i₁ := by
      have h7 := congrArg (· % n₁) h5
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt b1] using h7
    have h7 : m i₂ = m' i₂ := by
      rw [h6] at h5
      exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt a1) (Nat.add_left_cancel h5)
    ext i
    rcases hmem i with hi | rfl | rfl | rfl
    exacts [h3 i hi, h4, h6, h7]
  · rintro m ⟨_, a0, a1, a2⟩
    rw [hval]
    calc m i₀ + n₀ * (m i₁ + n₁ * m i₂) < n₀ * (m i₁ + n₁ * m i₂ + 1) := by
          rw [mul_add_one]; omega
      _ ≤ n₀ * (n₁ * n₂) := by
          refine Nat.mul_le_mul_left _ ?_
          calc m i₁ + n₁ * m i₂ + 1 ≤ n₁ * (m i₂ + 1) := by rw [mul_add_one]; omega
            _ ≤ n₁ * n₂ := Nat.mul_le_mul_left _ a2
      _ = n₀ * n₁ * n₂ := (mul_assoc _ _ _).symm

end QED.FourLoop.TraceModel

end
