/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceMatrix
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Coefficients and degrees of the trace of a word

The trace of a word of `n` letters is a sum of at most `(n - 1)!!` products of scalar products,
times `4`. Hence every size of the ring that respects sums and products has an explicit bound on
the traces.

* `IsSize`: such a size `N`, with values in the real numbers;
* `size_wordTrace`: **the bound of the trace of a word with propagators** with `n` factors is
  `4 * (n - 1)!!` times the product of the sizes of the factors;
* `coefSum`: the sum of the absolute values of the coefficients of a polynomial is a size, so
  `coefSum_wordTrace` bounds all coefficients of a trace;
* `IsDegree`, `degree_wordTrace`: **twice the degree of a trace is at most the sum of the degrees
  of the factors**, where the degree of the scalar product of `v` and `w` is at most half the sum
  of the degrees of `v` and `w`.
-/

@[expose] public section

open Finset
open scoped Nat

namespace QED.DimReg.FormalTrace

variable {V R : Type*} [CommRing R]

/-! ### Sizes -/

/-- A size of the elements of a ring that respects differences and products. -/
structure IsSize (N : R → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ N x
  zero : N 0 = 0
  one : N 1 ≤ 1
  sub : ∀ x y, N (x - y) ≤ N x + N y
  mul : ∀ x y, N (x * y) ≤ N x * N y

namespace IsSize

variable {N : R → ℝ} (h : IsSize N)

include h

theorem neg (x : R) : N (-x) ≤ N x := by
  have := h.sub 0 x
  rwa [zero_sub, h.zero, zero_add] at this

theorem add (x y : R) : N (x + y) ≤ N x + N y := by
  have := h.sub x (-y)
  rw [sub_neg_eq_add] at this
  linarith [h.neg y]

theorem four : N 4 ≤ 4 := by
  have h1 := h.add 1 1
  have h2 := h.add (1 + 1) (1 + 1)
  have h3 := h.one
  rw [show (4 : R) = 1 + 1 + (1 + 1) by norm_num]
  linarith

theorem con_le {α : Type*} {F : α → List α → R} {l : List α} {K : ℝ}
    (hF : ∀ z m, (z :: m).Perm l → N (F z m) ≤ K) : N (con F l) ≤ l.length * K := by
  induction l generalizing F with
  | nil => simp [con, h.zero]
  | cons z l ih =>
    have h1 := hF z l (.refl _)
    have h2 := ih fun y m hm => hF y (z :: m) ((List.Perm.swap z y m).trans (hm.cons z))
    rw [con, List.length_cons]
    push_cast
    linarith [h.sub (F z l) (con (fun y m => F y (z :: m)) l)]

end IsSize

/-! ### Words of letters -/

/-- The size of a letter: `r v` for a vector, `ρ` for an index. -/
def sizeL (ρ : ℝ) (r : V → ℝ) : Letter V → ℝ
  | .vec v => r v
  | .idx _ => ρ

/-- The product of the sizes of the letters. -/
def weightL (ρ : ℝ) (r : V → ℝ) (l : List (Letter V)) : ℝ := (l.map (sizeL ρ r)).prod

section Weight

variable {ρ : ℝ} {r : V → ℝ}

theorem weightL_cons (z : Letter V) (l : List (Letter V)) :
    weightL ρ r (z :: l) = sizeL ρ r z * weightL ρ r l := by
  rw [weightL, List.map_cons, List.prod_cons, weightL]

theorem weightL_nonneg (hρ : 1 ≤ ρ) (hr : ∀ v, 0 ≤ r v) (l : List (Letter V)) :
    0 ≤ weightL ρ r l := by
  refine List.prod_nonneg fun x hx => ?_
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  rcases z with v | q
  · exact hr v
  · exact zero_le_one.trans hρ

/-- A vector in the place of an index that occurs `count q l` times. -/
theorem weightL_put {q : ℕ} (v : V) (l : List (Letter V)) :
    ρ ^ count q l * weightL ρ r (l.map (Letter.put q (.vec v))) =
      r v ^ count q l * weightL ρ r l := by
  induction l with
  | nil => simp [weightL]
  | cons z l ih =>
    rcases z with w | s
    · rw [List.map_cons, weightL_cons, weightL_cons, count_vec]
      change _ * (r w * _) = _ * (r w * _)
      linear_combination r w * ih
    · rw [List.map_cons, weightL_cons, weightL_cons, count_idx]
      by_cases hs : s = q
      · simp only [Letter.put, hs, ite_true, sizeL, pow_succ]
        linear_combination ρ * r v * ih
      · simp only [Letter.put, hs, ite_false, sizeL, add_zero]
        linear_combination ρ * ih

theorem weightL_put_idx (q s : ℕ) (l : List (Letter V)) :
    weightL ρ r (l.map (Letter.put q (.idx s))) = weightL ρ r l := by
  unfold weightL
  rw [List.map_map]
  refine congrArg _ (List.map_congr_left fun z _ => ?_)
  rcases z with v | t
  · rfl
  · by_cases h : t = q <;> simp [Letter.put, h, sizeL]

end Weight

/-- The product over the odd numbers below `n`. -/
theorem doubleFactorial_mono : Monotone fun n : ℕ => n‼ := by
  have key (n : ℕ) : n‼ ≤ (n + 1)‼ ∧ (n + 1)‼ ≤ (n + 2)‼ := by
    induction n with
    | zero => decide
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [Nat.doubleFactorial_add_two, Nat.doubleFactorial_add_two (n + 1)]
      exact Nat.mul_le_mul (by omega) ih.1
  exact monotone_nat_of_le_succ fun n => (key n).1

section Bound

variable {N : R → ℝ} (h : IsSize N) {ρ : ℝ} {D m : R} {B : V → V → R} {r p : V → ℝ}

include h

/-- The size of a pairing times the size of the remaining word. -/
theorem size_pairing (hρ : 1 ≤ ρ) (hd : N D ≤ ρ ^ 2) (hB : ∀ v w, N (B v w) ≤ r v * r w)
    (hr : ∀ v, 0 ≤ r v) {a z : Letter V} {l : List (Letter V)} (hq : Paired (a :: z :: l)) :
    N (pairing D B a z) * weightL ρ r (joined a z l) ≤ weightL ρ r (a :: z :: l) := by
  have h0 : 0 < ρ := zero_lt_one.trans_le hρ
  have w0 := weightL_nonneg hρ hr l
  have key (v : V) (q : ℕ) (c : count q l = 1) :
      weightL ρ r (l.map (Letter.put q (.vec v))) ≤ r v * (ρ * weightL ρ r l) := by
    have e := weightL_put (ρ := ρ) (r := r) (q := q) v l
    rw [c, pow_one, pow_one] at e
    have e1 := weightL_nonneg hρ hr (l.map (Letter.put q (.vec v)))
    have e2 := mul_nonneg (hr v) w0
    nlinarith
  rw [weightL_cons, weightL_cons]
  rcases a with v | q <;> rcases z with w | s
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hB v w) w0
  · have c : count s l = 1 := (paired_vec.1 hq).count_one
    exact (mul_le_of_le_one_left (weightL_nonneg hρ hr _) h.one).trans (key v s c)
  · have c : count q l = 1 := (paired_vec.1 (hq.perm (List.Perm.swap _ _ _))).count_one
    refine (mul_le_of_le_one_left (weightL_nonneg hρ hr _) h.one).trans ((key w q c).trans_eq ?_)
    simp only [sizeL]
    ring
  · rw [joined, weightL_put_idx, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ w0
    rw [pairing]
    split_ifs
    · exact hd.trans_eq (pow_two ρ)
    · exact h.one.trans (one_le_mul_of_one_le_of_one_le hρ hρ)

/-- **The size of the trace of a word** of `n` letters is at most `4 * (n - 1)!!` times the product
of the sizes of the letters. -/
theorem size_letterTrace (hρ : 1 ≤ ρ) (hd : N D ≤ ρ ^ 2) (hB : ∀ v w, N (B v w) ≤ r v * r w)
    (hr : ∀ v, 0 ≤ r v) (l : List (Letter V)) (hl : Paired l) :
    N (letterTrace D B l) ≤ 4 * ((l.length - 1)‼ : ℕ) * weightL ρ r l := by
  induction l using word_induction with
  | h0 => simpa [letterTrace_nil, weightL] using h.four
  | h a l ih =>
    have hw := weightL_nonneg hρ hr (a :: l)
    rw [letterTrace_cons]
    refine (h.neg _).trans ((h.con_le (K := 4 * ((l.length - 2)‼ : ℕ) * weightL ρ r (a :: l))
      fun z m hm => ?_).trans ?_)
    · have hq : Paired (a :: z :: m) := hl.perm (hm.symm.cons a)
      have hlen := hm.length_eq
      rw [List.length_cons] at hlen
      have h1 := ih (joined a z m) (by rw [length_joined]; omega) hq.joined
      rw [length_joined, show m.length - 1 = l.length - 2 by omega] at h1
      have hw' : weightL ρ r (a :: l) = weightL ρ r (a :: z :: m) :=
        ((hm.symm.cons a).map _).prod_eq
      rw [hw']
      calc _ ≤ N (pairing D B a z) * N (letterTrace D B (joined a z m)) := h.mul _ _
        _ ≤ N (pairing D B a z) * (4 * ((l.length - 2)‼ : ℕ) * weightL ρ r (joined a z m)) :=
          mul_le_mul_of_nonneg_left h1 (h.nonneg _)
        _ = 4 * ((l.length - 2)‼ : ℕ) *
            (N (pairing D B a z) * weightL ρ r (joined a z m)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (size_pairing h hρ hd hB hr hq) (by positivity)
    · refine le_trans (le_of_eq (show _ = 4 * ((l.length * (l.length - 2)‼ : ℕ) : ℝ) *
        weightL ρ r (a :: l) by push_cast; ring)) ?_
      · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_)
          (by norm_num)) hw
        rw [List.length_cons, Nat.add_sub_cancel]
        rcases l.length with _ | _ | n
        · simp
        · simp
        · rw [Nat.doubleFactorial_add_two, show n + 1 + 1 - 2 = n by omega]

/-- The size of a factor of a word: `p v` for the numerator of a propagator. -/
def sizeP (ρ : ℝ) (r p : V → ℝ) : Factor V → ℝ
  | .site z => sizeL ρ r z
  | .prop v => p v

omit h in
theorem sizeP_nonneg (hρ : 1 ≤ ρ) (hr : ∀ v, 0 ≤ r v) (hp : ∀ v, 0 ≤ p v) (z : Factor V) :
    0 ≤ sizeP ρ r p z := by
  rcases z with (v | q) | v
  · exact hr v
  · exact zero_le_one.trans hρ
  · exact hp v

theorem size_ev (hρ : 1 ≤ ρ) (hr : ∀ v, 0 ≤ r v) (hp : ∀ v, N m + r v ≤ p v) :
    ∀ (w : List (Factor V)) {f : List (Letter V) → R} {K : ℝ}, 0 ≤ K →
      (∀ l, l.length ≤ w.length → (∀ q, count q l = countF q w) →
        N (f l) ≤ K * weightL ρ r l) → N (ev f m w) ≤ K * (w.map (sizeP ρ r p)).prod
  | [], f, K, _, h1 => by
    rw [ev_nil]
    simpa [weightL] using h1 [] le_rfl fun q => rfl
  | .site z :: w, f, K, hK, h1 => by
    rw [ev_site, List.map_cons, List.prod_cons, ← mul_assoc]
    have hz : 0 ≤ sizeL ρ r z :=
      sizeP_nonneg hρ hr (fun v => (add_nonneg (h.nonneg m) (hr v)).trans (hp v)) (.site z)
    refine size_ev hρ hr hp w (mul_nonneg hK hz) fun l hl hc => ?_
    rw [mul_assoc, show sizeP ρ r p (.site z) = sizeL ρ r z from rfl, ← weightL_cons]
    refine h1 (z :: l) (by simpa using hl) fun q => ?_
    rcases z with v | s
    · simpa [count, countF] using hc q
    · have := hc q
      simp only [count, countF, List.countP_cons] at this ⊢
      rw [this]
  | .prop v :: w, f, K, hK, h1 => by
    rw [ev_prop, List.map_cons, List.prod_cons, ← mul_assoc]
    have hv : 0 ≤ p v := (add_nonneg (h.nonneg m) (hr v)).trans (hp v)
    refine size_ev hρ hr hp w (mul_nonneg hK hv) fun l hl hc => ?_
    have h2 := h1 l (hl.trans (by simp)) fun q => by simpa [countF] using hc q
    have h3 := h1 (.vec v :: l) (by simpa using hl) fun q => by simpa [count, countF] using hc q
    rw [weightL_cons] at h3
    have h4 := mul_nonneg hK (weightL_nonneg hρ hr l)
    calc _ ≤ N m * N (f l) + N (f (.vec v :: l)) :=
          (h.sub _ _).trans (add_le_add_left (h.mul _ _) _)
      _ ≤ N m * (K * weightL ρ r l) + K * (r v * weightL ρ r l) :=
          add_le_add (mul_le_mul_of_nonneg_left h2 (h.nonneg _)) h3
      _ = (N m + r v) * (K * weightL ρ r l) := by ring
      _ ≤ p v * (K * weightL ρ r l) := mul_le_mul_of_nonneg_right (hp v) h4
      _ = K * p v * weightL ρ r l := by ring

/-- **The size of the trace of a word with propagators** with `n` factors is at most
`4 * (n - 1)!!` times the product of the sizes of the factors. The size of a propagator is at least
the size of the mass plus the size of the momentum. -/
theorem size_wordTrace (hρ : 1 ≤ ρ) (hd : N D ≤ ρ ^ 2) (hB : ∀ v w, N (B v w) ≤ r v * r w)
    (hr : ∀ v, 0 ≤ r v) (hp : ∀ v, N m + r v ≤ p v) (w : List (Factor V))
    (hw : ∀ q, countF q w = 0 ∨ countF q w = 2) :
    N (wordTrace D B m w) ≤ 4 * ((w.length - 1)‼ : ℕ) * (w.map (sizeP ρ r p)).prod := by
  rw [wordTrace_eq_ev]
  refine size_ev h hρ hr hp w (by positivity) fun l hl hc => ?_
  refine (size_letterTrace h hρ hd hB hr l fun q => hc q ▸ hw q).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (doubleFactorial_mono (by omega))) (by norm_num)) (weightL_nonneg hρ hr l))

end Bound

/-! ### Coefficients -/

section Coefficients

variable {σ : Type*}

/-- The sum of the absolute values of the coefficients. -/
noncomputable def coefSum (P : MvPolynomial σ ℤ) : ℝ := ∑ m ∈ P.support, |(P.coeff m : ℝ)|

theorem coefSum_eq {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
    coefSum P = ∑ m ∈ s, |(P.coeff m : ℝ)| :=
  sum_subset hs fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm]

/-- Every coefficient is at most the sum. -/
theorem abs_coeff_le (P : MvPolynomial σ ℤ) (m : σ →₀ ℕ) : |(P.coeff m : ℝ)| ≤ coefSum P := by
  classical
  rw [coefSum_eq (subset_insert m P.support)]
  exact single_le_sum (f := fun m => |(P.coeff m : ℝ)|) (fun _ _ => abs_nonneg _)
    (mem_insert_self m _)

theorem coefSum_monomial (m : σ →₀ ℕ) (c : ℤ) :
    coefSum (MvPolynomial.monomial m c) = |(c : ℝ)| := by
  classical
  rw [coefSum_eq (MvPolynomial.support_monomial_subset), sum_singleton,
    MvPolynomial.coeff_monomial, ite_eq_left rfl]

theorem isSize_coefSum : IsSize (coefSum (σ := σ)) := by
  classical
  have h0 (P : MvPolynomial σ ℤ) : 0 ≤ coefSum P := sum_nonneg fun _ _ => abs_nonneg _
  have hz : coefSum (0 : MvPolynomial σ ℤ) = 0 := by simp [coefSum]
  have hs (P Q : MvPolynomial σ ℤ) : coefSum (P - Q) ≤ coefSum P + coefSum Q := by
    rw [coefSum_eq (P := P - Q) (s := P.support ∪ Q.support) (fun m hm => by
        by_contra h1
        rw [mem_union, not_or, MvPolynomial.notMem_support_iff,
          MvPolynomial.notMem_support_iff] at h1
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, h1.1, h1.2] at hm
        exact hm (sub_zero 0)),
      coefSum_eq (P := P) subset_union_left, coefSum_eq (P := Q) subset_union_right,
      ← sum_add_distrib]
    refine sum_le_sum fun m _ => ?_
    rw [MvPolynomial.coeff_sub]
    push_cast
    exact abs_sub _ _
  have ha (P Q : MvPolynomial σ ℤ) : coefSum (P + Q) ≤ coefSum P + coefSum Q := by
    have h1 := hs P (-Q)
    have h2 := hs 0 Q
    rw [sub_neg_eq_add] at h1
    rw [zero_sub, hz, zero_add] at h2
    linarith
  have hsum {ι : Type _} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
      coefSum (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coefSum (f i) := by
    induction s using Finset.induction_on with
    | empty => simp [hz]
    | insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi]
      exact (ha _ _).trans (by linarith)
  refine ⟨h0, hz, ?_, hs, fun P Q => ?_⟩
  · have := coefSum_monomial (0 : σ →₀ ℕ) 1
    rw [show MvPolynomial.monomial (0 : σ →₀ ℕ) (1 : ℤ) = 1 from rfl] at this
    simp [this]
  · have e : P * Q = ∑ x ∈ P.support ×ˢ Q.support,
        MvPolynomial.monomial (x.1 + x.2) (P.coeff x.1 * Q.coeff x.2) := by
      conv_lhs => rw [← P.support_sum_monomial_coeff, ← Q.support_sum_monomial_coeff]
      rw [sum_mul_sum, sum_product]
      simp only [MvPolynomial.monomial_mul_monomial]
    rw [e]
    refine (hsum _ _).trans_eq ?_
    simp only [coefSum_monomial, Int.cast_mul, abs_mul]
    rw [coefSum, coefSum, sum_mul_sum, sum_product]

theorem coefSum_X (i : σ) : coefSum (MvPolynomial.X i) = 1 := by
  rw [MvPolynomial.X, coefSum_monomial]
  simp

/-- **The coefficients of the trace of a word with propagators**, if the dimension is a variable.
-/
theorem abs_coeff_wordTrace_le (i : σ) {M : MvPolynomial σ ℤ} {B : V → V → MvPolynomial σ ℤ}
    {r p : V → ℝ} (hB : ∀ v w, coefSum (B v w) ≤ r v * r w) (hr : ∀ v, 0 ≤ r v)
    (hp : ∀ v, coefSum M + r v ≤ p v) (w : List (Factor V))
    (hw : ∀ q, countF q w = 0 ∨ countF q w = 2) (m : σ →₀ ℕ) :
    |((wordTrace (MvPolynomial.X i) B M w).coeff m : ℝ)| ≤
      4 * ((w.length - 1)‼ : ℕ) * (w.map (sizeP 1 r p)).prod :=
  (abs_coeff_le _ m).trans (size_wordTrace isSize_coefSum le_rfl
    (by rw [coefSum_X, one_pow]) hB hr hp w hw)

end Coefficients

/-! ### Degrees -/

section Degrees

/-- A degree on a ring. -/
structure IsDegree (δ : R → ℕ) : Prop where
  zero : δ 0 = 0
  one : δ 1 = 0
  sub : ∀ x y, δ (x - y) ≤ max (δ x) (δ y)
  mul : ∀ x y, δ (x * y) ≤ δ x + δ y

theorem isDegree_degreeOf {σ : Type*} (i : σ) :
    IsDegree (MvPolynomial.degreeOf i : MvPolynomial σ ℤ → ℕ) where
  zero := MvPolynomial.degreeOf_zero i
  one := by
    rw [← MvPolynomial.C_1]
    exact MvPolynomial.degreeOf_C 1 i
  sub := MvPolynomial.degreeOf_sub_le i
  mul := MvPolynomial.degreeOf_mul_le i

theorem isDegree_totalDegree {σ : Type*} :
    IsDegree (MvPolynomial.totalDegree : MvPolynomial σ ℤ → ℕ) where
  zero := MvPolynomial.totalDegree_zero
  one := MvPolynomial.totalDegree_one
  sub := MvPolynomial.totalDegree_sub
  mul := MvPolynomial.totalDegree_mul

open Classical in
/-- The powers of a number `T` with a degree as exponent are a size. -/
theorem IsDegree.isSize {δ : R → ℕ} (h : IsDegree δ) {T : ℝ} (hT : 1 ≤ T) :
    IsSize fun x => if x = 0 then 0 else T ^ (2 * δ x) where
  nonneg x := by positivity
  zero := ite_eq_left rfl
  one := by
    split_ifs
    · exact zero_le_one
    · rw [h.one, mul_zero, pow_zero]
  sub x y := by
    have h0 (z : R) : 0 ≤ if z = 0 then 0 else T ^ (2 * δ z) := by positivity
    by_cases hxy : x - y = 0
    · rw [ite_eq_left hxy]
      exact add_nonneg (h0 x) (h0 y)
    rw [ite_eq_right hxy]
    have h1 := h.sub x y
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy => hxy (by rw [hx, hy, sub_zero])
      rw [ite_eq_left hx, ite_eq_right hy, zero_add]
      rw [hx, h.zero, Nat.zero_max] at h1
      rw [hx]
      exact pow_le_pow_right₀ hT (by omega)
    · rw [ite_eq_right hx]
      by_cases hy : y = 0
      · rw [hy, sub_zero, ite_eq_left rfl, add_zero]
      · rw [ite_eq_right hy]
        rcases le_max_iff.mp h1 with h2 | h2
        · exact (pow_le_pow_right₀ hT (by omega)).trans (le_add_of_nonneg_right (by positivity))
        · exact (pow_le_pow_right₀ hT (by omega)).trans (le_add_of_nonneg_left (by positivity))
  mul x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    rw [ite_eq_right hx, ite_eq_right hy, ← pow_add]
    split_ifs
    · positivity
    · exact pow_le_pow_right₀ hT (by have := h.mul x y; omega)

/-- The degree of a factor: `e v` for a vector, `s` for an index, `f v` for a propagator. -/
def degF (s : ℕ) (e f : V → ℕ) : Factor V → ℕ
  | .site (.vec v) => e v
  | .site (.idx _) => s
  | .prop v => f v

/-- **Twice the degree of the trace of a word is at most the sum of the degrees of its factors.**
-/
theorem degree_wordTrace {δ : R → ℕ} (h : IsDegree δ) {D M : R} {B : V → V → R} {s : ℕ}
    {e f : V → ℕ} (hd : δ D ≤ s) (hB : ∀ v w, 2 * δ (B v w) ≤ e v + e w)
    (hM : ∀ v, 2 * δ M ≤ f v) (hf : ∀ v, e v ≤ f v) (w : List (Factor V))
    (hw : ∀ q, countF q w = 0 ∨ countF q w = 2) :
    2 * δ (wordTrace D B M w) ≤ (w.map (degF s e f)).sum := by
  classical
  by_contra hlt
  have h0 : wordTrace D B M w ≠ 0 := fun h0 => hlt (by rw [h0, h.zero]; omega)
  set C : ℝ := 4 * ((w.length - 1)‼ : ℕ) * 2 ^ w.length with hC
  have key (T : ℝ) (hT : 1 ≤ T) : T ≤ C := by
    have hT0 : 0 < T := zero_lt_one.trans_le hT
    have hle (x : R) (n : ℕ) (hx : 2 * δ x ≤ n) :
        (if x = 0 then 0 else T ^ (2 * δ x)) ≤ T ^ n := by
      split_ifs
      · positivity
      · exact pow_le_pow_right₀ hT hx
    have h1 := size_wordTrace (h.isSize hT) (ρ := T ^ s) (r := fun v => T ^ e v)
      (p := fun v => 2 * T ^ f v) (D := D) (m := M) (B := B) (one_le_pow₀ hT)
      ((hle D (s * 2) (by omega)).trans_eq (pow_mul T s 2))
      (fun v w => (hle _ _ (hB v w)).trans_eq (pow_add T _ _)) (fun v => by positivity)
      (fun v => by
        have := hle M _ (hM v)
        have := pow_le_pow_right₀ hT (hf v)
        linarith) w hw
    rw [ite_eq_right h0] at h1
    have h2 (l : List (Factor V)) :
        (l.map (sizeP (T ^ s) (fun v => T ^ e v) fun v => 2 * T ^ f v)).prod ≤
          2 ^ l.length * T ^ (l.map (degF s e f)).sum := by
      induction l with
      | nil => simp
      | cons z l ih =>
        rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, List.length_cons]
        have h3 : sizeP (T ^ s) (fun v => T ^ e v) (fun v => 2 * T ^ f v) z ≤
            2 * T ^ degF s e f z := by
          rcases z with (v | q) | v
          · exact le_mul_of_one_le_left (pow_pos hT0 _).le one_le_two
          · exact le_mul_of_one_le_left (pow_pos hT0 _).le one_le_two
          · exact le_rfl
        refine (mul_le_mul_of_nonneg_right h3 (List.prod_nonneg fun x hx => ?_)).trans ?_
        · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
          exact sizeP_nonneg (one_le_pow₀ hT) (fun v => (pow_pos hT0 _).le)
            (fun v => mul_nonneg zero_le_two (pow_pos hT0 _).le) y
        · refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq ?_
          ring
    have h4 : T ^ ((w.map (degF s e f)).sum + 1) ≤ C * T ^ (w.map (degF s e f)).sum := by
      refine (pow_le_pow_right₀ hT (by omega)).trans (h1.trans ?_)
      rw [hC, mul_assoc _ (2 ^ _ : ℝ)]
      exact mul_le_mul_of_nonneg_left (h2 w) (by positivity)
    rw [pow_succ'] at h4
    exact le_of_mul_le_mul_right h4 (by positivity)
  have h5 := key (max 1 (C + 1)) (le_max_left _ _)
  linarith [le_max_right 1 (C + 1)]

end Degrees

end QED.DimReg.FormalTrace

end
