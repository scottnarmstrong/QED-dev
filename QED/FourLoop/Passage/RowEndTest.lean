/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegStart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The test of a row at an end

Near an end of its path a row is applied to functions `G j`. Their sizes are known in the variable
`z → 0`: a bound `C * z ^ (p / q)`, or a limit of `G j * z ^ (-k)`. Further rows are combinations
`H` with `lead * H = ∑ j, X j * G j` whose size is known better, for example derivatives, or
differences of functions with the same limit. With weights `ω e` of the further rows

`∑ j, lam j * G j = ∑ j, (lam j - ∑ e, ω e * X e j) * G j + ∑ e, ω e * lead e * H e`.

The row and the weights are polynomials in `z`, times powers of `√z`, of `log z` and of `1 / z`. So
finitely many coefficients decide whether a term tends to zero, and which limit it has.

* `polL`, `addL`, `mulL`: polynomials as lists of integers;
* `Size`: what is known of a function, `Size.test` and `Size.tendsto`: the test of its weight, and
  the limit of the product;
* `EndBlock.test`: the test of a block of the row, `EndBlock.tgt`: the coefficients which the stored
  row must have;
* `tendsto_row_end`: **the limit of the row at an end**. No analyticity of the functions is assumed.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Polynomial Finset Filter Topology

noncomputable section

/-! ### Polynomials as lists -/

/-- The polynomial with the coefficients `l`. -/
def polL (l : List ℤ) : ℤ[X] := List.rec 0 (fun c _ ih => C c + X * ih) l

/-- The sum of two lists. -/
def addL : List ℤ → List ℤ → List ℤ :=
  List.rec (fun l => l) (fun c l ih l' => List.rec (motive := fun _ => List ℤ) (c :: l)
    (fun c' l' _ => Int.add c c' :: ih l') l')

/-- A multiple of a list. -/
def smulL (c : ℤ) (l : List ℤ) : List ℤ := List.rec [] (fun a _ ih => Int.mul c a :: ih) l

/-- The product of two lists. -/
def mulL (l l' : List ℤ) : List ℤ := List.rec [] (fun c _ ih => addL (smulL c l') (0 :: ih)) l

/-- The product with a power of the variable. -/
def shiftL (n : ℕ) (l : List ℤ) : List ℤ := Nat.rec l (fun _ ih => 0 :: ih) n

@[simp] theorem polL_nil : polL [] = 0 := rfl
@[simp] theorem polL_cons (c : ℤ) (l : List ℤ) : polL (c :: l) = C c + X * polL l := rfl

theorem polL_addL : ∀ l l' : List ℤ, polL (addL l l') = polL l + polL l'
  | [], l' => by simp [addL]
  | c :: l, [] => by simp [addL]
  | c :: l, c' :: l' => by
    change polL ((c + c') :: addL l l') = _
    rw [polL_cons, polL_addL l l', polL_cons, polL_cons, C_add]
    ring

theorem polL_smulL (c : ℤ) : ∀ l : List ℤ, polL (smulL c l) = C c * polL l
  | [] => by simp [smulL]
  | a :: l => by
    change polL ((c * a) :: smulL c l) = _
    rw [polL_cons, polL_smulL c l, polL_cons, C_mul]
    ring

theorem polL_mulL (l' : List ℤ) : ∀ l : List ℤ, polL (mulL l l') = polL l * polL l'
  | [] => by simp [mulL]
  | c :: l => by
    change polL (addL (smulL c l') (0 :: mulL l l')) = _
    rw [polL_addL, polL_smulL, polL_cons, polL_mulL l' l, polL_cons, C_0]
    ring

theorem polL_shiftL (l : List ℤ) : ∀ n : ℕ, polL (shiftL n l) = X ^ n * polL l
  | 0 => by simp [shiftL]
  | n + 1 => by
    change polL (0 :: shiftL n l) = _
    rw [polL_cons, polL_shiftL l n, C_0]
    ring

theorem coeff_polL : ∀ (l : List ℤ) (k : ℕ), (polL l).coeff k = l.getD k 0
  | [], k => by simp
  | c :: l, 0 => by simp
  | c :: l, k + 1 => by
    rw [polL_cons, coeff_add, coeff_C_succ, coeff_X_mul, coeff_polL l k, zero_add]; rfl

/-! ### The size of a function at the end -/

/-- What is known of a function at the end, in the variable `z → 0` of the leg: it is at most a
constant times `z ^ (p / q)`, or its product with `z ^ (-k)` has a limit. -/
inductive Size where
  /-- a bound -/
  | bd (p : ℤ) (q : ℕ)
  /-- a limit -/
  | lim (k : ℤ)

/-- The property of a function `g` with this size, with the limit `c` in the second case. -/
def Size.Holds (σ : Size) (g : ℝ → ℝ) (c : ℝ) : Prop :=
  match σ with
  | .bd p q => 0 < q ∧ ∃ C, ∀ᶠ z in 𝓝[>] (0 : ℝ), |g z| ≤ C * z ^ ((p : ℝ) / q)
  | .lim k => Tendsto (fun z => g z * z ^ (-(k : ℝ))) (𝓝[>] 0) (𝓝 c)

/-- What is used of a function in a block with the power `s` of the square root. In a block with an
odd `s` all powers of the variable are odd powers of its square root, and no term has the size of a
limit; there a limit is used as a bound. -/
def Size.red (σ : Size) (s : ℕ) : Size :=
  match σ with
  | .bd p q => .bd p q
  | .lim k => bif Nat.beq (Nat.mod s 2) 0 then .lim k else .bd k 1

theorem Size.Holds.red {σ : Size} {g : ℝ → ℝ} {c : ℝ} (h : σ.Holds g c) (s : ℕ) :
    (σ.red s).Holds g c := by
  cases σ with
  | bd p q => exact h
  | lim k =>
    change (bif Nat.beq (Nat.mod s 2) 0 then Size.lim k else .bd k 1).Holds g c
    cases Nat.beq (Nat.mod s 2) 0 with
    | true => exact h
    | false =>
      have h : Tendsto (fun z => g z * z ^ (-(k : ℝ))) (𝓝[>] 0) (𝓝 c) := h
      refine ⟨Nat.one_pos, |c| + 1, ?_⟩
      filter_upwards [h.abs.eventually_le_const (lt_add_one |c|), self_mem_nhdsWithin] with z h1 h2
      have h2 : 0 < z := h2
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos h2 _), Real.rpow_neg h2.le,
        ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos h2 _)] at h1
      simpa using h1

/-- The test of the first coefficients `f t i` of the polynomials of a weight, which has the factor
`z ^ (-m)`: enough of them vanish for the size of the function. In the case of a limit the
coefficient with the number `n` for the power `0` of the logarithm is `v`. The number `n` is the
number of the coefficients that vanish. -/
def Size.test (σ : Size) (s a m T n : ℕ) (v : ℤ) (f : ℕ → ℕ → ℤ) : Bool :=
  (match σ with
  | .bd p q => decide ((2 * q * (a + m) : ℤ) < q * s + 2 * p + 2 * q * n) && decide (v = 0)
  | .lim k => decide ((s : ℤ) + 2 * k + 2 * n = 2 * (a + m)) &&
      allBelow (fun t => decide (f t n = bif Nat.beq t 0 then v else 0)) T) &&
    allBelow (fun t => allBelow (fun i => decide (f t i = 0)) n) T

/-- **One term of the row at an end**, in one block. -/
theorem Size.tendsto {σ : Size} {s a m T n : ℕ} {v : ℤ} {P : ℕ → ℤ[X]}
    (h : σ.test s a m T n v (fun t i => (P t).coeff i) = true) (hT : 0 < T) {g : ℝ → ℝ} {c : ℝ}
    (hg : σ.Holds g c) : Tendsto (fun z => z ^ (-(m : ℝ)) * (∑ t ∈ range T,
      fac s a t z * aeval z (P t)) * g z) (𝓝[>] 0) (𝓝 (v * c)) := by
  rw [Size.test.eq_def, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h0 (t : ℕ) (ht : t < T) (i : ℕ) (hi : i < n) : (P t).coeff i = 0 :=
    of_decide_eq_true (allBelow_sound (allBelow_sound h2 t ht) i hi)
  cases σ with
  | bd p q =>
    obtain ⟨hq, C, hC⟩ := hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨h1, rfl⟩ := h1
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have h3 : (2 * q * (a + m) : ℝ) < q * s + 2 * p + 2 * q * n := by exact_mod_cast h1
    have h4 : 0 < (-(m : ℝ) + p / q) + s / 2 - a + n := by
      have h5 : (-(m : ℝ) + p / q) + s / 2 - a + n =
          (q * s + 2 * p + 2 * q * n - 2 * q * (a + m)) / (2 * q) := by field_simp; ring
      rw [h5]
      exact div_pos (by linarith) (by linarith)
    have h5 := (tendsto_finsetSum (range T) fun t ht =>
      tendsto_term_zero (t := t) (h0 t (mem_range.1 ht)) h4).abs.mul_const C
    simp only [sum_const_zero, abs_zero, zero_mul] at h5
    rw [Int.cast_zero, zero_mul]
    refine squeeze_zero_norm' ?_ h5
    filter_upwards [hC, self_mem_nhdsWithin] with z h6 h7
    have h7 : 0 < z := h7
    rw [← mul_sum, Real.rpow_add h7, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos h7 ((p : ℝ) / q))]
    calc _ ≤ |z ^ (-(m : ℝ))| * |∑ t ∈ range T, fac s a t z * aeval z (P t)| *
          (C * z ^ ((p : ℝ) / q)) := by gcongr
      _ = _ := by ring
  | lim k =>
    rw [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨h1, h3⟩ := h1
    have h4 : (s : ℝ) + 2 * k + 2 * n = 2 * (a + m) := by exact_mod_cast h1
    have h5 (t : ℕ) (ht : t < T) := of_decide_eq_true (allBelow_sound h3 t ht)
    have key (t : ℕ) (ht : t ∈ range T) : Tendsto (fun z => z ^ (-(m : ℝ) + k) *
        (fac s a t z * aeval z (P t))) (𝓝[>] 0) (𝓝 (if t = 0 then (v : ℝ) else 0)) := by
      have ht := mem_range.1 ht
      rcases Nat.eq_zero_or_pos t with rfl | h6
      · have h7 := tendsto_term_coeff (s := s) (a := a) (h0 0 ht) (e := -(m : ℝ) + k) (by linarith)
        rw [h5 0 ht] at h7
        simpa using h7
      · rw [ite_eq_right h6.ne']
        refine tendsto_term_zero (κ := n + 1) (fun i hi => ?_) (by push_cast; linarith)
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h7 | rfl
        · exact h0 t ht i h7
        · rw [h5 t ht, Bool.eq_false_iff.2 fun h' => h6.ne' (Nat.eq_of_beq_eq_true h')]
          rfl
    have h6 := (tendsto_finsetSum (range T) key).mul hg
    rw [sum_ite_eq' _ 0, ite_eq_left (mem_range.2 hT)] at h6
    refine h6.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z h7
    have h7 : 0 < z := h7
    have h8 : z ^ (k : ℝ) * z ^ (-(k : ℝ)) = 1 := by
      rw [← Real.rpow_add h7, add_neg_cancel, Real.rpow_zero]
    rw [← mul_sum, Real.rpow_add h7]
    linear_combination z ^ (-(m : ℝ)) * (∑ t ∈ range T, fac s a t z * aeval z (P t)) * g z * h8

/-! ### The data of an end -/

/-- A further row: the coefficient `lead` and the entries `(j, X j)`. It is the function `H` with
`lead * H = ∑ j, X j * G j`. -/
abbrev Further := List ℤ × List (ℕ × List ℤ)

/-- The entry of the function `j`. -/
def Further.get (X : Further) (j : ℕ) : List ℤ :=
  List.rec [] (fun p _ ih => bif Nat.beq p.1 j then p.2 else ih) X.2

/-- The polynomials of the weight of a further row: a power `o` of the variable, and one list for
each power of the logarithm. -/
abbrev Weight := ℕ × List (List ℤ)

/-- One block of the row at an end. The component `j` of the row is
`(2 ^ P)⁻¹ * (nu j / de j) * z ^ E j` times the sum of the polynomials with their factors. -/
structure EndBlock where
  /-- the power of the square root -/
  s : ℕ
  /-- the order of the pole -/
  a : ℕ
  /-- the number of the powers of the logarithm -/
  T : ℕ
  /-- the scale of the row -/
  P : ℕ
  /-- the exponents of the components -/
  E : ℕ → ℕ
  /-- the numerators of their factors -/
  nu : ℕ → ℕ
  /-- the denominators -/
  de : ℕ → ℕ
  /-- the denominator of the weights of the further rows -/
  den : ℕ
  /-- the weights of the further rows -/
  w : List Weight
  /-- the coefficients of the components for the functions with a limit -/
  r : ℕ → ℤ

/-- The polynomials of the multiples of the further rows, for the function `j` and the power `t` of
the logarithm. -/
def comb (cv : List ℤ → List ℤ) (f : Further → List ℤ) (t : ℕ) : List Further → List Weight →
    List ℤ :=
  List.rec (fun _ => []) fun X _ ih w =>
    addL (shiftL (w.headD (0, [])).1 (mulL ((w.headD (0, [])).2.getD t []) (cv (f X)))) (ih w.tail)

theorem polL_comb (cv : List ℤ → List ℤ) (f : Further → List ℤ) (t : ℕ) :
    ∀ (Xs : List Further) (w : List Weight), polL (comb cv f t Xs w) = ∑ e : Fin Xs.length,
      X ^ (w.getD e (0, [])).1 * (polL ((w.getD e (0, [])).2.getD t []) * polL (cv (f Xs[e])))
  | [], _ => rfl
  | X :: Xs, w => by
    change polL (addL _ (comb cv f t Xs w.tail)) = _
    rw [polL_addL, polL_shiftL, polL_mulL, polL_comb cv f t Xs w.tail]
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := Xs.length) _).symm
    cases w <;> simp

/-- The number of the coefficients that a weight must not have, for this size of the function. -/
def Size.num (σ : Size) (s a m : ℕ) : ℕ :=
  match σ with
  | .bd p q => (Int.ediv (2 * q * (a + m) - q * s - 2 * p : ℤ) (2 * q) + 1).toNat
  | .lim k => (Int.ediv (2 * (a + m) - s - 2 * k : ℤ) 2).toNat

/-- The number of the coefficients that the test uses. -/
def Size.cnt (σ : Size) (n : ℕ) : ℕ :=
  match σ with
  | .bd _ _ => n
  | .lim _ => Nat.succ n

/-- The coefficient that enters the value. -/
def Size.val (σ : Size) (n : ℕ) (f : ℕ → ℕ → ℤ) : ℤ :=
  match σ with
  | .bd _ _ => 0
  | .lim _ => f 0 n

theorem allBelow_of {f : ℕ → Bool} : ∀ {n : ℕ}, (∀ b < n, f b = true) → allBelow f n = true
  | 0, _ => rfl
  | n + 1, h => (Bool.and_eq_true _ _).to_iff.2
      ⟨h n (Nat.lt_succ_self n), allBelow_of fun b hb => h b (Nat.lt_succ_of_lt hb)⟩

theorem Size.test_congr {σ : Size} {s a m T n : ℕ} {v : ℤ} {f g : ℕ → ℕ → ℤ}
    (h : σ.test s a m T n v f = true) (hfg : ∀ t < T, ∀ i < σ.cnt n, f t i = g t i) :
    σ.test s a m T n v g = true := by
  rw [Size.test.eq_def, Bool.and_eq_true] at h ⊢
  refine ⟨?_, ?_⟩
  · cases σ with
    | bd p q => exact h.1
    | lim k =>
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h.1
      refine (Bool.and_eq_true _ _).to_iff.2 ⟨h1, allBelow_of fun t ht => ?_⟩
      rw [← hfg t ht n (Nat.lt_succ_self n)]
      exact allBelow_sound h2 t ht
  · refine allBelow_of fun t ht => allBelow_of fun i hi => ?_
    rw [← hfg t ht i (by cases σ with
      | bd => exact hi
      | lim => exact Nat.lt_succ_of_lt hi)]
    exact allBelow_sound (allBelow_sound h.2 t ht) i hi

/-- The first coefficients of the component `j` of a block, from those of the multiples of the
further rows, which are the list `k`. Here `n` coefficients are used, and `d` is the exponent of
the factor of the combination. -/
def EndBlock.first (B : EndBlock) (d q n : ℕ) (lim : Bool) (j t : ℕ) (k : List ℤ) : List ℤ :=
  (List.range (n - d)).map fun i =>
    bif lim && Nat.beq t 0 && Nat.beq (Nat.succ i) (n - d) then B.r j
    else Int.ediv (B.de j * k.getD (i + d) 0) (B.den * B.nu j * q)

/-- The coefficients of the difference. -/
def EndBlock.diff (B : EndBlock) (d q : ℕ) (j : ℕ) (l k : List ℤ) (i : ℕ) : ℤ :=
  (bif Nat.blt i d then 0 else (B.den * B.nu j * q) * l.getD (i - d) 0) - B.de j * k.getD i 0

/-- The polynomial with these coefficients. -/
def EndBlock.diffPol (B : EndBlock) (d q : ℕ) (j : ℕ) (p : ℤ[X]) (k : List ℤ) : ℤ[X] :=
  C (B.den * B.nu j * q : ℤ) * (X ^ d * p) - C (B.de j : ℤ) * polL k

theorem EndBlock.coeff_diffPol {B : EndBlock} {d q j : ℕ} {p : ℤ[X]} {l k : List ℤ} {n : ℕ}
    (hl : l.length = n - d) (h : ∀ i < l.length, p.coeff i = l.getD i 0) {i : ℕ} (hi : i < n) :
    B.diff d q j l k i = (B.diffPol d q j p k).coeff i := by
  rw [EndBlock.diff, EndBlock.diffPol, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_polL]
  congr 1
  by_cases h1 : i < d
  · rw [Nat.blt_eq.mpr h1, coeff_X_pow_mul', ite_eq_right (by omega), mul_zero]
    rfl
  · rw [Bool.eq_false_iff.2 fun h' => h1 (Nat.blt_eq.mp h'), coeff_X_pow_mul',
      ite_eq_left (by omega), h _ (by omega)]
    rfl

/-- The conversion of the polynomials of the system to the variable of the leg: for the degree `D`,
`l (x z) = q⁻¹ * z ^ (-δ) * (cv l) z`. -/
structure Conv (cv : List ℤ → List ℤ) (D q δ : ℕ) (x : ℝ → ℝ) : Prop where
  pos : 0 < q
  eq : ∀ l : List ℤ, l.length ≤ D + 1 → ∀ z, 0 < z →
    evp l (x z) = (q : ℝ)⁻¹ * z ^ (-(δ : ℝ)) * aeval z (polL (cv l))

/-- The size of the function `j` that a block uses. -/
abbrev EndBlock.size (B : EndBlock) (σ : ℕ → Size) (j : ℕ) : Size := (σ j).red B.s

/-- The coefficients of the row that the test needs. -/
def EndBlock.tgt (B : EndBlock) (cv : List ℤ → List ℤ) (Xs : List Further) (σ : ℕ → Size)
    (m q : ℕ) (j t : ℕ) : List ℤ :=
  B.first (m + B.E j) q ((B.size σ j).cnt ((B.size σ j).num B.s B.a m))
    (Size.rec (fun _ _ => false) (fun _ => true) (B.size σ j)) j t
      (comb cv (fun X => X.get j) t Xs B.w)

/-- The coefficients of the weight of the function `j`. -/
def EndBlock.funCf (B : EndBlock) (cv : List ℤ → List ℤ) (Xs : List Further) (σ : ℕ → Size)
    (m q : ℕ) (j t : ℕ) : ℕ → ℤ :=
  B.diff (m + B.E j) q j (B.tgt cv Xs σ m q j t) (comb cv (fun X => X.get j) t Xs B.w)

/-- The polynomial of the weight of a further row. -/
def rowPart (cv : List ℤ → List ℤ) (X : Further) (w : Weight) (t : ℕ) : List ℤ :=
  shiftL w.1 (mulL (w.2.getD t []) (cv X.1))

/-- The test of the weight of the function `j`. -/
def EndBlock.funTest (B : EndBlock) (cv : List ℤ → List ℤ) (Xs : List Further) (σ : ℕ → Size)
    (m q : ℕ) (j : ℕ) : Bool :=
  (B.size σ j).test B.s B.a m B.T ((B.size σ j).num B.s B.a m)
    ((B.size σ j).val ((B.size σ j).num B.s B.a m) (B.funCf cv Xs σ m q j)) (B.funCf cv Xs σ m q j)

/-- The test of the weight of the further row `e`. -/
def EndBlock.rowTest (B : EndBlock) (cv : List ℤ → List ℤ) (Xs : List Further) (τ : ℕ → Size)
    (m : ℕ) (e : ℕ) : Bool :=
  (B.size τ e).test B.s B.a m B.T ((B.size τ e).num B.s B.a m)
    ((B.size τ e).val ((B.size τ e).num B.s B.a m) fun t i =>
      (rowPart cv (Xs.getD e ([], [])) (B.w.getD e (0, [])) t).getD i 0)
    fun t i => (rowPart cv (Xs.getD e ([], [])) (B.w.getD e (0, [])) t).getD i 0

/-- **The test of a block at an end**, for `N` functions. -/
def EndBlock.test (B : EndBlock) (cv : List ℤ → List ℤ) (Xs : List Further) (σ τ : ℕ → Size)
    (N M δ q : ℕ) : Bool :=
  Nat.blt 0 B.T && Nat.blt 0 B.den && allBelow (fun j => Nat.blt 0 (B.de j)) N &&
    allBelow (B.funTest cv Xs σ (M + δ) q) N && allBelow (B.rowTest cv Xs τ (M + δ)) Xs.length

/-- The degrees of the further rows are at most `D`. -/
def furtherDeg (Xs : List Further) (D : ℕ) : Bool :=
  Xs.all fun X => Nat.ble X.1.length (D + 1) && X.2.all fun p => Nat.ble p.2.length (D + 1)

theorem Further.length_get {X : Further} {D : ℕ} (h : ∀ p ∈ X.2, p.2.length ≤ D) (j : ℕ) :
    (X.get j).length ≤ D := by
  obtain ⟨l, L⟩ := X
  induction L with
  | nil => exact Nat.zero_le _
  | cons p L ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    change (bif Nat.beq p.1 j then p.2 else Further.get (l, L) j).length ≤ D
    cases Nat.beq p.1 j
    · exact ih h2
    · exact h1

/-- The value of the function `j` in the limit of the row, from one block. -/
def EndBlock.funVal (B : EndBlock) (cv : List ℤ → List ℤ) (Xs : List Further) (σ : ℕ → Size)
    (m q : ℕ) (j : ℕ) : ℚ :=
  (B.size σ j).val ((B.size σ j).num B.s B.a m) (B.funCf cv Xs σ m q j) /
    (B.den * 2 ^ B.P * B.de j * q)

/-- The same for the further row `e`. -/
def EndBlock.rowVal (B : EndBlock) (cv : List ℤ → List ℤ) (Xs : List Further) (τ : ℕ → Size)
    (m q : ℕ) (e : ℕ) : ℚ :=
  (B.size τ e).val ((B.size τ e).num B.s B.a m)
    (fun t i => (rowPart cv (Xs.getD e ([], [])) (B.w.getD e (0, [])) t).getD i 0) /
      (B.den * 2 ^ B.P * q)

/-- The weight `ω e` of a further row in a block. -/
def EndBlock.om (B : EndBlock) (M : ℕ) (z : ℝ) (e : ℕ) : ℝ :=
  (B.den * 2 ^ B.P : ℝ)⁻¹ * z ^ (-(M : ℝ)) * ∑ t ∈ range B.T, fac B.s B.a t z *
    aeval z (X ^ (B.w.getD e (0, [])).1 * polL ((B.w.getD e (0, [])).2.getD t []))

/-- The component `j` of the row of a block, with the polynomials `p`. -/
def EndBlock.row (B : EndBlock) (p : ℕ → ℕ → ℤ[X]) (z : ℝ) (j : ℕ) : ℝ :=
  (2 ^ B.P : ℝ)⁻¹ * (B.nu j / B.de j) * z ^ (B.E j) * ∑ t ∈ range B.T, fac B.s B.a t z *
    aeval z (p j t)

theorem EndBlock.length_tgt (B : EndBlock) {cv : List ℤ → List ℤ} {Xs : List Further}
    {σ : ℕ → Size} {m q j t : ℕ} : (B.tgt cv Xs σ m q j t).length =
      (B.size σ j).cnt ((B.size σ j).num B.s B.a m) - (m + B.E j) := by
  simp [EndBlock.tgt, EndBlock.first]

section

variable {B : EndBlock} {cv : List ℤ → List ℤ} {Xs : List Further} {σ τ : ℕ → Size}
  {N M D δ q : ℕ} {x : ℝ → ℝ} {p : ℕ → ℕ → ℤ[X]}

/-- **The weight of a function in a block.** -/
theorem EndBlock.tendsto_fun (hc : Conv cv D q δ x) (h : B.test cv Xs σ τ N M δ q = true)
    (hD : furtherDeg Xs D = true) {j : ℕ} (hj : j < N)
    (hp : ∀ t < B.T, ∀ i < (B.tgt cv Xs σ (M + δ) q j t).length,
      (p j t).coeff i = (B.tgt cv Xs σ (M + δ) q j t).getD i 0)
    {g : ℝ → ℝ} {c : ℝ} (hg : (σ j).Holds g c) :
    Tendsto (fun z => (B.row p z j - ∑ e : Fin Xs.length,
      B.om M z e * evp (Xs[e].get j) (x z)) * g z) (𝓝[>] 0)
        (𝓝 (B.funVal cv Xs σ (M + δ) q j * c)) := by
  simp only [EndBlock.test, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := h
  have h1 := Nat.blt_eq.mp h1
  have h2 : (B.den : ℝ) ≠ 0 := by exact_mod_cast (Nat.blt_eq.mp h2).ne'
  have h3 : (B.de j : ℝ) ≠ 0 := by exact_mod_cast (Nat.blt_eq.mp (allBelow_sound h3 j hj)).ne'
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast hc.pos.ne'
  have h5 := Size.test_congr (allBelow_sound h4 j hj)
    (g := fun t i => (B.diffPol (M + δ + B.E j) q j (p j t)
      (comb cv (fun X => X.get j) t Xs B.w)).coeff i) fun t ht i hi =>
        EndBlock.coeff_diffPol B.length_tgt (hp t ht) hi
  have key := (Size.tendsto h5 h1 (hg.red B.s)).const_mul (B.den * 2 ^ B.P * B.de j * q : ℝ)⁻¹
  have h6 : (B.funVal cv Xs σ (M + δ) q j : ℝ) * c = (B.den * 2 ^ B.P * B.de j * q : ℝ)⁻¹ *
      (((B.size σ j).val ((B.size σ j).num B.s B.a (M + δ))
        (B.funCf cv Xs σ (M + δ) q j) : ℤ) * c) := by
    rw [EndBlock.funVal]; push_cast; ring
  rw [h6]
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz : 0 < z := hz
  have hX (e : Fin Xs.length) : (Xs[e].get j).length ≤ D + 1 := by
    have h7 := (List.all_eq_true.1 hD) _ (List.getElem_mem e.2)
    rw [Bool.and_eq_true, List.all_eq_true] at h7
    exact Further.length_get (fun p hp => Nat.le_of_ble_eq_true (h7.2 p hp)) j
  rw [← mul_assoc]
  congr 1
  simp only [fun e : Fin Xs.length => hc.eq _ (hX e) z hz, EndBlock.om, EndBlock.row,
    EndBlock.diffPol, polL_comb, map_sub, map_mul, map_sum, map_pow, aeval_X, eq_intCast,
    map_intCast, mul_sub, sum_sub_distrib]
  have e1 : z ^ (-((M + δ : ℕ) : ℝ)) * z ^ (M + δ) = 1 := by
    rw [Real.rpow_neg hz.le, Real.rpow_natCast]
    exact inv_mul_cancel₀ (pow_ne_zero _ hz.ne')
  have e2 : z ^ (-((M + δ : ℕ) : ℝ)) = z ^ (-(M : ℝ)) * z ^ (-(δ : ℝ)) := by
    rw [← Real.rpow_add hz]; push_cast; ring_nf
  congr 1
  · simp only [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    have e3 : (B.den * 2 ^ B.P * B.de j * q : ℝ)⁻¹ * (B.den * B.nu j * q) =
        (2 ^ B.P : ℝ)⁻¹ * (B.nu j / B.de j) := by field_simp
    rw [pow_add z (M + δ), ← e3]
    generalize z ^ (-((M + δ : ℕ) : ℝ)) = W at e1 ⊢
    push_cast
    linear_combination ((B.den * 2 ^ B.P * B.de j * q : ℝ)⁻¹ * (B.den * B.nu j * q) *
      (fac B.s B.a t z * z ^ B.E j * aeval z (p j t))) * e1
  · simp only [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => sum_congr rfl fun t _ => ?_
    rw [e2]
    push_cast
    field_simp

/-- **The weight of a further row in a block.** -/
theorem EndBlock.tendsto_row (hc : Conv cv D q δ x) (h : B.test cv Xs σ τ N M δ q = true)
    (hD : furtherDeg Xs D = true) (e : Fin Xs.length) {g : ℝ → ℝ} {c : ℝ}
    (hg : (τ e).Holds g c) :
    Tendsto (fun z => B.om M z e * evp Xs[e].1 (x z) * g z) (𝓝[>] 0)
      (𝓝 (B.rowVal cv Xs τ (M + δ) q e * c)) := by
  simp only [EndBlock.test, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, h4⟩ := h
  have h1 := Nat.blt_eq.mp h1
  have h2 : (B.den : ℝ) ≠ 0 := by exact_mod_cast (Nat.blt_eq.mp h2).ne'
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast hc.pos.ne'
  have h5 := Size.test_congr (allBelow_sound h4 e e.2)
    (g := fun t i => (polL (rowPart cv (Xs.getD e ([], [])) (B.w.getD e (0, [])) t)).coeff i)
      fun t _ i _ => (coeff_polL _ _).symm
  have key := (Size.tendsto h5 h1 (hg.red B.s)).const_mul (B.den * 2 ^ B.P * q : ℝ)⁻¹
  have h6 : (B.rowVal cv Xs τ (M + δ) q e : ℝ) * c = (B.den * 2 ^ B.P * q : ℝ)⁻¹ *
      (((B.size τ e).val ((B.size τ e).num B.s B.a (M + δ)) (fun t i =>
        (rowPart cv (Xs.getD e ([], [])) (B.w.getD e (0, [])) t).getD i 0) : ℤ) * c) := by
    rw [EndBlock.rowVal]; push_cast; ring
  rw [h6]
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz : 0 < z := hz
  have h7 := (List.all_eq_true.1 hD) _ (List.getElem_mem e.2)
  rw [Bool.and_eq_true] at h7
  have h8 : Xs.getD e ([], []) = Xs[e] := by simp
  have e2 : z ^ (-((M + δ : ℕ) : ℝ)) = z ^ (-(M : ℝ)) * z ^ (-(δ : ℝ)) := by
    rw [← Real.rpow_add hz]; push_cast; ring_nf
  rw [← mul_assoc]
  congr 1
  have h9 : evp Xs[e].1 (x z) = _ := hc.eq _ (Nat.le_of_ble_eq_true h7.1) z hz
  rw [h9, EndBlock.om, h8]
  simp only [rowPart, polL_shiftL, polL_mulL, map_mul, map_pow, aeval_X, mul_sum, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [e2]
  field_simp
  rfl

/-! ### All blocks -/

/-- The value of the function `j` in the limit. -/
def endFun (Bs : List EndBlock) (cv : List ℤ → List ℤ) (Xs : List Further) (σ : ℕ → Size)
    (m q : ℕ) (j : ℕ) : ℚ := (Bs.map fun B => B.funVal cv Xs σ m q j).sum

/-- The value of the further row `e` in the limit. -/
def endRow (Bs : List EndBlock) (cv : List ℤ → List ℤ) (Xs : List Further) (τ : ℕ → Size)
    (m q : ℕ) (e : ℕ) : ℚ := (Bs.map fun B => B.rowVal cv Xs τ m q e).sum

theorem tendsto_list {α : Type*} {l : Filter ℝ} {f : α → ℝ → ℝ} {v : α → ℝ} :
    ∀ {L : List α}, (∀ a ∈ L, Tendsto (f a) l (𝓝 (v a))) →
      Tendsto (fun z => (L.map fun a => f a z).sum) l (𝓝 (L.map v).sum)
  | [], _ => tendsto_const_nhds
  | a :: L, h => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    simpa using h1.add (tendsto_list h2)

/-- **The limit of the row at an end.** The variable of the leg is `z → 0`, and the point is `x z`.
The row `lam` is the sum of the blocks, `G j` are the functions, and `H e` the further rows. The
functions and the further rows have the sizes `σ` and `τ`, with the limits `c` and `d` if these
are limits. -/
theorem tendsto_row_end {Bs : List (EndBlock × (ℕ → ℕ → ℤ[X]))} (hc : Conv cv D q δ x)
    (h : ∀ B ∈ Bs, B.1.test cv Xs σ τ N M δ q = true) (hD : furtherDeg Xs D = true)
    (hp : ∀ B ∈ Bs, ∀ j < N, ∀ t < B.1.T, ∀ i < (B.1.tgt cv Xs σ (M + δ) q j t).length,
      (B.2 j t).coeff i = (B.1.tgt cv Xs σ (M + δ) q j t).getD i 0)
    {lam G : ℝ → Fin N → ℝ} {H : ℝ → Fin Xs.length → ℝ} {c : Fin N → ℝ} {d : Fin Xs.length → ℝ}
    (hl : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ j, lam z j = (Bs.map fun B => B.1.row B.2 z j).sum)
    (hH : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ e, evp Xs[e].1 (x z) * H z e =
      ∑ j : Fin N, evp (Xs[e].get j) (x z) * G z j)
    (hG : ∀ j : Fin N, (σ j).Holds (fun z => G z j) (c j))
    (hH' : ∀ e : Fin Xs.length, (τ e).Holds (fun z => H z e) (d e)) :
    Tendsto (fun z => ∑ j, lam z j * G z j) (𝓝[>] 0)
      (𝓝 (∑ j : Fin N, (endFun (Bs.map Prod.fst) cv Xs σ (M + δ) q j : ℝ) * c j +
        ∑ e : Fin Xs.length, (endRow (Bs.map Prod.fst) cv Xs τ (M + δ) q e : ℝ) * d e)) := by
  have h1 (j : Fin N) := tendsto_list (L := Bs) fun B hB =>
    B.1.tendsto_fun hc (h B hB) hD j.2 (hp B hB j j.2) (hG j)
  have h2 (e : Fin Xs.length) := tendsto_list (L := Bs) fun B hB =>
    B.1.tendsto_row hc (h B hB) hD e (hH' e)
  have key := (tendsto_finsetSum univ fun j _ => h1 j).add (tendsto_finsetSum univ fun e _ => h2 e)
  have hs {α : Type} (L : List α) (f : α → ℚ) (y : ℝ) :
      (L.map fun a => (f a : ℝ) * y).sum = ((L.map f).sum : ℚ) * y := by
    induction L with
    | nil => simp
    | cons a L ih => simp [ih, add_mul]
  simp only [hs] at key
  simp only [endFun, endRow, List.map_map]
  refine key.congr' ?_
  filter_upwards [hl, hH] with z h3 h4
  simp only [List.sum_map_mul_right, h3]
  have h5 (e : Fin Xs.length) : (Bs.map fun B => B.1.om M z e).sum * evp Xs[e].1 (x z) * H z e =
      ∑ j : Fin N, (Bs.map fun B => B.1.om M z e * evp (Xs[e].get j) (x z)).sum * G z j := by
    rw [mul_assoc, h4 e, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [List.sum_map_mul_right, mul_assoc]
  have h6 (j : Fin N) : (Bs.map fun B => B.1.row B.2 z j - ∑ e : Fin Xs.length,
      B.1.om M z e * evp (Xs[e].get j) (x z)).sum = (Bs.map fun B => B.1.row B.2 z j).sum -
        ∑ e : Fin Xs.length, (Bs.map fun B => B.1.om M z e * evp (Xs[e].get j) (x z)).sum := by
    clear h hp hl hH hG hH' h1 h2 key h3 h4 h5
    induction Bs with
    | nil => simp
    | cons B Bs ih => simp only [List.map_cons, List.sum_cons, ih, sum_add_distrib]; ring
  simp only [h5, h6, sub_mul, sum_sub_distrib, sum_mul]
  rw [sum_comm, sub_add_cancel]

end

end

end QED.FourLoop.Passage.Leg
