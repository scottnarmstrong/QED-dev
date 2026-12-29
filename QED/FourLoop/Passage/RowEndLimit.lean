/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowEndTest
public import QED.FourLoop.Passage.RowLimit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The limit of a row at an end, if it exists

The test of `RowEndTest` proves that the product of a row with the functions has a limit. Here the
limit is known to exist, since the residual of the row is bounded. Then less has to be tested: a
function may be a constant `c j` plus a function with a bound `C * z ^ (p / q)`, and the weights of
the constants may have powers of the logarithm, and poles of an order less than `p / q`. In the sum
of all constants with their weights these terms cancel, since the limit exists; this is not
tested.

* `HasCon f v`: up to a function that tends to zero, `f` is a finite sum of the functions
  `z ^ k * log z ^ b`, and the constant term is `v`; `HasCon.unique`: then `v` is the limit, if
  there is one;
* `EndBlock.conVal`: the constant term of the weight of the function `j`;
* `limit_row_end`: **the limit of the row** is the sum of the constants with these weights.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Polynomial Finset Filter Topology

noncomputable section

/-! ### Constant terms -/

/-- Up to a function that tends to zero, `f` is a finite sum of functions `z ^ k * log z ^ b`, and
`v` is the coefficient of the constant function. -/
def HasCon (f : ℝ → ℝ) (v : ℝ) : Prop := ∃ l : List ((ℝ × ℕ) × ℝ),
  Tendsto (fun z => f z - (l.map fun u => u.2 * powLog u.1 z).sum) (𝓝[>] 0) (𝓝 0) ∧
    v = (l.map fun u => if u.1.1 = 0 ∧ u.1.2 = 0 then u.2 else 0).sum

namespace HasCon

variable {f g : ℝ → ℝ} {v w L : ℝ}

/-- **The constant term is the limit**, if there is one. -/
theorem unique (h : HasCon f v) (hL : Tendsto f (𝓝[>] 0) (𝓝 L)) : L = v := by
  obtain ⟨l, h1, rfl⟩ := h
  have h2 := limit_eq_sum (I := univ) (k := fun i : Fin l.length => l[i].1.1)
    (b := fun i => l[i].1.2) (d := fun i => l[i].2) hL (by
      refine h1.congr fun z => ?_
      rw [← Fin.sum_univ_fun_getElem l fun u => u.2 * powLog u.1 z]
      rfl)
  rw [h2, ← Fin.sum_univ_fun_getElem l fun u => if u.1.1 = 0 ∧ u.1.2 = 0 then u.2 else 0]
  rfl

/-- A function that tends to zero has the constant term `0`. -/
theorem of_tendsto (h : Tendsto f (𝓝[>] 0) (𝓝 0)) : HasCon f 0 := ⟨[], by simpa using h, by simp⟩

/-- The function `d * powLog q` has the constant term `d` if `q = (0, 0)`, and `0` otherwise. -/
theorem powLog (q : ℝ × ℕ) (d : ℝ) :
    HasCon (fun z => d * powLog q z) (if q.1 = 0 ∧ q.2 = 0 then d else 0) :=
  ⟨[(q, d)], by simp, by simp⟩

/-- The constant term of a sum of two functions is the sum of their constant terms. -/
theorem add (h : HasCon f v) (h' : HasCon g w) : HasCon (fun z => f z + g z) (v + w) := by
  obtain ⟨l, h1, rfl⟩ := h
  obtain ⟨l', h2, rfl⟩ := h'
  refine ⟨l ++ l', ?_, by simp⟩
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun z => ?_
  rw [List.map_append, List.sum_append]
  ring

/-- Multiplying a function by a constant `c` multiplies its constant term by `c`. -/
theorem const_mul (h : HasCon f v) (c : ℝ) : HasCon (fun z => c * f z) (c * v) := by
  obtain ⟨l, h1, rfl⟩ := h
  refine ⟨l.map fun u => (u.1, c * u.2), ?_, ?_⟩
  · have h3 := h1.const_mul c
    rw [mul_zero] at h3
    refine h3.congr fun z => ?_
    rw [mul_sub, ← List.sum_map_mul_left, List.map_map]
    simp only [Function.comp_def, mul_assoc]
  · rw [← List.sum_map_mul_left, List.map_map]
    simp only [Function.comp_def, mul_ite, mul_zero]

/-- Multiplying a function by a constant `c` on the right multiplies its constant term by `c`. -/
theorem mul_const (h : HasCon f v) (c : ℝ) : HasCon (fun z => f z * c) (v * c) := by
  simpa only [mul_comm] using h.const_mul c

/-- Two functions that agree near `0` on the right have the same constant term. -/
theorem congr (h : HasCon f v) (hg : f =ᶠ[𝓝[>] 0] g) : HasCon g v := by
  obtain ⟨l, h1, h2⟩ := h
  refine ⟨l, h1.congr' ?_, h2⟩
  filter_upwards [hg] with z hz
  rw [hz]

/-- The constant term of a sum of functions over a list is the sum of their constant terms. -/
theorem list_sum {α : Type*} {F : α → ℝ → ℝ} {V : α → ℝ} : ∀ {l : List α},
    (∀ a ∈ l, HasCon (F a) (V a)) → HasCon (fun z => (l.map fun a => F a z).sum) (l.map V).sum
  | [], _ => of_tendsto (by simp)
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    simpa using h1.add (list_sum h2)

/-- The constant term of a finite sum of functions is the sum of their constant terms. -/
theorem sum {α : Type*} {F : α → ℝ → ℝ} {V : α → ℝ} (s : Finset α)
    (h : ∀ a ∈ s, HasCon (F a) (V a)) : HasCon (fun z => ∑ a ∈ s, F a z) (∑ a ∈ s, V a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_tendsto (by simp)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun b hb => h b (mem_insert_of_mem hb))

end HasCon

/-- The constant term of a polynomial with its factors. -/
theorem hasCon_term (s a m T : ℕ) (hT : 0 < T) (P : ℕ → ℤ[X]) :
    HasCon (fun z => z ^ (-(m : ℝ)) * ∑ t ∈ range T, fac s a t z * aeval z (P t))
      (if s % 2 = 0 ∧ s / 2 ≤ a + m then (P 0).coeff (a + m - s / 2) else 0 : ℤ) := by
  have h1 (t i : ℕ) := HasCon.powLog (((i : ℝ) + s / 2 - a - m, t)) ((P t).coeff i)
  have h2 := HasCon.sum (range T) fun t _ => HasCon.sum (range ((P t).natDegree + 1)) fun i _ =>
    h1 t i
  have h3 : ∑ t ∈ range T, ∑ i ∈ range ((P t).natDegree + 1),
      (if (i : ℝ) + s / 2 - a - m = 0 ∧ t = 0 then ((P t).coeff i : ℝ) else 0) =
        ((if s % 2 = 0 ∧ s / 2 ≤ a + m then (P 0).coeff (a + m - s / 2) else 0 : ℤ) : ℝ) := by
    have h4 (i : ℕ) : (i : ℝ) + s / 2 - a - m = 0 ↔ 2 * i + s = 2 * (a + m) := by
      rw [← Nat.cast_inj (R := ℝ)]
      push_cast
      constructor <;> intro h <;> linarith
    rw [sum_eq_single 0 (fun t _ ht => by simp [ht]) fun h => absurd (mem_range.2 hT) h]
    simp only [h4, and_true]
    split_ifs with h5
    · by_cases h6 : a + m - s / 2 < (P 0).natDegree + 1
      · rw [sum_eq_single (a + m - s / 2) (fun i _ hi => ite_eq_right (by omega))
          fun h => absurd (mem_range.2 h6) h, ite_eq_left (by omega)]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero]
        exact sum_eq_zero fun i hi => ite_eq_right (by have := mem_range.1 hi; omega)
    · rw [Int.cast_zero]
      exact sum_eq_zero fun i _ => ite_eq_right (by omega)
  rw [h3] at h2
  refine h2.congr ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz : 0 < z := hz
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [aeval_eq_sum_range, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h5 : √z ^ s = z ^ ((s : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hz.le]
    congr 1; ring
  rw [Passage.powLog, Real.rpow_sub hz, Real.rpow_sub hz, Real.rpow_add hz, fac, abs_of_pos hz, h5,
    Real.rpow_neg hz.le]
  simp only [Real.rpow_natCast, zsmul_eq_mul]
  field_simp

/-! ### The weight of a function -/

section

variable {B : EndBlock} {cv : List ℤ → List ℤ} {Xs : List Further} {σ τ : ℕ → Size}
  {N M D δ q : ℕ} {x : ℝ → ℝ} {p : ℕ → ℕ → ℤ[X]}

/-- The weight of the function `j` in a block, after the multiples of the further rows. -/
def EndBlock.weight (B : EndBlock) (Xs : List Further) (M : ℕ) (x : ℝ → ℝ) (p : ℕ → ℕ → ℤ[X])
    (z : ℝ) (j : ℕ) : ℝ :=
  B.row p z j - ∑ e : Fin Xs.length, B.om M z e * evp (Xs[e].get j) (x z)

/-- For `z > 0` the weight of the function `j` is a constant times `z ^ (-(M + δ))` times a sum,
over `t < B.T`, of the factors of the block times the polynomials `EndBlock.diffPol`. -/
theorem EndBlock.weight_eq (hc : Conv cv D q δ x) (hden : 0 < B.den) {j : ℕ} (hde : 0 < B.de j)
    (hD : furtherDeg Xs D = true) {z : ℝ} (hz : 0 < z) : B.weight Xs M x p z j =
      (B.den * 2 ^ B.P * B.de j * q : ℝ)⁻¹ * (z ^ (-((M + δ : ℕ) : ℝ)) * ∑ t ∈ range B.T,
        fac B.s B.a t z * aeval z (B.diffPol (M + δ + B.E j) q j (p j t)
          (comb cv (fun X => X.get j) t Xs B.w))) := by
  have h2 : (B.den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
  have h3 : (B.de j : ℝ) ≠ 0 := by exact_mod_cast hde.ne'
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast hc.pos.ne'
  have hX (e : Fin Xs.length) : (Xs[e].get j).length ≤ D + 1 := by
    have h7 := (List.all_eq_true.1 hD) _ (List.getElem_mem e.2)
    rw [Bool.and_eq_true, List.all_eq_true] at h7
    exact Further.length_get (fun p hp => Nat.le_of_ble_eq_true (h7.2 p hp)) j
  simp only [EndBlock.weight, fun e : Fin Xs.length => hc.eq _ (hX e) z hz, EndBlock.om,
    EndBlock.row, EndBlock.diffPol, polL_comb, map_sub, map_mul, map_sum, map_pow, aeval_X,
    eq_intCast, map_intCast, mul_sub, sum_sub_distrib]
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
    linear_combination (-(B.den * 2 ^ B.P * B.de j * q : ℝ)⁻¹ * (B.den * B.nu j * q) *
      (fac B.s B.a t z * z ^ B.E j * aeval z (p j t))) * e1
  · simp only [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun e _ => ?_
    rw [e2]
    push_cast
    field_simp

/-- The number of the coefficient of the constant term. -/
def EndBlock.conNum (B : EndBlock) (m : ℕ) : ℕ := B.a + m - B.s / 2

/-- There is a constant term in the block: the power of the square root is even, and the pole is
large enough. -/
def EndBlock.hasC (B : EndBlock) (m : ℕ) : Bool :=
  Nat.beq (Nat.mod B.s 2) 0 && Nat.ble (B.s / 2) (B.a + m)

/-- The coefficients of the row that are used, if also the constant term of the weight of the
functions with `con j = true` is needed. For these functions the last of them is stored. -/
def EndBlock.tgtC (B : EndBlock) (cv : List ℤ → List ℤ) (Xs : List Further) (σ : ℕ → Size)
    (con : ℕ → Bool) (m q : ℕ) (j t : ℕ) : List ℤ :=
  bif con j && B.hasC m && Nat.beq t 0 then
    B.first (m + B.E j) q (B.conNum m + 1) true j t (comb cv (fun X => X.get j) t Xs B.w)
  else B.tgt cv Xs σ m q j t

/-- The constant term of the weight of the function `j`. -/
def EndBlock.conVal (B : EndBlock) (cv : List ℤ → List ℤ) (Xs : List Further) (σ : ℕ → Size)
    (con : ℕ → Bool) (m q : ℕ) (j : ℕ) : ℚ :=
  bif con j && B.hasC m then B.diff (m + B.E j) q j (B.tgtC cv Xs σ con m q j 0)
    (comb cv (fun X => X.get j) 0 Xs B.w) (B.conNum m) / (B.den * 2 ^ B.P * B.de j * q) else 0

/-- For a function with a constant term: its size without the constant is a bound, and the
coefficients which have to vanish come before the constant term. -/
def EndBlock.conTest (B : EndBlock) (σ : ℕ → Size) (con : ℕ → Bool) (m N : ℕ) : Bool :=
  allBelow (fun j => bif con j && B.hasC m then
    Size.rec (fun _ _ => true) (fun _ => false) (B.size σ j) &&
      Nat.ble ((B.size σ j).num B.s B.a m) (B.conNum m) else true) N

/-- The coefficients of the test are among those which are known. -/
theorem EndBlock.tgt_of_tgtC {con : ℕ → Bool} {m j : ℕ} (h : B.conTest σ con m N = true)
    (hj : j < N) {r : ℤ[X]} {t : ℕ} (hr : ∀ i < (B.tgtC cv Xs σ con m q j t).length,
      r.coeff i = (B.tgtC cv Xs σ con m q j t).getD i 0) :
    ∀ i < (B.tgt cv Xs σ m q j t).length, r.coeff i = (B.tgt cv Xs σ m q j t).getD i 0 := by
  have h1 := allBelow_sound h j hj
  rw [EndBlock.tgtC] at hr
  cases hc : con j && B.hasC m with
  | false => rw [hc] at hr; exact hr
  | true =>
    rw [hc, Bool.cond_true, Bool.and_eq_true] at h1
    obtain ⟨h1, h2⟩ := h1
    have h2 := Nat.le_of_ble_eq_true h2
    cases ht : Nat.beq t 0 with
    | false => rw [hc, ht] at hr; exact hr
    | true =>
      rw [hc, ht] at hr
      intro i hi
      rw [EndBlock.length_tgt] at hi
      rw [EndBlock.tgt] at *
      generalize B.size σ j = S at h1 h2 hi ⊢
      cases S with
      | lim k => exact absurd h1 Bool.false_ne_true
      | bd a b =>
        change i < Size.num (.bd a b) B.s B.a m - (m + B.E j) at hi
        have h3 : i < B.conNum m + 1 - (m + B.E j) := by omega
        have h4 := hr i (by simpa [EndBlock.first] using h3)
        rw [h4]
        have h5 : Nat.beq (Nat.succ i) (B.conNum m + 1 - (m + B.E j)) = false :=
          Bool.eq_false_iff.2 fun h' => by have := Nat.eq_of_beq_eq_true h'; omega
        simp only [Bool.and_self, Bool.cond_true, EndBlock.first, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range h3, Size.cnt, List.getElem?_range hi,
          Option.map_some, Option.getD_some, h5, Bool.and_false, Bool.false_and, Bool.cond_false]

/-- **The constant term of the weight of a function in a block.** -/
theorem EndBlock.hasCon_weight (hc : Conv cv D q δ x) (h : B.test cv Xs σ τ N M δ q = true)
    (hD : furtherDeg Xs D = true) {con : ℕ → Bool} {j : ℕ} (hj : j < N) (hcon : con j = true)
    (hp : ∀ t < B.T, ∀ i < (B.tgtC cv Xs σ con (M + δ) q j t).length,
      (p j t).coeff i = (B.tgtC cv Xs σ con (M + δ) q j t).getD i 0) :
    HasCon (fun z => B.weight Xs M x p z j) (B.conVal cv Xs σ con (M + δ) q j) := by
  simp only [EndBlock.test, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩ := h
  have h1 := Nat.blt_eq.mp h1
  have key := (hasCon_term B.s B.a (M + δ) B.T h1 fun t => B.diffPol (M + δ + B.E j) q j (p j t)
    (comb cv (fun X => X.get j) t Xs B.w)).const_mul (B.den * 2 ^ B.P * B.de j * q : ℝ)⁻¹
  have h4 : (B.conVal cv Xs σ con (M + δ) q j : ℝ) = (B.den * 2 ^ B.P * B.de j * q : ℝ)⁻¹ *
      ((if B.s % 2 = 0 ∧ B.s / 2 ≤ B.a + (M + δ) then (B.diffPol (M + δ + B.E j) q j (p j 0)
        (comb cv (fun X => X.get j) 0 Xs B.w)).coeff (B.a + (M + δ) - B.s / 2)
          else 0 : ℤ) : ℝ) := by
    have h5 : B.hasC (M + δ) = true ↔ B.s % 2 = 0 ∧ B.s / 2 ≤ B.a + (M + δ) := by
      rw [EndBlock.hasC, Bool.and_eq_true]
      exact and_congr ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩ (iff_of_eq Nat.ble_eq)
    rw [EndBlock.conVal, hcon, Bool.true_and]
    cases h6 : B.hasC (M + δ) with
    | false =>
      rw [ite_eq_right fun h => by rw [h5.2 h] at h6; exact absurd h6 (by decide)]
      simp
    | true =>
      rw [ite_eq_left (h5.1 h6), Bool.cond_true, ← EndBlock.conNum]
      have h7 : B.tgtC cv Xs σ con (M + δ) q j 0 = B.first (M + δ + B.E j) q
          (B.conNum (M + δ) + 1) true j 0 (comb cv (fun X => X.get j) 0 Xs B.w) := by
        rw [EndBlock.tgtC, hcon, h6]; rfl
      rw [← EndBlock.coeff_diffPol (n := B.conNum (M + δ) + 1)
        (by rw [h7]; simp [EndBlock.first]) (hp 0 h1) (Nat.lt_succ_self _)]
      push_cast
      ring
  rw [h4]
  refine key.congr ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (EndBlock.weight_eq hc (Nat.blt_eq.mp h2) (Nat.blt_eq.mp (allBelow_sound h3 j hj)) hD
    hz).symm

/-! ### All blocks -/

/-- The weight of the constant `j` in the limit of the row. -/
def endCon (Bs : List EndBlock) (cv : List ℤ → List ℤ) (Xs : List Further) (σ : ℕ → Size)
    (con : ℕ → Bool) (m q : ℕ) (j : ℕ) : ℚ := (Bs.map fun B => B.conVal cv Xs σ con m q j).sum

/-- **The limit of the row at an end, if it exists.** The variable of the leg is `z → 0`, and the
point is `x z`. The functions with `con j = true` are a constant `c j` plus a function with the
size `σ j`; the other functions have the size `σ j`, and the further rows `H e` have the sizes
`τ e`. If the product of the row with the functions has a limit, then this limit is the sum of the
constants with the weights `endCon`. The coefficients of logarithms in front of the constants are
not tested. -/
theorem limit_row_end {Bs : List (EndBlock × (ℕ → ℕ → ℤ[X]))} (hc : Conv cv D q δ x)
    (h : ∀ B ∈ Bs, B.1.test cv Xs σ τ N M δ q = true) (hD : furtherDeg Xs D = true)
    {con : ℕ → Bool} (hC : ∀ B ∈ Bs, B.1.conTest σ con (M + δ) N = true)
    (hp : ∀ B ∈ Bs, ∀ j < N, ∀ t < B.1.T,
      ∀ i < (B.1.tgtC cv Xs σ con (M + δ) q j t).length,
        (B.2 j t).coeff i = (B.1.tgtC cv Xs σ con (M + δ) q j t).getD i 0)
    {lam G : ℝ → Fin N → ℝ} {H : ℝ → Fin Xs.length → ℝ} {c : Fin N → ℝ}
    (hl : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ j, lam z j = (Bs.map fun B => B.1.row B.2 z j).sum)
    (hH : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ e, evp Xs[e].1 (x z) * H z e =
      ∑ j : Fin N, evp (Xs[e].get j) (x z) * G z j)
    (hG : ∀ j : Fin N, (σ j).Holds (fun z => G z j - if con j then c j else 0) 0)
    (hH' : ∀ e : Fin Xs.length, (τ e).Holds (fun z => H z e) 0) {L : ℝ}
    (hL : Tendsto (fun z => ∑ j, lam z j * G z j) (𝓝[>] 0) (𝓝 L)) :
    L = ∑ j : Fin N, (endCon (Bs.map Prod.fst) cv Xs σ con (M + δ) q j : ℝ) *
      if con j then c j else 0 := by
  have h1 (j : Fin N) := HasCon.list_sum (l := Bs) fun B hB => HasCon.of_tendsto (by
    simpa only [mul_zero] using B.1.tendsto_fun hc (h B hB) hD j.2
      (fun t ht => EndBlock.tgt_of_tgtC (hC B hB) j.2 (hp B hB j j.2 t ht)) (hG j))
  have h2 (e : Fin Xs.length) := HasCon.list_sum (l := Bs) fun B hB => HasCon.of_tendsto (by
    simpa only [mul_zero] using B.1.tendsto_row hc (h B hB) hD e (hH' e))
  have h3 (j : Fin N) : HasCon (fun z => (Bs.map fun B => B.1.weight Xs M x B.2 z j).sum *
      if con j then c j else 0) ((endCon (Bs.map Prod.fst) cv Xs σ con (M + δ) q j : ℝ) *
        if con j then c j else 0) := by
    cases hj : con j with
    | false => simpa using HasCon.of_tendsto (f := fun _ => 0) tendsto_const_nhds
    | true =>
      have h4 := HasCon.list_sum (l := Bs) fun B hB =>
        B.1.hasCon_weight hc (h B hB) hD j.2 hj (hp B hB j j.2)
      have h5 : (endCon (Bs.map Prod.fst) cv Xs σ con (M + δ) q j : ℝ) =
          (Bs.map fun B => (B.1.conVal cv Xs σ con (M + δ) q j : ℝ)).sum := by
        rw [endCon, List.map_map, Rat.cast_list_sum, List.map_map]; rfl
      rw [h5]
      exact h4.mul_const _
  have key := ((HasCon.sum univ fun j _ => h1 j).add (HasCon.sum univ fun e _ => h2 e)).add
    (HasCon.sum univ fun j _ => h3 j)
  simp only [List.map_const', List.sum_replicate, smul_zero, sum_const_zero, add_zero,
    zero_add] at key
  refine (key.congr ?_).unique hL
  filter_upwards [hl, hH] with z h4 h5
  have h6 (e : Fin Xs.length) : (Bs.map fun B => B.1.om M z e).sum * evp Xs[e].1 (x z) * H z e =
      ∑ j : Fin N, (Bs.map fun B => B.1.om M z e).sum * evp (Xs[e].get j) (x z) * G z j := by
    rw [mul_assoc, h5 e, mul_sum]
    exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  have h7 (j : Fin N) : (Bs.map fun B => B.1.row B.2 z j - ∑ e : Fin Xs.length,
      B.1.om M z e * evp (Xs[e].get j) (x z)).sum = (Bs.map fun B => B.1.row B.2 z j).sum -
        ∑ e : Fin Xs.length, (Bs.map fun B => B.1.om M z e * evp (Xs[e].get j) (x z)).sum := by
    clear h hC hp hl hH hG hH' h1 h2 h3 key h4 h5 h6 hL
    induction Bs with
    | nil => simp
    | cons B Bs ih => simp only [List.map_cons, List.sum_cons, ih, sum_add_distrib]; ring
  simp only [EndBlock.weight, List.sum_map_mul_right, h7]
  rw [add_right_comm, ← sum_add_distrib]
  simp only [← mul_add, sub_add_cancel, h6, h4]
  simp only [sub_mul, sum_sub_distrib, sum_mul]
  rw [sum_comm, sub_add_cancel]

end

end

end QED.FourLoop.Passage.Leg
