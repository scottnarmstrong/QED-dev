/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The polynomials of the residual

`resPol` is the polynomial whose value at `2 ^ w` the program computes. If the test of a leg is
true, then its coefficients are bounded by the stored powers of `2`, and the first ones vanish
(`resPol_bound`).
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Polynomial Finset
open QED.Quadrature.ComplexPanel (bindN bindN_eq)
open QED.Quadrature.Residual (test test_sound)

noncomputable section

theorem getD_of_lt {α : Type} (d : α) (l : List α) {n : ℕ} (hn : n < l.length) :
    l.getD n d = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]; rfl

theorem getD_mem {α : Type} (d : α) (l : List α) {n : ℕ} (hn : n < l.length) : l.getD n d ∈ l := by
  rw [getD_of_lt d l hn]; exact List.getElem_mem hn

/-! ### Bounds of coefficients -/

/-- All coefficients of `p` are at most `A` in absolute value. -/
def CfLe (p : ℤ[X]) (A : ℕ) : Prop := ∀ k, |p.coeff k| ≤ A

/-- Multiplication with `q` increases the largest coefficient at most by the factor `B`. -/
def MulLe (q : ℤ[X]) (B : ℕ) : Prop := ∀ (p : ℤ[X]) (A : ℕ), CfLe p A → CfLe (p * q) (A * B)

theorem CfLe.mono {p : ℤ[X]} {A B : ℕ} (h : CfLe p A) (hAB : A ≤ B) : CfLe p B :=
  fun k => (h k).trans (by exact_mod_cast hAB)

theorem CfLe.zero (A : ℕ) : CfLe 0 A := fun k => by simp

theorem CfLe.add {p q : ℤ[X]} {A B : ℕ} (hp : CfLe p A) (hq : CfLe q B) : CfLe (p + q) (A + B) :=
  fun k => by
    rw [coeff_add]; push_cast
    exact (abs_add_le _ _).trans (add_le_add (hp k) (hq k))

theorem CfLe.sum {ι : Type} (s : Finset ι) {f : ι → ℤ[X]} {B : ι → ℕ}
    (h : ∀ c ∈ s, CfLe (f c) (B c)) : CfLe (∑ c ∈ s, f c) (∑ c ∈ s, B c) := fun k => by
  rw [finsetSum_coeff]; push_cast
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c hc => h c hc k)

theorem MulLe.mono {q : ℤ[X]} {B B' : ℕ} (h : MulLe q B) (hB : B ≤ B') : MulLe q B' :=
  fun p A hp => (h p A hp).mono (Nat.mul_le_mul_left A hB)

theorem MulLe.zero (B : ℕ) : MulLe 0 B := fun p A _ => by rw [mul_zero]; exact CfLe.zero _

theorem MulLe.C (a : ℤ) : MulLe (C a) a.natAbs := fun p A hp k => by
  rw [coeff_mul_C, abs_mul, Nat.cast_mul, Int.natCast_natAbs]
  exact mul_le_mul_of_nonneg_right (hp k) (abs_nonneg _)

theorem MulLe.X : MulLe X 1 := fun p A hp k => by
  rcases k with _ | k
  · simp
  · rw [coeff_mul_X, mul_one]; exact hp k

theorem MulLe.add {q r : ℤ[X]} {B B' : ℕ} (hq : MulLe q B) (hr : MulLe r B') :
    MulLe (q + r) (B + B') := fun p A hp => by
  rw [mul_add, mul_add]; exact (hq p A hp).add (hr p A hp)

theorem MulLe.mul {q r : ℤ[X]} {B B' : ℕ} (hq : MulLe q B) (hr : MulLe r B') :
    MulLe (q * r) (B * B') := fun p A hp => by
  rw [← mul_assoc, ← mul_assoc]; exact hr _ _ (hq p A hp)

theorem MulLe.pow {q : ℤ[X]} {B : ℕ} (hq : MulLe q B) : ∀ n, MulLe (q ^ n) (B ^ n)
  | 0 => fun p A hp => by simpa using hp
  | n + 1 => by rw [pow_succ, pow_succ]; exact (hq.pow n).mul hq

theorem MulLe.sum {ι : Type} (s : Finset ι) {f : ι → ℤ[X]} {B : ι → ℕ}
    (h : ∀ c ∈ s, MulLe (f c) (B c)) : MulLe (∑ c ∈ s, f c) (∑ c ∈ s, B c) := fun p A hp => by
  rw [mul_sum, mul_sum]; exact CfLe.sum s fun c hc => h c hc p A hp

/-! ### Polynomials with given values -/

/-- The polynomial with the coefficients `l`, in which `g (i + k)` takes the place of the power
`k`. -/
def pol (g : ℕ → ℤ[X]) (i : ℕ) (l : List ℤ) : ℤ[X] :=
  ∑ k ∈ range l.length, C (l.getD k 0) * g (i + k)

/-- The sum of the absolute values. -/
def absSum (l : List ℤ) : ℕ := List.rec 0 (fun c _ ih => Nat.add (Int.natAbs c) ih) l

theorem absSum_eq (l : List ℤ) : absSum l = ∑ k ∈ range l.length, (l.getD k 0).natAbs := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.length_cons, sum_range_succ', show absSum (c :: l) = c.natAbs + absSum l from rfl, ih,
      add_comm]
    simp

theorem sumAbs_eq (ls : List (List ℤ)) :
    sumAbs ls = ∑ c ∈ range ls.length, absSum (ls.getD c []) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.length_cons, sum_range_succ', show sumAbs (l :: ls) = absSum l + sumAbs ls from rfl,
      ih, add_comm]
    simp

variable {g : ℕ → ℤ[X]} {Y : List ℕ} {D y w : ℕ}

theorem dot_drop {i : ℕ} {l : List ℤ} (hY : Y.length = D + 1)
    (hg : ∀ k ≤ D, ((Y.getD k 0 : ℕ) : ℤ) = (g k).eval (2 ^ w)) (hl : l.length ≤ Y.length - i) :
    dot l (Y.drop i) = (pol g i l).eval (2 ^ w) := by
  have h : ∀ (l : List ℤ) (Z : List ℕ), dot l Z =
      ∑ k ∈ range l.length, l.getD k 0 * ((Z.getD k 0 : ℕ) : ℤ) := by
    intro l
    induction l with
    | nil => intro Z; simp [dot]
    | cons c l ih =>
      intro Z
      cases Z with
      | nil => simp [dot]
      | cons z Z =>
        rw [List.length_cons, sum_range_succ']
        have h := ih Z
        simp only [dot] at h
        simp only [dot, List.zip_cons_cons, List.map_cons, List.sum_cons, h, List.getD_cons_succ,
          List.getD_cons_zero]
        ring
  rw [h, pol, eval_finsetSum]
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.1 hk
  rw [getD_drop, hg _ (by omega), eval_mul, eval_C]

theorem pol_mulLe {i : ℕ} {l : List ℤ} (hg : ∀ k ≤ D, MulLe (g k) y) (hl : l.length ≤ D + 1 - i) :
    MulLe (pol g i l) (absSum l * y) := by
  rw [absSum_eq, sum_mul]
  refine MulLe.sum _ fun k hk => ?_
  have := mem_range.1 hk
  exact (MulLe.C _).mul (hg _ (by omega))

/-! ### The polynomials of a leg -/

variable {W : ITree (Fn (List (List ℕ)))} {M low v : ℕ}

/-- The polynomial for the function `i`, the power `t` of the logarithm and the order `n`. -/
def legPol (w M low : ℕ) (W : ITree (Fn (List (List ℕ)))) (i t n : ℕ) : ℤ[X] :=
  upol w M low (num low (W.get i).u t n)

theorem legPol_of_length {i t n : ℕ} (h : (W.get i).u.length ≤ t) :
    legPol w M low W i t n = 0 := by
  have h1 : num low (W.get i).u t n = low := by
    simp [num, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rw [legPol, h1, upol_self]

theorem legPol_of_order {i t n : ℕ} (h : ∀ l ∈ (W.get i).u, l.length ≤ n) :
    legPol w M low W i t n = 0 := by
  have h1 : num low (W.get i).u t n = low := by
    unfold num
    by_cases ht : t < (W.get i).u.length
    · rw [getD_of_lt _ _ ht, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (h _ (List.getElem_mem ht))]
      rfl
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 ht)]
  rw [legPol, h1, upol_self]

theorem fits_num {i t n : ℕ} (hl : Fits w v M low)
    (hW : ∀ i, ∀ us ∈ (W.get i).u, ∀ x ∈ us, Fits w v M x) :
    Fits w v M (num low (W.get i).u t n) := by
  unfold num
  by_cases ht : t < (W.get i).u.length
  · rw [getD_of_lt _ _ ht]
    by_cases hn : n < ((W.get i).u[t]).length
    · rw [getD_of_lt _ _ hn]
      exact hW i _ (List.getElem_mem ht) _ (List.getElem_mem hn)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hn)]
      exact hl
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 ht)] using hl

/-- What the polynomials of the residual depend on besides the polynomials of the leg: the
polynomials `g` for the powers of the variable, the factors `A`, `h`, `s` of the derivative, the
factors `BT`, `BE` of the derivative of the leading coefficients and of the entries, and the
coefficients `der` of this derivative. -/
structure Geo where
  /-- the powers of the variable -/
  g : ℕ → ℤ[X]
  /-- a bound of the degrees -/
  D : ℕ
  /-- the factor of the derivative -/
  A : ℕ
  /-- the common denominator of the exponents -/
  h : ℕ
  /-- the exponent, times `h` -/
  s : ℤ
  /-- the factor of the derivative of the leading coefficients -/
  BT : ℤ[X]
  /-- the factor of the entries -/
  BE : ℤ[X]
  /-- the coefficients of the derivative -/
  der : ℕ → List ℤ → List ℤ

/-- The polynomial for a leading coefficient of the function `j`. -/
def Geo.e (G : Geo) (W : ITree (Fn (List (List ℕ)))) (j : ℕ) (l : List ℤ) : ℤ[X] :=
  pol G.g (G.D + (W.get j).a - (W.get j).q) l

/-- The polynomial for the derivative of a leading coefficient. -/
def Geo.e' (G : Geo) (W : ITree (Fn (List (List ℕ)))) (j : ℕ) (l : List ℤ) : ℤ[X] :=
  G.e W j (G.der ((W.get j).q - (W.get j).a) l)

/-- The polynomial for the entry `(i, j)`. -/
def Geo.m (G : Geo) (W : ITree (Fn (List (List ℕ)))) (i j : ℕ) (l : List ℤ) : ℤ[X] :=
  pol G.g (G.D + (W.get j).a + 1 - (W.get i).q) l

/-- **The polynomial of the residual** for the function `j`, the power `t` of the logarithm, and the
order `b`. Here `U i t n` are the polynomials of the row. -/
def resPol (G : Geo) (W : ITree (Fn (List (List ℕ)))) (U : ℕ → ℕ → ℕ → ℤ[X]) (c : Col)
    (j t b : ℕ) : ℤ[X] :=
  ∑ n ∈ range c.e.length,
    ((U j t (b + n) + X * derivative (U j t (b + n))) * (C ((G.A * G.h : ℕ) : ℤ) *
        G.e W j (c.e.getD n [])) +
      U j t (b + n) * (C (G.A * (G.s + (G.h * (W.get j).a : ℕ) - G.h)) * G.e W j (c.e.getD n []) +
        G.BT * G.e' W j (c.e.getD n [])) +
      U j (t + 1) (b + n) * (C (((t + 1) * (G.A * G.h) : ℕ) : ℤ) * G.e W j (c.e.getD n []))) +
    (c.ent.map fun p => ∑ n ∈ range p.2.length, U p.1 t (b + n) *
      (G.BE * G.m W p.1 j (p.2.getD n []))).sum

/-- The value at `2 ^ w` is the one of the program. -/
theorem eval_resPol {P : Par} {T : Kind} {s : ℤ} {s' M v T' : ℕ}
    {W : ITree (Fn (List (List ℕ)))} {j : ℕ} {c : Col} {G : Geo}
    (hY : Y.length = G.D + 1) (hg : ∀ k ≤ G.D, ((Y.getD k 0 : ℕ) : ℤ) = (G.g k).eval (2 ^ P.w))
    (hGA : G.A = T.A) (hGh : G.h = P.h) (hGs : G.s = s) (hGder : G.der = T.der)
    (hBT : G.BT.eval (2 ^ P.w) = T.B) (hBE : G.BE.eval (2 ^ P.w) = (P.bp : ℤ) - P.bn)
    (hT : M ≤ 2 ^ T') (hl : Fits P.w v M P.low)
    (hW : ∀ i, ∀ us ∈ (W.get i).u, ∀ x ∈ us, Fits P.w v M x)
    (h : ColumnOk P T G.D s s' Y W (masks P.w M T') j c) (t : ℕ) (ht : t < P.es.length)
    (b : ℕ) (hb : b < (W.get j).o) :
    ∃ p n : ℕ, test P.w (P.es[t].1 + (W.get j).k.getD b 0) P.n P.es[t].2 p n = true ∧
      (p : ℤ) - n = (resPol G W (legPol P.w M P.low W) c j t b).eval (2 ^ P.w) := by
  obtain ⟨p, n, h1, h2⟩ := h.comp t ht b hb
  refine ⟨p, n, h1, h2.trans ?_⟩
  have e1 (i t n : ℕ) : (legPol P.w M P.low W i t n).eval (2 ^ P.w) =
      (num P.low (W.get i).u t n : ℤ) - P.low := eval_upol hl (fits_num hl hW)
  have e2 (i t n : ℕ) : (legPol P.w M P.low W i t n +
      X * derivative (legPol P.w M P.low W i t n)).eval (2 ^ P.w) =
        (slopeL (num P.low (W.get i).u t n) (masks P.w M T') (num P.low (W.get i).u t n) : ℤ) -
          slopeL P.low (masks P.w M T') P.low := eval_upol_slope hT hl (fits_num hl hW)
  have e3 (n : ℕ) (hn : n < c.e.length) : (G.e W j (c.e.getD n [])).eval (2 ^ P.w) =
      dot (c.e.getD n []) (Y.drop (G.D + (W.get j).a - (W.get j).q)) :=
    (dot_drop hY hg (h.len_e _ (getD_mem _ _ hn))).symm
  have e4 (n : ℕ) (hn : n < c.e.length) : (G.e' W j (c.e.getD n [])).eval (2 ^ P.w) =
      dot (T.der ((W.get j).q - (W.get j).a) (c.e.getD n []))
        (Y.drop (G.D + (W.get j).a - (W.get j).q)) := by
    rw [Geo.e', hGder]
    exact (dot_drop hY hg (h.len_der _ (getD_mem _ _ hn))).symm
  have map {α : Type} (f : α → ℤ) (d : α) (l : List α) (n : ℕ) (hn : n < l.length) :
      (l.map f).getD n 0 = f (l.getD n d) := by
    rw [getD_of_lt 0 _ (by simpa using hn), List.getElem_map, getD_of_lt d l hn]
  rw [compVal, resPol, eval_add, eval_finsetSum]
  simp only [List.length_map, shifted]
  rw [← sum_add_distrib, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun n hn => ?_
    replace hn := mem_range.1 hn
    rw [map _ 0 _ n (by simpa using hn), map _ [] _ n hn, map _ [] _ n hn,
      map _ 0 _ n (by simpa using hn), map _ 0 _ n (by simpa using hn), map _ [] _ n hn]
    rw [eval_add, eval_add, eval_mul, e2, eval_mul, eval_mul, eval_mul, e1, e1, eval_add,
      eval_mul, eval_mul, eval_mul, eval_C, eval_C, eval_C, e3 n hn, e4 n hn, hBT, hGA, hGh, hGs]
    push_cast
    ring
  · have h3 : ∀ l : List (ℕ × List (List ℤ)), (∀ e ∈ l, e ∈ c.ent) →
        ((P.bp : ℤ) - P.bn) * ((l.map fun e => ((W.get e.1).u,
          e.2.map fun l => dot l (Y.drop (G.D + (W.get j).a + 1 - (W.get e.1).q)))).map fun e =>
            ∑ c ∈ range e.2.length, ((num P.low e.1 t (b + c) : ℤ) - P.low) * e.2.getD c 0).sum =
        ((l.map fun p => ∑ n ∈ range p.2.length, legPol P.w M P.low W p.1 t (b + n) *
          (G.BE * G.m W p.1 j (p.2.getD n []))).sum).eval (2 ^ P.w) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons e l ih =>
        intro hl'
        obtain ⟨h4, h5⟩ := List.forall_mem_cons.1 hl'
        simp only [List.map_cons, List.sum_cons, mul_add, eval_add]
        rw [ih h5, mul_sum, eval_finsetSum, List.length_map]
        congr 1
        refine sum_congr rfl fun n hn => ?_
        replace hn := mem_range.1 hn
        rw [map _ [] _ n hn, eval_mul, eval_mul, e1, hBE, Geo.m,
          ← dot_drop hY hg ((h.ent e h4).2 _ (getD_mem _ _ hn))]
        ring
    exact h3 c.ent fun _ h => h

/-! ### The bound of the coefficients -/

theorem cfLe_legPol {i t n : ℕ} (hl : Fits w v M low)
    (hW : ∀ i, ∀ us ∈ (W.get i).u, ∀ x ∈ us, Fits w v M x) :
    CfLe (legPol w M low W i t n) (2 ^ v) := fun k => by
  exact_mod_cast coeff_upol_le hl (fits_num hl hW) k

theorem cfLe_slope {p : ℤ[X]} {q : ℕ} (h : CfLe p q) (h0 : ∀ k, M ≤ k → p.coeff k = 0) :
    CfLe (p + X * derivative p) (M * q) := fun k => by
  have h1 : (p + X * derivative p).coeff k = (k + 1) * p.coeff k := by
    rcases k with _ | k
    · simp
    · rw [coeff_add, coeff_X_mul, coeff_derivative]; push_cast; ring
  rw [h1]
  by_cases hk : M ≤ k
  · rw [h0 k hk, mul_zero, abs_zero]; positivity
  · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (k : ℤ) + 1)]; push_cast
    exact mul_le_mul (by omega) (h k) (abs_nonneg _) (by positivity)

/-- The sum of the absolute values of the coefficients of the entries of a column. -/
def entSum (l : List (ℕ × List (List ℤ))) : ℕ :=
  List.rec 0 (fun p _ ih => Nat.add (sumAbs p.2) ih) l

theorem sumTest_sound {S : List Col} {m₁ m₂ : ℕ} (h : sumTest S m₁ m₂ = true) :
    ∀ c ∈ S, sumAbs c.e ≤ m₁ ∧ entSum c.ent ≤ m₂ := by
  induction S with
  | nil => simp
  | cons c S ih =>
    replace h : and (and (Nat.ble (sumAbs c.e) m₁) (Nat.ble (entSum c.ent) m₂))
      (sumTest S m₁ m₂) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    exact List.forall_mem_cons.2
      ⟨⟨Nat.le_of_ble_eq_true h.1.1, Nat.le_of_ble_eq_true h.1.2⟩, ih h.2⟩

theorem cfLe_resPol {G : Geo} {T s' r m₁ m₂ : ℕ} {Y : List ℕ} {P : Par} {K : Kind}
    {ms : List ℕ} {j : ℕ} {c : Col} (hY : Y.length = G.D + 1)
    (hg : ∀ k ≤ G.D, MulLe (G.g k) y) (hBT : MulLe G.BT r) (hBE : MulLe G.BE r)
    (hGh : G.h = P.h) (hGder : G.der = K.der)
    (hder : ∀ q ≤ G.D + 1, ∀ l : List ℤ, l.length ≤ G.D + 1 →
      absSum (G.der q l) ≤ (G.D + 1) * absSum l)
    (hl : Fits w v M low) (hW : ∀ i, ∀ us ∈ (W.get i).u, ∀ x ∈ us, Fits w v M x)
    (hlen : ∀ i, (W.get i).u.length ≤ T)
    (h : ColumnOk P K G.D G.s s' Y W ms j c) (h1 : sumAbs c.e ≤ m₁) (h2 : entSum c.ent ≤ m₂)
    (t : ℕ) (ht : t < T) (b : ℕ) :
    CfLe (resPol G W (legPol w M low W) c j t b) (2 ^ v * (y * (m₁ * (G.A * (s' + G.h * (M + T)) +
      r * (G.D + 1)) + r * m₂))) := by
  have hU (i t n : ℕ) := cfLe_legPol (i := i) (t := t) (n := n) hl hW
  have hE (l : List ℤ) (hl : l.length ≤ Y.length - (G.D + (W.get j).a - (W.get j).q)) :
      MulLe (G.e W j l) (absSum l * y) := pol_mulLe hg (hY ▸ hl)
  have hs : (G.A * (G.s + (G.h * (W.get j).a : ℕ) - G.h) : ℤ).natAbs ≤ G.A * (s' + G.h) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    refine Nat.mul_le_mul_left _ ?_
    have := h.s_le
    rw [hGh]; omega
  have hterm : ∀ n ∈ range c.e.length, CfLe
      ((legPol w M low W j t (b + n) + X * derivative (legPol w M low W j t (b + n))) *
          (C ((G.A * G.h : ℕ) : ℤ) * G.e W j (c.e.getD n [])) +
        legPol w M low W j t (b + n) * (C (G.A * (G.s + (G.h * (W.get j).a : ℕ) - G.h)) *
          G.e W j (c.e.getD n []) + G.BT * G.e' W j (c.e.getD n [])) +
        legPol w M low W j (t + 1) (b + n) * (C (((t + 1) * (G.A * G.h) : ℕ) : ℤ) *
          G.e W j (c.e.getD n [])))
      (2 ^ v * (y * ((G.A * (s' + G.h * (M + T)) + r * (G.D + 1)) *
        absSum (c.e.getD n [])))) := by
    intro n hn
    replace hn := getD_mem [] _ (mem_range.1 hn)
    generalize c.e.getD n [] = l at hn
    have a1 := (MulLe.mul (MulLe.C ((G.A * G.h : ℕ) : ℤ)) (hE l (h.len_e l hn))) _ _
      (cfLe_slope (hU j t (b + n)) fun k hk => coeff_upol_eq_zero hk)
    have a2 := ((((MulLe.C _).mono hs).mul (hE l (h.len_e l hn))).add
      (hBT.mul (hE _ (hGder ▸ h.len_der l hn)))) _ _ (hU j t (b + n))
    have a3 : CfLe (legPol w M low W j (t + 1) (b + n) * (C (((t + 1) * (G.A * G.h) : ℕ) : ℤ) *
        G.e W j l)) (2 ^ v * ((T - 1) * (G.A * G.h) * (absSum l * y))) := by
      by_cases ht' : t + 1 < T
      · refine ((MulLe.C _).mul (hE l (h.len_e l hn)) _ _ (hU j (t + 1) (b + n))).mono ?_
        rw [Int.natAbs_natCast]
        gcongr
        omega
      · rw [legPol_of_length ((hlen j).trans (not_lt.1 ht')), zero_mul]
        exact CfLe.zero _
    refine ((a1.add a2).add a3).mono ?_
    have h3 := hder ((W.get j).q - (W.get j).a) (by have := h.q_le; omega) l
      ((h.len_e l hn).trans (by omega))
    rw [Int.natAbs_natCast]
    obtain ⟨T, rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
    calc _ ≤ M * 2 ^ v * (G.A * G.h * (absSum l * y)) + 2 ^ v * (G.A * (s' + G.h) * (absSum l * y) +
          r * ((G.D + 1) * absSum l * y)) +
            2 ^ v * ((T + 1 - 1) * (G.A * G.h) * (absSum l * y)) := by
          gcongr
      _ = _ := by rw [Nat.add_sub_cancel]; ring
  have hent : ∀ l : List (ℕ × List (List ℤ)), (∀ e ∈ l, e ∈ c.ent) → CfLe
      (l.map fun p => ∑ n ∈ range p.2.length, legPol w M low W p.1 t (b + n) *
        (G.BE * G.m W p.1 j (p.2.getD n []))).sum (2 ^ v * (y * (r * entSum l))) := by
    intro l
    induction l with
    | nil => intro _; simpa using CfLe.zero _
    | cons e l ih =>
      intro hl'
      obtain ⟨h4, h5⟩ := List.forall_mem_cons.1 hl'
      rw [List.map_cons, List.sum_cons]
      refine (CfLe.add (CfLe.sum (B := fun n => 2 ^ v * (r * (absSum (e.2.getD n []) * y))) _
        fun n hn => ?_) (ih h5)).mono ?_
      · exact hBE.mul (pol_mulLe hg (hY ▸ (h.ent e h4).2 _ (getD_mem _ _ (mem_range.1 hn)))) _ _
          (hU _ _ _)
      · rw [show entSum (e :: l) = sumAbs e.2 + entSum l from rfl, sumAbs_eq, ← mul_sum, ← mul_sum,
          ← sum_mul]
        exact le_of_eq (by ring)
  refine ((CfLe.sum _ hterm).add (hent c.ent fun _ h => h)).mono ?_
  rw [← mul_sum, ← mul_sum, ← mul_sum, ← sumAbs_eq, ← mul_add, ← mul_add, mul_comm m₁]
  gcongr

/-! ### The test of a leg -/

/-- **The polynomials of a leg**: for the function `i`, the power `t` of the logarithm and the
order `n`. -/
def LegData.u (L : LegData) (i t n : ℕ) : ℤ[X] := legPol L.w L.M L.pieces.2 L.wide i t n

theorem wide_get (L : LegData) (i : ℕ) : L.wide.get i = (L.U.get i).map fun x =>
    withLogs L.pieces.1 (L.U.get i).o L.es.length x id := ITree.get_map _ _ _

theorem wide_a (L : LegData) (i : ℕ) : (L.wide.get i).a = (L.U.get i).a := by rw [wide_get]; rfl

theorem wide_q (L : LegData) (i : ℕ) : (L.wide.get i).q = (L.U.get i).q := by rw [wide_get]; rfl

theorem wide_k (L : LegData) (i : ℕ) : (L.wide.get i).k = (L.U.get i).k := by rw [wide_get]; rfl

theorem wide_o (L : LegData) (i : ℕ) : (L.wide.get i).o = (L.U.get i).o := by rw [wide_get]; rfl

theorem length_wide (L : LegData) (i : ℕ) : (L.wide.get i).u.length = L.es.length := by
  rw [wide_get]
  have h (ps : List Piece) (o T : ℕ) : ∀ x, (withLogs ps o T x id).length = T := by
    induction T with
    | zero => exact fun _ => rfl
    | succ T ih =>
      intro x
      have h : withLogs ps o (T + 1) x id = _ :=
        (withPolys_eq ps o x fun u x => withLogs ps o T x fun l => id (u :: l)).trans
          (withLogs_eq _ _ _ _ _)
      rw [h]
      exact congrArg (· + 1) (ih _)
  exact h _ _ _ _

theorem LegData.u_eq_zero (L : LegData) {i t n : ℕ}
    (h : L.es.length ≤ t ∨ (L.U.get i).o ≤ n) : L.u i t n = 0 := by
  rcases h with h | h
  · exact legPol_of_length ((length_wide L i).trans_le h)
  · refine legPol_of_order fun l hl => ?_
    rw [wide_get] at hl
    exact (length_withLogs _ _ _ _ l hl).trans_le h

/-- What the test of a leg gives for the column `j`. -/
structure LegOk (L : LegData) (G : Geo) (c : Col) (j : ℕ) : Prop where
  q_le : (L.U.get j).q ≤ G.D + (L.U.get j).a + 1
  len_e : ∀ l ∈ c.e, l.length ≤ G.D + 1 - (G.D + (L.U.get j).a - (L.U.get j).q)
  ent : ∀ e ∈ c.ent, (L.U.get e.1).q ≤ G.D + (L.U.get j).a + 1 ∧
    ∀ l ∈ e.2, l.length ≤ G.D + 1 - (G.D + (L.U.get j).a + 1 - (L.U.get e.1).q)
  coeff : ∀ t (ht : t < L.es.length), ∀ b < (L.U.get j).o, ∀ k,
    |(resPol G L.wide L.u c j t b).coeff k| ≤ 2 ^ L.es[t].2 ∧
      (k < L.es[t].1 + (L.U.get j).k.getD b 0 ∨
        L.es[t].1 + (L.U.get j).k.getD b 0 + L.n ≤ k → (resPol G L.wide L.u c j t b).coeff k = 0)

theorem sizes_sound {L : LegData} {T : Kind} {r y m₁ m₂ : ℕ} (h : sizes L T r y m₁ m₂ = true) :
    L.v + 1 ≤ L.w ∧ L.M ≤ 2 ^ L.T ∧ ∀ e ∈ L.es,
      2 ^ L.v * (y * (m₁ * (T.A * (L.s' + L.h * (L.M + L.es.length)) + r * (L.D + 1)) + r * m₂)) +
        2 ^ (e.2 + 1) ≤ 2 ^ L.w := by
  unfold sizes at h
  rw [bindN_eq, Bool.and_eq_true, Bool.and_eq_true] at h
  refine ⟨Nat.le_of_ble_eq_true h.1.1, Nat.le_of_ble_eq_true h.1.2, ?_⟩
  have key (m w : ℕ) : ∀ es : List (ℕ × ℕ), (List.rec true (fun e _ ih =>
      and (Nat.ble (Nat.add m (Nat.pow 2 (Nat.succ e.2))) (Nat.pow 2 w)) ih) es : Bool) = true →
        ∀ e ∈ es, m + 2 ^ (e.2 + 1) ≤ 2 ^ w := by
    intro es
    induction es with
    | nil => simp
    | cons e es ih =>
      intro h
      simp only [Bool.and_eq_true] at h
      exact List.forall_mem_cons.2 ⟨Nat.le_of_ble_eq_true h.1, ih h.2⟩
  exact key _ _ _ h.2

/-- **The soundness of the test of a leg.** -/
theorem legTest_sound {S : List Col} {L : LegData} {bp bn : ℕ} {T : Kind} {g : ℕ → ℕ}
    {r m₁ m₂ : ℕ} {G : Geo} (hD : G.D = L.D) (hA : G.A = T.A) (hh : G.h = L.h) (hs : G.s = L.s)
    (hder : G.der = T.der) (hg : ∀ k ≤ L.D, ((g k : ℕ) : ℤ) = (G.g k).eval (2 ^ L.w))
    (hy : ∀ k ≤ L.D, MulLe (G.g k) y) (hBT : MulLe G.BT r) (hBE : MulLe G.BE r)
    (hBT' : G.BT.eval (2 ^ L.w) = T.B) (hBE' : G.BE.eval (2 ^ L.w) = (bp : ℤ) - bn)
    (hd : ∀ q ≤ L.D + 1, ∀ l : List ℤ, l.length ≤ L.D + 1 →
      absSum (T.der q l) ≤ (L.D + 1) * absSum l)
    (h1 : sizes L T r y m₁ m₂ = true) (h2 : sumTest S m₁ m₂ = true)
    (h3 : legTest S L bp bn T g = true) :
    ∀ j < S.length, LegOk L G (S.getD j default) j := by
  obtain ⟨hv, hM, hm⟩ := sizes_sound h1
  unfold legTest at h3
  rw [bindN_eq, bindN_eq, withPieces_eq, withMasks_eq, bindN_eq, Bool.and_eq_true] at h3
  obtain ⟨h4, h5⟩ := h3
  rw [slopeK_eq, withFun_eq, withWide_eq] at h5
  obtain ⟨h6, h7⟩ := treeK_sound h5
  have hl : Fits L.w L.v L.M L.pieces.2 := fits_of_land (by omega) h4
  have hW : ∀ i, ∀ us ∈ (L.wide.get i).u, ∀ x ∈ us, Fits L.w L.v L.M x :=
    fun i us hu x hx => fits_of_land (by omega) (h6 i us hu x hx)
  have h8 := columns_sound rfl h7
  intro j hj
  have h9 := h8 j hj
  obtain ⟨Y, hY₀⟩ : ∃ Y, Y = (List.range' 0 (L.D + 1)).map g := ⟨_, rfl⟩
  have hY : Y.length = G.D + 1 := by simp [hY₀, hD]
  have hY' : ∀ k ≤ G.D, ((Y.getD k 0 : ℕ) : ℤ) = (G.g k).eval (2 ^ L.w) := fun k hk => by
    rw [← hg k (hD ▸ hk), getD_of_lt 0 _ (by rw [hY]; omega)]
    simp [hY₀]
  change ColumnOk ⟨L.w, L.n, L.h, bp, bn, L.pieces.2, _, L.es⟩ T L.D L.s L.s'
    ((List.range' 0 (L.D + 1)).map g) L.wide (masks L.w L.M L.T) j _ at h9
  rw [← hY₀, ← hD, ← hs] at h9
  have hmem := sumTest_sound h2 _ (getD_mem default S hj)
  refine ⟨?_, ?_, ?_, fun t ht b hb k => ?_⟩
  · rw [← wide_q, ← wide_a]; exact h9.q_le
  · rw [← wide_q, ← wide_a, ← hY]; exact h9.len_e
  · rw [← wide_a, ← hY]; intro e he; rw [← wide_q]; exact h9.ent e he
  · rw [← wide_k]
    obtain ⟨p, n, h10, h11⟩ := eval_resPol (P := ⟨L.w, L.n, L.h, bp, bn, L.pieces.2, _, L.es⟩)
      hY hY' hA hh rfl hder hBT' hBE' hM hl hW h9 t ht b (by rwa [wide_o])
    have h12 := cfLe_resPol (T := L.es.length) hY (fun k hk => hy k (hD ▸ hk)) hBT hBE hh hder
      (by rw [hder, hD]; exact hd) hl hW (fun i => (length_wide L i).le) h9 hmem.1 hmem.2 t ht b
    refine test_sound (show 0 < L.w by omega) h11 (fun k => h12 k) ?_ h10 k
    have h13 := hm _ (List.getElem_mem ht)
    rw [hA, hh, hD]
    exact_mod_cast h13

end

end QED.FourLoop.Passage.Leg
