/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.EndRowCheck
public import QED.Quadrature.ComplexJoin
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The finite test for the rows at a singular end is correct

`Cert.Passed.conditions`: if the tests of `Cert` hold, then each row with a power `k ≤ kk` gives a
linear condition for the values at `x = 1` of a solution of the system, with an explicit error.
-/

@[expose] public section

open Polynomial Finset
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)
open QED.Quadrature.Residual (test test_sound aeval_le poly coef coeff_poly coef_le)
open QED.Quadrature.ComplexPanel (Stair spoly slen width sval sslope sval_eq sslope_eq
  coeff_spoly_le coeff_sslope_le spoly_cons test_split stairVal stairVal_eq atR_apply)

namespace QED.Quadrature.EndRow

/-! ### Lists with numbers -/

theorem look_cons (i : ℕ) (e : ℕ × List ℤ) (l : List (ℕ × List ℤ)) :
    look i (e :: l) = if e.1 = i then e.2 else look i l := by
  have h : look i (e :: l) = cond (Nat.beq e.1 i) e.2 (look i l) := rfl
  rw [h]
  by_cases h1 : e.1 = i
  · rw [ite_eq_left h1, h1, Nat.beq_refl]; rfl
  · have h2 : Nat.beq e.1 i = false :=
      Bool.eq_false_iff.2 fun h => h1 (Nat.eq_of_beq_eq_true h)
    rw [ite_eq_right h1, h2]; rfl

/-- A sum over a list with increasing numbers. -/
theorem sum_look {R : Type*} [AddCommMonoid R] {g : ℕ → List ℤ → R} (hg : ∀ i, g i [] = 0)
    {n : ℕ} :
    ∀ (l : List (ℕ × List ℤ)) (m : ℕ), incr n m l = true → (∀ i < m, look i l = []) ∧
      (l.map fun e => g e.1 e.2).sum = ∑ i ∈ range n, g i (look i l)
  | [], m, _ => ⟨fun _ _ => rfl, by simp [look, hg]⟩
  | e :: l, m, h => by
    have h' : ((Nat.ble m e.1 && Nat.blt e.1 n) && incr n (e.1 + 1) l) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    have h1 : m ≤ e.1 := Nat.le_of_ble_eq_true h'.1.1
    have h2 : e.1 < n := Nat.le_of_ble_eq_true h'.1.2
    obtain ⟨h3, h4⟩ := sum_look hg l _ h'.2
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [look_cons, ite_eq_right (by omega), h3 i (by omega)]
    · rw [List.map_cons, List.sum_cons, h4, ← add_sum_erase _ _ (mem_range.2 h2),
        ← add_sum_erase (range n) (fun i => g i (look i (e :: l))) (mem_range.2 h2),
        h3 e.1 (by omega), hg, zero_add, look_cons, ite_eq_left rfl]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [look_cons, ite_eq_right (ne_of_mem_erase hi).symm]

/-- A sum over a list as a sum over the numbers of its entries. -/
theorem sum_getD {α R : Type*} [AddCommMonoid R] (f : α → R) (d : α) : ∀ l : List α,
    (l.map f).sum = ∑ c ∈ range l.length, f (l.getD c d)
  | [] => by simp
  | x :: l => by
    rw [List.map_cons, List.sum_cons, sum_getD f d l, List.length_cons, sum_range_succ', add_comm]
    simp

/-- A test for all entries of a list. -/
theorem all_getD {α : Type*} {f : α → Bool} (d : α) : ∀ {l : List α},
    (List.rec true (fun x _ ih => and (f x) ih) l : Bool) = true → ∀ i < l.length,
        f (l.getD i d) = true
  | [], _, _, h => absurd h (by simp)
  | x :: l, h, i, hi => by
    have h' : (f x && (List.rec true (fun x _ ih => and (f x) ih) l : Bool)) = true := h
    rw [Bool.and_eq_true] at h'
    rcases i with _ | i
    · exact h'.1
    · exact all_getD d h'.2 i (by simpa using hi)

/-- The bound of a function by the sum of its coefficients. -/
theorem abs_spoly_le {x : ℝ} (hx : |x| ≤ 1) : ∀ s : Stair, |aeval x (spoly s)| ≤ Cert.ssum s
  | [] => by simp [spoly, Cert.ssum]
  | c :: s => by
    have h : Cert.ssum (c :: s) = c.2.len * 2 ^ c.1 + Cert.ssum s := rfl
    rw [h, spoly_cons, map_add, map_mul, map_pow, aeval_X]
    refine (abs_add_le _ _).trans ?_
    push_cast
    refine add_le_add ?_ ?_
    · rw [poly, map_sum]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have key : ∀ k ∈ range c.2.len, |aeval x (C (coef c.1 c.2 k) * X ^ k : ℤ[X])| ≤
          (2 : ℝ) ^ c.1 := by
        intro k _
        rw [map_mul, map_pow, aeval_X, aeval_C, abs_mul, abs_pow]
        have h1 : |((coef c.1 c.2 k : ℤ) : ℝ)| ≤ 2 ^ c.1 := by exact_mod_cast coef_le c.1 c.2 k
        exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)).trans h1
      refine (sum_le_sum key).trans_eq ?_
      rw [sum_const, card_range, nsmul_eq_mul]
    · rw [abs_mul, abs_pow]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)).trans
        (abs_spoly_le hx s)

namespace Cert
variable (C : Cert)

/-! ### The functions -/

/-- The matrix of the system. -/
noncomputable def A (x : ℝ) (i l : Fin C.n) : ℝ := ev (C.ent i l) x / ev (C.den.getD i []) x

/-- The functions of the rows. -/
noncomputable def q (c : Fin C.chains.length) (m : ℕ) (x : ℝ) (i : Fin C.n) : ℝ :=
  aeval x (spoly (C.qs c m i)) / (C.ch c).Δ

/-- Their derivatives. -/
noncomputable def q' (c : Fin C.chains.length) (m : ℕ) (x : ℝ) (i : Fin C.n) : ℝ :=
  aeval x (derivative (spoly (C.qs c m i))) / (C.ch c).Δ

/-- The weights. -/
noncomputable def w (i : Fin C.n) : ℝ := (C.wt.getD i 0 : ℝ) / 2 ^ C.σ

/-- The bounds of the residuals. -/
noncomputable def b (c : Fin C.chains.length) (i : Fin C.n) : ℝ :=
  (C.ch c).num * 2 ^ (C.ch c).e.getD i 0 / ((C.ch c).Δ * C.v)

/-- The bounds of the functions. -/
noncomputable def S (c : Fin C.chains.length) (i : Fin C.n) : ℝ :=
  (∑ m ∈ range C.J, ssum (C.qs c m i) : ℕ) / (C.ch c).Δ

theorem hasDerivAt_q (c : Fin C.chains.length) (m : ℕ) (x : ℝ) (i : Fin C.n) :
    HasDerivAt (fun x => C.q c m x i) (C.q' c m x i) x :=
  (Polynomial.hasDerivAt_aeval (spoly (C.qs c m i)) x).div_const _

variable {C} {s : ℕ}

theorem Passed.cols (H : C.Passed s) : C.col.length = C.n ∧ C.wt.length = C.n ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → (C.v : ℝ) ≤ ev C.E x) ∧ 0 < C.v ∧ 0 < C.Λ ∧
      C.κ + C.h + 1 + C.kk ≤ C.μE ∧ 0 < s ∧ ∀ l < C.n, incr C.n 0 (C.col.getD l []) = true := by
  have h := H.side
  simp only [sideTest, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7⟩ := h
  have h1 := Nat.eq_of_beq_eq_true h1
  have hv : 0 < C.v := by
    rw [lowTest, Bool.and_eq_true, Bool.and_eq_true] at h4
    exact Nat.le_of_ble_eq_true h4.1.2
  exact ⟨h1, Nat.eq_of_beq_eq_true h2, fun x hx hx1 => le_of_lowTest h4 hx hx1, hv,
    Nat.le_of_ble_eq_true h5, Nat.le_of_ble_eq_true h6, Nat.le_of_ble_eq_true h3,
    fun l hl => all_getD (f := fun l => incr C.n 0 l) [] h7 l (h1 ▸ hl)⟩

theorem getD_rowOf (i l : ℕ) : (C.rowOf i).getD l [] = C.ent i l := by
  rw [rowOf, ent]
  rcases lt_or_ge l C.col.length with h | h
  · simp [h]
  · simp [h, look]

/-- The weighted sum of a row. -/
theorem rowSum_eq (u : ℤ) (m d : ℕ) : ∀ (N : List (List ℤ)) (w : List ℕ), w.length = N.length →
    rowSum u m d N w = ∑ l ∈ range N.length, norm1 (homL u m (N.getD l []) d) * w.getD l 0
  | [], _, _ => by simp [rowSum]
  | N :: Ns, [], h => by simp at h
  | N :: Ns, w :: W, h => by
    have h1 : rowSum u m d (N :: Ns) (w :: W) = norm1 (homL u m N d) * w + rowSum u m d Ns W := rfl
    rw [h1, rowSum_eq u m d Ns W (by simpa using h), List.length_cons, sum_range_succ', add_comm]
    simp

/-- The growth of the system, and the denominators. -/
theorem Passed.growth (H : C.Passed s) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (i : Fin C.n) :
    0 < C.w i ∧ 0 < ev (C.den.getD i []) x ∧
      ev (C.cof.getD i []) x * ev (C.den.getD i []) x = ev C.E x ∧
        ∑ l, |C.A x i l| * C.w l ≤ C.κ * C.w i := by
  obtain ⟨g1, g2, -, -, -, -, hs, -⟩ := H.cols
  have h := H.rows i i.2
  simp only [rowTest, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have h2 : 0 < C.wt.getD i 0 := Nat.le_of_ble_eq_true h2
  obtain ⟨t, ht, y, hy, e⟩ := exists_piece hs hx hx1
  have h5 := allB_get h4 t ht
  rw [Bool.and_eq_true] at h5
  have hm : 0 < 2 * s := by omega
  set D := C.den.getD i [] with hD
  set u : ℤ := Int.ofNat (Nat.add (Nat.mul 2 t) 1) with hu
  have hu' : ((2 * t + 1 : ℕ) : ℤ) = u := rfl
  rw [hu'] at e
  have h6 : 0 < low (homL u (2 * s) D D.length) := Nat.le_of_ble_eq_true h5.1
  have h7 : rowSum u (2 * s) D.length (C.rowOf i) C.wt ≤
      C.κ * (C.wt.getD i 0 * low (homL u (2 * s) D D.length)) := Nat.le_of_ble_eq_true h5.2
  have h8 := low_le hy _ h6
  rw [ev_homL hm _ _ _ _ (by omega), ← e] at h8
  have hP : (0 : ℝ) < ((2 * s : ℕ) : ℝ) ^ D.length := by
    have : (0 : ℝ) < ((2 * s : ℕ) : ℝ) := by exact_mod_cast hm
    positivity
  have h9 : 0 < ev D x := by
    have : (0 : ℝ) < low (homL u (2 * s) D D.length) := by exact_mod_cast h6
    exact (mul_pos_iff_of_pos_left hP).1 (this.trans_le h8)
  have hlen : (C.rowOf i).length = C.n := by rw [rowOf, List.length_map, g1]
  have h2' : (0 : ℝ) < C.wt.getD i 0 := by exact_mod_cast h2
  refine ⟨by rw [w]; positivity, h9, ?_, ?_⟩
  · rw [← ev_lmul]
    exact ev_eq_of_same h1 (by rwa [abs_of_nonneg hx])
  · rw [rowSum_eq _ _ _ _ _ (by rw [hlen, g2]), hlen] at h7
    have h10 : ∀ l : Fin C.n, ((2 * s : ℕ) : ℝ) ^ D.length * |ev (C.ent i l) x| ≤
        norm1 (homL u (2 * s) (C.ent i l) D.length) := by
      intro l
      have h11 := all_getD (f := fun N => Nat.ble N.length D.length) [] h3 l
          (by rw [hlen]; exact l.2)
      rw [getD_rowOf] at h11
      have h12 := abs_ev_le hy (homL u (2 * s) (C.ent i l) D.length)
      rw [ev_homL hm _ _ _ _ ((Nat.le_of_ble_eq_true h11).trans (Nat.le_succ _)), ← e, abs_mul,
        abs_of_pos hP] at h12
      exact h12
    have h13 : ((∑ l ∈ range C.n, norm1 (homL u (2 * s) ((C.rowOf i).getD l []) D.length) *
        C.wt.getD l 0 : ℕ) : ℝ) ≤
          ((C.κ * (C.wt.getD i 0 * low (homL u (2 * s) D D.length)) : ℕ) : ℝ) :=
      Nat.cast_le.2 h7
    push_cast at h13
    rw [Finset.sum_range] at h13
    have h14 : ((2 * s : ℕ) : ℝ) ^ D.length * ∑ l : Fin C.n,
        |ev (C.ent i l) x| * (C.wt.getD l 0 : ℝ) ≤
        ((2 * s : ℕ) : ℝ) ^ D.length * (C.κ * (C.wt.getD i 0 : ℝ) * ev D x) := by
      calc _ = ∑ l : Fin C.n, ((2 * s : ℕ) : ℝ) ^ D.length * |ev (C.ent i l) x| *
          (C.wt.getD l 0 : ℝ) := by
            rw [mul_sum]
            exact sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ l : Fin C.n, (norm1 (homL u (2 * s) ((C.rowOf i).getD l []) D.length) : ℝ) *
              (C.wt.getD l 0 : ℝ) := by
            refine sum_le_sum fun l _ => ?_
            rw [getD_rowOf]
            exact mul_le_mul_of_nonneg_right (h10 l) (Nat.cast_nonneg _)
        _ ≤ _ := h13
        _ ≤ C.κ * ((C.wt.getD i 0 : ℝ) * (((2 * s : ℕ) : ℝ) ^ D.length * ev D x)) := by gcongr
        _ = _ := by ring
    have h15 := le_of_mul_le_mul_left h14 hP
    have h16 : ∑ l, |C.A x i l| * (C.wt.getD l 0 : ℝ) ≤ C.κ * (C.wt.getD i 0 : ℝ) := by
      calc _ = (∑ l : Fin C.n, |ev (C.ent i l) x| * (C.wt.getD l 0 : ℝ)) / ev D x := by
            rw [sum_div]
            refine sum_congr rfl fun l _ => ?_
            rw [A, abs_div, abs_of_pos h9]
            ring
        _ ≤ _ := (div_le_iff₀ h9).2 h15
    calc _ = (∑ l, |C.A x i l| * (C.wt.getD l 0 : ℝ)) / 2 ^ C.σ := by
          rw [sum_div]
          exact sum_congr rfl fun l _ => by rw [w]; ring
      _ ≤ C.κ * (C.wt.getD i 0 : ℝ) / 2 ^ C.σ := by gcongr
      _ = _ := by rw [w]; ring

/-! ### The adjoint equation -/

/-- A column as a polynomial. -/
noncomputable def colP (C : Cert) (Q : List Stair) (l : List (ℕ × List ℤ)) : ℤ[X] :=
  (l.map fun e => lpoly (C.cof.getD e.1 []) * lpoly e.2 * spoly (Q.getD e.1 [])).sum

theorem getD_map_sval (w : ℕ) (Q : List Stair) (i : ℕ) :
    (Q.map (sval w)).getD i 0 = sval w (Q.getD i []) := by
  rcases lt_or_ge i Q.length with h | h
  · simp [h]
  · simp [h, sval]

theorem colSum_eq {w : ℕ} (hw : 0 < w) (Q : List Stair) : ∀ l : List (ℕ × List ℤ),
    colSum (Q.map (sval w)) (C.colVal (2 ^ w) l) = (C.colP Q l).eval (2 ^ w)
  | [] => by simp [colP, colSum, colVal]
  | e :: l => by
    have h : colSum (Q.map (sval w)) (C.colVal (2 ^ w) (e :: l)) =
        lval (2 ^ w) (C.cof.getD e.1 []) * lval (2 ^ w) e.2 * (Q.map (sval w)).getD e.1 0 +
          colSum (Q.map (sval w)) (C.colVal (2 ^ w) l) := rfl
    rw [h, colSum_eq hw Q l, getD_map_sval, sval_eq hw, lval_eq, lval_eq,
        colP, colP, List.map_cons,
      List.sum_cons, eval_add, eval_mul, eval_mul]

theorem coeff_colP_le {Q : List Stair} {a : ℕ} (h : ∀ i, width a (Q.getD i []) = true) :
    ∀ (l : List (ℕ × List ℤ)) (k : ℕ), |(C.colP Q l).coeff k| ≤ (C.colSize l : ℕ) * 2 ^ a
  | [], k => by simp [colP, colSize]
  | e :: l, k => by
    have h1 : C.colSize (e :: l) = norm1 (C.cof.getD e.1 []) * norm1 e.2 + C.colSize l := rfl
    have h2 : C.colP Q (e :: l) = lpoly (C.cof.getD e.1 []) * (lpoly e.2 * spoly (Q.getD e.1 [])) +
        C.colP Q l := by simp [colP, mul_assoc]
    rw [h1, h2, coeff_add]
    have h3 := coeff_lpoly_mul_le (coeff_lpoly_mul_le (fun k => (coeff_spoly_le (h e.1) k).1) e.2)
      (C.cof.getD e.1 []) k
    refine (abs_add_le _ _).trans ((add_le_add h3 (coeff_colP_le h l k)).trans_eq ?_)
    push_cast
    ring

/-- The residual of the adjoint equation as a polynomial, times the common denominators. -/
noncomputable def resP (C : Cert) (c m l : ℕ) : ℤ[X] :=
  lpoly C.E * (X * derivative (spoly (C.qs c m l)) - Polynomial.C (C.h : ℤ) * spoly (C.qs c m l) +
    Polynomial.C ((m + 1 : ℕ) : ℤ) * spoly (C.qs c (m + 1) l)) +
      C.colP ((C.ch c).q.getD m []) (C.col.getD l [])

theorem Passed.chainInfo (H : C.Passed s) {c : ℕ} (hc : c < C.chains.length) :
    (C.ch c).q.length ≤ C.J ∧ 0 < (C.ch c).Δ ∧
      C.κ + C.h + 1 + C.kk ≤ (C.ch c).μ + (C.ch c).k ∧
      (∀ m i, width C.a (C.qs c m i) = true ∧ slen (C.qs c m i) ≤ C.L) ∧
      ∀ m < C.J, ∀ l < C.n, C.resTest c m l (lval (2 ^ C.wd) C.E)
        (((C.ch c).q.getD m []).map (sval C.wd)) (((C.ch c).q.getD (m + 1) []).map (sval C.wd))
          (C.colVal (2 ^ C.wd) (C.col.getD l [])) = true := by
  have h := H.chain c hc
  simp only [chainTest, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := h
  have hX : Int.ofNat (Nat.pow 2 C.wd) = 2 ^ C.wd := by
    rw [Int.ofNat_eq_natCast, Nat.pow_eq]; push_cast; rfl
  refine ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3,
    fun m i => ?_, fun m hm l hl => ?_⟩
  · rw [qs]
    rcases lt_or_ge m (C.ch c).q.length with hm | hm
    · have h6 := all_getD (f := fun Q : List Stair => (List.rec true (fun s _ ih =>
        and (and (width C.a s) (Nat.ble (slen s) C.L)) ih) Q : Bool)) [] h4 m hm
      rcases lt_or_ge i ((C.ch c).q.getD m []).length with hi | hi
      · have h7 := all_getD (f := fun s : Stair => and (width C.a s) (Nat.ble (slen s) C.L)) [] h6
          i hi
        rw [Bool.and_eq_true] at h7
        exact ⟨h7.1, Nat.le_of_ble_eq_true h7.2⟩
      · rw [List.getD_eq_default _ _ hi]
        exact ⟨rfl, Nat.zero_le _⟩
    · rw [List.getD_eq_default _ _ hm]
      exact ⟨rfl, Nat.zero_le _⟩
  · have h6 := allB_get (allB_get h5 m hm) l hl
    rw [hX] at h6
    have h7 : (C.col.map (C.colVal (2 ^ C.wd))).getD l [] =
        C.colVal (2 ^ C.wd) (C.col.getD l []) := by
      rcases lt_or_ge l C.col.length with h | h
      · simp [h]
      · simp [h, colVal]
    rwa [h7] at h6

/-- The coefficients of the residual. -/
theorem Passed.coeff_resP (H : C.Passed s) {c m l : ℕ} (hc : c < C.chains.length) (hm : m < C.J)
    (hl : l < C.n) (k : ℕ) : |(C.resP c m l).coeff k| ≤ 2 ^ (C.ch c).e.getD l 0 ∧
      (k < (C.ch c).μ ∨ (C.ch c).μ + (C.ch c).num ≤ k → (C.resP c m l).coeff k = 0) := by
  obtain ⟨-, -, -, h4, h5⟩ := H.chainInfo hc
  have h6 := h5 m hm l hl
  simp only [resTest, Bool.and_eq_true] at h6
  have h7 : (norm1 C.E * (C.L + C.h + C.J) + C.colSize (C.col.getD l [])) * 2 ^ C.a +
      2 ^ ((C.ch c).e.getD l 0 + 1) ≤ 2 ^ C.wd := Nat.le_of_ble_eq_true h6.1
  have hw : 0 < C.wd := by
    rcases Nat.eq_zero_or_pos C.wd with h0 | h0
    · rw [h0, pow_zero, pow_succ] at h7
      have : 0 < 2 ^ (C.ch c).e.getD l 0 := by positivity
      omega
    · exact h0
  refine test_split hw (m := (norm1 C.E * (C.L + C.h + C.J) + C.colSize (C.col.getD l [])) *
    2 ^ C.a) ?_ (fun k => ?_) h7 h6.2 k
  · have e1 : C.resVal c m l (lval (2 ^ C.wd) C.E) (((C.ch c).q.getD m []).map (sval C.wd))
        (((C.ch c).q.getD (m + 1) []).map (sval C.wd)) (C.colVal (2 ^ C.wd) (C.col.getD l [])) =
        lval (2 ^ C.wd) C.E * (sslope C.wd (C.qs c m l) - (C.h : ℤ) *
          (((C.ch c).q.getD m []).map (sval C.wd)).getD l 0 + ((m + 1 : ℕ) : ℤ) *
            (((C.ch c).q.getD (m + 1) []).map (sval C.wd)).getD l 0) +
          colSum (((C.ch c).q.getD m []).map (sval C.wd))
            (C.colVal (2 ^ C.wd) (C.col.getD l [])) := rfl
    rw [e1, colSum_eq hw, getD_map_sval, getD_map_sval, sslope_eq hw, sval_eq hw, sval_eq hw,
        lval_eq,
      resP, qs, qs]
    simp only [eval_add, eval_sub, eval_mul, eval_C]
  · have h8 := coeff_colP_le (C := C) (Q := (C.ch c).q.getD m []) (fun i => (h4 m i).1)
      (C.col.getD l []) k
    have h9 : ∀ k, |(X * derivative (spoly (C.qs c m l)) - Polynomial.C (C.h : ℤ) *
        spoly (C.qs c m l) + Polynomial.C ((m + 1 : ℕ) : ℤ) * spoly (C.qs c (m + 1) l)).coeff k| ≤
          (C.L + C.h + C.J : ℤ) * 2 ^ C.a := by
      intro k
      rw [coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul]
      have k1 := coeff_sslope_le (h4 m l).1 k
      have k2 := (coeff_spoly_le (h4 m l).1 k).1
      have k3 := (coeff_spoly_le (h4 (m + 1) l).1 k).1
      have hp : (0 : ℤ) ≤ 2 ^ C.a := by positivity
      have k4 : (slen (C.qs c m l) : ℤ) * 2 ^ C.a ≤ C.L * 2 ^ C.a :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (h4 m l).2) hp
      have k5 : |(C.h : ℤ) * (spoly (C.qs c m l)).coeff k| ≤ C.h * 2 ^ C.a := by
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left k2 (by positivity)
      have k6 : |((m + 1 : ℕ) : ℤ) * (spoly (C.qs c (m + 1) l)).coeff k| ≤ C.J * 2 ^ C.a := by
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul (by exact_mod_cast hm) k3 (abs_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans ((add_le_add
          ((abs_sub _ _).trans (add_le_add (k1.trans k4) k5))
        k6).trans_eq (by ring))
    have h10 := coeff_lpoly_mul_le h9 C.E k
    rw [resP, coeff_add]
    refine (abs_add_le _ _).trans ((add_le_add h10 h8).trans_eq ?_)
    push_cast
    ring

/-- The residual of the adjoint equation. -/
theorem Passed.residual (H : C.Passed s) (c : Fin C.chains.length) (m : ℕ) {x : ℝ} (hx : 0 < x)
    (hx1 : x ≤ 1) (i : Fin C.n) : |x * C.q' c m x i - C.h * C.q c m x i +
      (m + 1) * C.q c (m + 1) x i + ∑ l, C.q c m x l * C.A x l i| ≤
        C.b c i * x ^ ((C.κ : ℝ) + C.h + 1 - (((C.ch c).k : ℤ) - (C.kk : ℤ) : ℤ)) := by
  obtain ⟨-, -, hE, hv, -, -, -, hinc⟩ := H.cols
  obtain ⟨h1, h2, h3, -, -⟩ := H.chainInfo c.2
  have hΔ : (0 : ℝ) < (C.ch c).Δ := by exact_mod_cast h2
  have hv : (0 : ℝ) < C.v := by exact_mod_cast hv
  have hE0 := hE x hx.le hx1
  have hE1 : 0 < ev C.E x := hv.trans_le hE0
  have hb : 0 ≤ C.b c i := by rw [b]; positivity
  have hp : 0 ≤ x ^ ((C.κ : ℝ) + C.h + 1 - (((C.ch c).k : ℤ) - (C.kk : ℤ) : ℤ)) :=
    Real.rpow_nonneg hx.le _
  by_cases hm : m < C.J
  swap
  · have h0 (m') (hm' : C.J ≤ m') (i : Fin C.n) : C.qs c m' i = [] := by
      rw [qs, List.getD_eq_default _ _ (h1.trans hm')]; rfl
    have e1 (l : Fin C.n) : C.q c m x l = 0 := by simp [q, h0 m (by omega), spoly]
    have e2 : C.q c (m + 1) x i = 0 := by simp [q, h0 (m + 1) (by omega), spoly]
    have e3 : C.q' c m x i = 0 := by simp [q', h0 m (by omega), spoly]
    simp only [e1, e2, e3, zero_mul, sum_const_zero, mul_zero, sub_zero, add_zero, abs_zero]
    positivity
  have h4 := aeval_le (H.coeff_resP c.2 hm i.2) (x := x) (by rwa [abs_of_pos hx])
  rw [abs_of_pos hx] at h4
  have e1 : aeval x (C.colP ((C.ch c).q.getD m []) (C.col.getD i [])) =
      ev C.E x * (C.ch c).Δ * ∑ l, C.q c m x l * C.A x l i := by
    have e2 := (sum_look (R := ℝ) (g := fun l N => ev (C.cof.getD l []) x * ev N x *
      aeval x (spoly (((C.ch c).q.getD m []).getD l []))) (fun l => by simp [ev_nil])
        (C.col.getD i []) 0 (hinc i i.2)).2
    have e3 : aeval x (C.colP ((C.ch c).q.getD m []) (C.col.getD i [])) =
        ((C.col.getD i []).map fun e => ev (C.cof.getD e.1 []) x * ev e.2 x *
          aeval x (spoly (((C.ch c).q.getD m []).getD e.1 []))).sum := by
      rw [colP, map_list_sum, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
      simp only [Function.comp_apply, map_mul, aeval_lpoly]
    rw [e3, e2, sum_range, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    obtain ⟨-, g2, g3, -⟩ := H.growth hx.le hx1 l
    rw [← g3, q, A, ent, qs]
    field_simp
  have e2 : aeval x (C.resP c m i) = ev C.E x * (C.ch c).Δ * (x * C.q' c m x i -
      C.h * C.q c m x i + (m + 1) * C.q c (m + 1) x i + ∑ l, C.q c m x l * C.A x l i) := by
    rw [resP, map_add, e1, map_mul, aeval_lpoly]
    simp only [map_add, map_sub, map_mul, aeval_X, aeval_C, q, q']
    simp only [algebraMap_int_eq, Int.coe_castRingHom]
    push_cast
    field_simp
  rw [e2, abs_mul, abs_of_pos (by positivity)] at h4
  have h5 : x ^ (C.ch c).μ ≤
      x ^ ((C.κ : ℝ) + C.h + 1 - (((C.ch c).k : ℤ) - (C.kk : ℤ) : ℤ)) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge hx hx1 ?_
    have : ((C.κ + C.h + 1 + C.kk : ℕ) : ℝ) ≤ ((C.ch c).μ + (C.ch c).k : ℕ) := by exact_mod_cast h3
    push_cast at this ⊢
    linarith
  set T := |x * C.q' c m x i - C.h * C.q c m x i + (m + 1) * C.q c (m + 1) x i +
    ∑ l, C.q c m x l * C.A x l i|
  have h6 : (C.v : ℝ) * (C.ch c).Δ * T ≤
      (C.ch c).num * 2 ^ (C.ch c).e.getD i 0 * x ^ (C.ch c).μ :=
    le_trans (by gcongr) h4
  have h7 : T ≤ C.b c i * x ^ (C.ch c).μ := by
    have h8 : C.b c i * x ^ (C.ch c).μ =
        (C.ch c).num * 2 ^ (C.ch c).e.getD i 0 * x ^ (C.ch c).μ / (C.v * (C.ch c).Δ) := by
      rw [b]
      field_simp
    rw [h8, le_div_iff₀ (by positivity)]
    linarith
  exact h7.trans (mul_le_mul_of_nonneg_left h5 hb)

/-! ### The expansion -/

/-- The remainder of the expansion as a polynomial. -/
noncomputable def expP (C : Cert) (i : ℕ) (l : List Chain) : ℤ[X] :=
  (l.map fun c => Polynomial.C ((C.Λ / c.Δ : ℕ) : ℤ) * X ^ c.k *
    spoly ((c.q.getD 0 []).getD i [])).sum

theorem expVal_eq (hw : 0 < C.wd) (i : ℕ) : ∀ l, C.expVal i l = (C.expP i l).eval (2 ^ C.wd)
  | [] => by simp [expVal, expP]
  | c :: l => by
    have h : C.expVal i (c :: l) = ((C.Λ / c.Δ * 2 ^ (C.wd * c.k) : ℕ) : ℤ) *
        sval C.wd ((c.q.getD 0 []).getD i []) + C.expVal i l := rfl
    rw [h, expVal_eq hw i l, sval_eq hw, expP, expP, List.map_cons, List.sum_cons, eval_add,
        eval_mul,
      eval_mul, eval_C, eval_pow, eval_X]
    push_cast
    rw [pow_mul]

theorem coeff_X_pow_mul_le {P : ℤ[X]} {m : ℤ} (h : ∀ k, |P.coeff k| ≤ m) (j k : ℕ) :
    |(X ^ j * P).coeff k| ≤ m := by
  rw [coeff_X_pow_mul']
  split_ifs
  · exact h _
  · rw [abs_zero]; exact (abs_nonneg _).trans (h 0)

theorem coeff_expP_le {i : ℕ} : ∀ (l : List Chain),
    (∀ c ∈ l, width C.a ((c.q.getD 0 []).getD i []) = true) → ∀ k,
      |(C.expP i l).coeff k| ≤ (C.expSize l : ℕ)
  | [], _, k => by simp [expP, expSize]
  | c :: l, h, k => by
    have h1 : C.expSize (c :: l) = C.Λ / c.Δ * 2 ^ C.a + C.expSize l := rfl
    have h2 : C.expP i (c :: l) = Polynomial.C ((C.Λ / c.Δ : ℕ) : ℤ) * (X ^ c.k *
        spoly ((c.q.getD 0 []).getD i [])) + C.expP i l := by simp [expP, mul_assoc]
    rw [h1, h2, coeff_add, coeff_C_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, Nat.abs_cast, Nat.cast_add, Nat.cast_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (coeff_expP_le l (fun c' hc' => h c' (by simp [hc'])) k)
    push_cast
    exact coeff_X_pow_mul_le (fun k => (coeff_spoly_le (h c (by simp)) k).1) _ _

/-- The expansion of the combination. -/
theorem Passed.expansion (H : C.Passed s) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (i : Fin C.n) :
    |(C.f.getD i 0 : ℝ) - ∑ c : Fin C.chains.length, x ^ (((C.ch c).k : ℤ) - (C.kk : ℤ)) *
      C.q c 0 x i| ≤ C.numE * 2 ^ C.eE / C.Λ * x ^ ((C.κ : ℝ) + C.h + 1) := by
  obtain ⟨-, -, -, -, hΛ, hμ, -, -⟩ := H.cols
  have hΛ' : (0 : ℝ) < C.Λ := by exact_mod_cast hΛ
  have h := H.expand
  simp only [expandTest, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h3 := allB_get h2 i i.2
  rw [Bool.and_eq_true] at h3
  have h4 : C.Λ * (C.f.getD i 0).natAbs + C.expSize C.chains + 2 ^ (C.eE + 1) ≤ 2 ^ C.wd :=
    Nat.le_of_ble_eq_true h3.1
  have hw : 0 < C.wd := by
    rcases Nat.eq_zero_or_pos C.wd with h0 | h0
    · rw [h0, pow_zero, pow_succ] at h4
      have : 0 < 2 ^ C.eE := by positivity
      omega
    · exact h0
  have hget (c : ℕ) : C.chains.getD c ⟨0, 1, 0, 0, [], []⟩ = C.ch c := rfl
  set R : ℤ[X] := Polynomial.C ((C.Λ : ℤ) * C.f.getD i 0) * X ^ C.kk - C.expP i C.chains with hR
  have key := test_split hw (r := R) (m := C.Λ * (C.f.getD i 0).natAbs + C.expSize C.chains)
    (?_) (fun k => ?_) h4 h3.2
  · have h5 := aeval_le key (x := x) (by rwa [abs_of_pos hx])
    rw [abs_of_pos hx] at h5
    have e1 : aeval x (C.expP i C.chains) = C.Λ * ∑ c : Fin C.chains.length, x ^ (C.ch c).k *
        C.q c 0 x i := by
      rw [expP, map_list_sum, List.map_map, sum_getD _ ⟨0, 1, 0, 0, [], []⟩, sum_range, mul_sum]
      refine sum_congr rfl fun c _ => ?_
      have h6 := Nat.eq_of_beq_eq_true (all_getD (f := fun c : Chain =>
        Nat.beq (Nat.mul (Nat.div C.Λ c.Δ) c.Δ) C.Λ) ⟨0, 1, 0, 0, [], []⟩ h1 c c.2)
      rw [hget] at h6 ⊢
      have h7 : ((C.Λ / (C.ch c).Δ : ℕ) : ℝ) * (C.ch c).Δ = C.Λ := by exact_mod_cast h6
      have h8 : ((C.ch c).Δ : ℝ) ≠ 0 := by
        have := (H.chainInfo c.2).2.1
        positivity
      simp only [Function.comp_apply, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq,
        Int.coe_castRingHom, q, qs]
      rw [Int.cast_natCast, ← h7]
      field_simp
    have e2 : aeval x R = C.Λ * x ^ C.kk * ((C.f.getD i 0 : ℝ) - ∑ c : Fin C.chains.length,
        x ^ (((C.ch c).k : ℤ) - (C.kk : ℤ)) * C.q c 0 x i) := by
      rw [hR, map_sub, e1, map_mul, map_pow, aeval_X, aeval_C, mul_sub, mul_sum, mul_sum]
      congr 1
      · simp only [algebraMap_int_eq, Int.coe_castRingHom]
        push_cast
        ring
      · refine sum_congr rfl fun c _ => ?_
        rw [zpow_sub₀ hx.ne', zpow_natCast, zpow_natCast]
        field_simp
    rw [e2, abs_mul, abs_of_pos (by positivity)] at h5
    have h6 : x ^ C.μE ≤ x ^ C.kk * x ^ ((C.κ : ℝ) + C.h + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hx]
      refine Real.rpow_le_rpow_of_exponent_ge hx hx1 ?_
      have : ((C.κ + C.h + 1 + C.kk : ℕ) : ℝ) ≤ C.μE := by exact_mod_cast hμ
      push_cast at this
      linarith
    set T := |(C.f.getD i 0 : ℝ) - ∑ c : Fin C.chains.length, x ^ (((C.ch c).k : ℤ) - (C.kk : ℤ)) *
      C.q c 0 x i|
    have h7 : (C.Λ * x ^ C.kk) * T ≤ (C.Λ * x ^ C.kk) *
        (C.numE * 2 ^ C.eE / C.Λ * x ^ ((C.κ : ℝ) + C.h + 1)) := by
      refine h5.trans ((mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq ?_)
      field_simp
    exact le_of_mul_le_mul_left h7 (by positivity)
  · have e1 : Int.sub (Int.mul (Int.mul (Int.ofNat C.Λ) (C.f.getD i 0))
        (Int.ofNat (Nat.pow 2 (Nat.mul C.wd C.kk)))) (C.expVal i C.chains) =
        (C.Λ : ℤ) * C.f.getD i 0 * ((2 ^ (C.wd * C.kk) : ℕ) : ℤ) - C.expVal i C.chains := rfl
    rw [e1, expVal_eq hw, hR, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    push_cast
    rw [pow_mul]
  · rw [hR, coeff_sub, coeff_C_mul, Nat.cast_add]
    refine (abs_sub _ _).trans (add_le_add ?_ (coeff_expP_le _ (fun c hc => ?_) k))
    · rw [abs_mul, abs_mul, Nat.abs_cast, coeff_X_pow, Nat.cast_mul, Int.natCast_natAbs]
      refine mul_le_of_le_one_right (by positivity) ?_
      split_ifs <;> simp
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
      have := ((H.chainInfo hj).2.2.2.1 0 i).1
      rwa [qs, ch, List.getD_eq_getElem _ _ hj] at this

/-! ### The result -/

theorem Passed.strictMono (H : C.Passed s) {c d : ℕ} (h : c < d) (hd : d < C.chains.length) :
    (C.ch c).k < (C.ch d).k := by
  have key (c : ℕ) (hc : c + 1 < C.chains.length) : (C.ch c).k < (C.ch (c + 1)).k :=
    Nat.le_of_ble_eq_true (allB_get H.pow c (Nat.lt_sub_of_add_lt hc))
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h1 | rfl
    · exact (ih h1 (by omega)).trans (key d hd)
    · exact key c hd

/-- The tests give the hypotheses for the chains. -/
theorem Passed.chainData (H : C.Passed s) : ChainData C.A (fun i => (C.f.getD i 0 : ℝ)) C.h C.J
    (fun c => ((C.ch c).k : ℤ) - (C.kk : ℤ)) C.q C.q' C.w C.κ C.b C.S
      (C.numE * 2 ^ C.eE / C.Λ) where
  weight i := (H.growth le_rfl zero_le_one i).1
  rate := Nat.cast_nonneg _
  growth x hx i := (H.growth hx.1.le hx.2 i).2.2.2
  injective c d h := by
    have h : (C.ch c).k = (C.ch d).k := by simpa using h
    rcases lt_trichotomy (c : ℕ) d with h1 | h1 | h1
    · exact absurd h (H.strictMono h1 d.2).ne
    · exact Fin.ext h1
    · exact absurd h (H.strictMono h1 c.2).ne'
  deriv c m x _ i := C.hasDerivAt_q c m x i
  zero c m hm x i := by
    have h1 : C.qs c m i = [] := by
      rw [qs, List.getD_eq_default _ _ ((H.chainInfo c.2).1.trans hm)]; rfl
    simp [q, h1, spoly]
  residual c m x hx i := H.residual c m hx.1 hx.2 i
  bound c m x hx i := by
    have hx' : |x| ≤ 1 := by rw [abs_of_pos hx.1]; exact hx.2
    have h2 : (0 : ℝ) < (C.ch c).Δ := by exact_mod_cast (H.chainInfo c.2).2.1
    rw [q, S, abs_div, abs_of_pos h2]
    refine div_le_div_of_nonneg_right ?_ h2.le
    by_cases hm : m < C.J
    · refine (abs_spoly_le hx' _).trans ?_
      exact_mod_cast single_le_sum (f := fun m => ssum (C.qs c m i)) (fun _ _ => Nat.zero_le _)
        (mem_range.2 hm)
    · have h1 : C.qs c m i = [] := by
        rw [qs, List.getD_eq_default _ _ ((H.chainInfo c.2).1.trans (not_lt.1 hm))]; rfl
      rw [h1]
      simp [spoly]
      positivity
  expand x hx i := H.expansion hx.1 hx.2 i

theorem errSum_eq : ∀ (e w : List ℕ), e.length = w.length →
    errSum e w = ∑ i ∈ range w.length, 2 ^ e.getD i 0 * w.getD i 0
  | [], w, h => by
    obtain rfl : w = [] := List.length_eq_zero_iff.1 h.symm
    simp [errSum]
  | e :: E, [], h => by simp at h
  | e :: E, w :: W, h => by
    have h1 : errSum (e :: E) (w :: W) = 2 ^ e * w + errSum E W := rfl
    rw [h1, errSum_eq E W (by simpa using h), List.length_cons, sum_range_succ', add_comm]
    simp

theorem natRec_sum (g : ℕ → ℕ) : ∀ n : ℕ,
    (Nat.rec 0 (fun i ih => Nat.add (g i) ih) n : ℕ) = ∑ i ∈ range n, g i
  | 0 => rfl
  | n + 1 => by
    have h : (Nat.rec 0 (fun i ih => Nat.add (g i) ih) (n + 1) : ℕ) =
      g n + (Nat.rec 0 (fun i ih => Nat.add (g i) ih) n : ℕ) := rfl
    rw [h, natRec_sum g n, sum_range_succ, add_comm]

/-- **The conditions at a singular end.** The solution `U` of `x U' = A(x) U + x r` has the size
`M` at `x = 1`, relative to the weights, and `x ^ (-h) * ∑ i, f i * U i` tends to `ζ` for `x → 0`.
Then the row of each power `k ≤ kk` and each power `j` of the logarithm has at `x = 1` the value
`ζ` for `k = kk`, `j = 0`, and `0` otherwise, with an explicit error. -/
theorem Passed.conditions (H : C.Passed s) {U r : ℝ → Fin C.n → ℝ} {M ρ τ ζ : ℝ}
    (hU : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ i,
      HasDerivAt (fun x => U x i) (x⁻¹ * ∑ l, C.A x i l * U x l + r x i) x)
    (hr : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ i, |r x i| ≤ C.w i * (ρ * x ^ (τ - 1)))
    (h1 : ∀ i, |U 1 i| ≤ C.w i * M) (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (hf : Filter.Tendsto (fun x => x ^ (-(C.h : ℤ)) * ∑ i : Fin C.n, (C.f.getD i 0 : ℝ) * U x i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ζ)) (hτ : (C.h + 1 + C.kk : ℝ) ≤ τ)
    (c : Fin C.chains.length) (hc : (C.ch c).k ≤ C.kk) {β γ : ℕ} (he : C.errorTest β γ c = true)
    {j : ℕ} (hj : j < C.J) :
    |∑ i : Fin C.n, (stairVal 1 (C.qs c j i) : ℝ) / (C.ch c).Δ * U 1 i -
      if (C.ch c).k = C.kk ∧ j = 0 then ζ else 0| ≤ (M + ρ) / 2 ^ β + 2 ^ γ * ρ := by
  have h2 := H.chainData.conditions hU hr h1 hf (fun c => ?_) c (by
    have : ((C.ch c).k : ℤ) ≤ C.kk := by exact_mod_cast hc
    linarith) hj
  swap
  · have : (0 : ℝ) ≤ (C.ch c).k := Nat.cast_nonneg _
    push_cast
    linarith
  obtain ⟨-, g2, -, hv, -, -, -, -⟩ := H.cols
  have hv : (0 : ℝ) < C.v := by exact_mod_cast hv
  have hΔ : (0 : ℝ) < (C.ch c).Δ := by exact_mod_cast (H.chainInfo c.2).2.1
  have e1 : ∀ i, C.q c j 1 i = (stairVal 1 (C.qs c j i) : ℝ) / (C.ch c).Δ := by
    intro i
    rw [q, stairVal_eq, atR_apply, Int.cast_one]
  have e2 : (((C.ch c).k : ℤ) - (C.kk : ℤ) = 0 ∧ j = 0) ↔ ((C.ch c).k = C.kk ∧ j = 0) := by
    omega
  simp only [e1, e2] at h2
  refine h2.trans ?_
  simp only [errorTest, Bool.and_eq_true] at he
  obtain ⟨⟨h3, h4⟩, h5⟩ := he
  have h3 := Nat.eq_of_beq_eq_true h3
  have h4 : 2 ^ (C.J + 1) * (C.J - 1).factorial * ((C.ch c).num * errSum (C.ch c).e C.wt) * 2 ^ β ≤
      (C.ch c).Δ * C.v * 2 ^ C.σ := Nat.le_of_ble_eq_true h4
  have h5 : 2 ^ (C.J + 1) * (C.J - 1).factorial * C.supSum c ≤ 2 ^ (γ + C.σ) * (C.ch c).Δ :=
    Nat.le_of_ble_eq_true h5
  have e3 : ∑ i, C.b c i * C.w i =
      (C.ch c).num * (errSum (C.ch c).e C.wt : ℝ) / ((C.ch c).Δ * C.v * 2 ^ C.σ) := by
    rw [errSum_eq _ _ (h3.trans g2.symm), g2]
    push_cast
    rw [sum_range, mul_sum, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [b, w]
    field_simp
  have e4 : ∑ i, C.S c i * C.w i = (C.supSum c : ℝ) / ((C.ch c).Δ * 2 ^ C.σ) := by
    have e5 : C.supSum c = ∑ i ∈ range C.n, (∑ m ∈ range C.J,
        ssum (C.qs c m i)) * C.wt.getD i 0 := by
      rw [← natRec_sum]
      simp only [← natRec_sum]
      rfl
    rw [e5]
    push_cast
    rw [sum_range, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [S, w]
    push_cast
    field_simp
  have e6 : 2 * logFactor C.J = 2 ^ (C.J + 1) * (C.J - 1).factorial := by
    rw [logFactor, pow_succ]
    ring
  have h6 : 2 * logFactor C.J * ∑ i, C.b c i * C.w i ≤ 1 / 2 ^ β := by
    rw [e3, e6, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast h4
  have h7 : 2 * logFactor C.J * ∑ i, C.S c i * C.w i ≤ 2 ^ γ := by
    rw [e4, e6, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h8 : ((2 ^ (C.J + 1) * (C.J - 1).factorial * C.supSum c : ℕ) : ℝ) ≤
      ((2 ^ (γ + C.σ) * (C.ch c).Δ : ℕ) : ℝ) := Nat.cast_le.2 h5
    push_cast at h8
    refine h8.trans_eq ?_
    rw [pow_add]
    ring
  calc _ = 2 * logFactor C.J * (∑ i, C.b c i * C.w i) * (M + ρ) +
        2 * logFactor C.J * (∑ i, C.S c i * C.w i) * ρ := by ring
    _ ≤ 1 / 2 ^ β * (M + ρ) + 2 ^ γ * ρ := add_le_add
        (mul_le_mul_of_nonneg_right h6 (by positivity)) (mul_le_mul_of_nonneg_right h7 hρ)
    _ = _ := by ring

end Cert

end QED.Quadrature.EndRow
end
