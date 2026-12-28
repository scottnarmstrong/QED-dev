/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.Number
public import QED.FourLoop.Passage.Quotient
public import QED.FourLoop.Passage.RowPoly
import Mathlib.Algebra.BigOperators.Field

/-!
# The expansion of the matrix and of the rows, from a finite test

A certificate gives the coefficients of a row as quotients of two polynomials in `x` and `d - 4`,
which are read off from numbers. Their expansion in `d - 4` has the coefficients `a l / e`, where
the polynomials `a l` and `e` in `x` are stored as lists of integers. `entTest` compares the
coefficients of finitely many powers of `d - 4`; this is a test with integers.

* `Cert.tendsto_of_test`: the expansion of one coefficient, with powers of `d - 4` in front and
  below;
* `Ents`: the stored expansion of the matrix; `Ents.matrix`, `Ents.cont`: the fields `matrix` and
  `cont` of `Orders.Passed`;
* `Red.tendsto_target`: the field `target` of `Orders.Passed`, for a factor `h` with a known
  expansion;
* `Rel.tendsto_row`: the field `row` of `Rel.Passed`;
* `evp_ne_zero_of_factors`: a polynomial does not vanish where its factors do not vanish.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open Filter Topology Set Matrix
open QED.Algebra.RowCert QED.FourLoop.Passage QED.FourLoop.Passage.Packed
open QED.FourLoop.SetThree.Num (toFour toFour_dims toFour_pos)

noncomputable section

variable {N : ℕ}

/-! ### Lists of coefficients -/

/-- All coefficients are zero. -/
def zeroL (l : List ℤ) : Bool := List.rec true (fun c _ ih => and (Int.beq' c 0) ih) l

theorem evp_of_zeroL {l : List ℤ} (h : zeroL l = true) (x : ℝ) : evp l x = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    rw [evp_cons, ih h2, (Int.beq'_eq _ _).mp h1]
    simp

/-- The sum of polynomials. -/
def sumL (l : List (List ℤ)) : List ℤ := List.rec [] (fun x _ ih => addL x ih) l

theorem evp_sumL (l : List (List ℤ)) (x : ℝ) : evp (sumL l) x = (l.map fun p => evp p x).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change evp (addL p (sumL l)) x = _
    rw [evp_addL, ih, List.map_cons, List.sum_cons]

/-- The product of factors with a constant. -/
def prodL (c : ℤ) (F : List (List ℤ)) : List ℤ := List.rec [c] (fun f _ ih => mulL f ih) F

theorem evp_prodL (c : ℤ) (F : List (List ℤ)) (x : ℝ) : evp (prodL c F) x = c * pevp F x := by
  induction F with
  | nil => simp [prodL, evp, pevp]
  | cons f F ih =>
    change evp (mulL f (prodL c F)) x = _
    rw [evp_mulL, ih]
    simp only [pevp, List.map_cons, List.prod_cons]
    ring

/-- The polynomial `l` is `c` times the product of the factors. -/
def factorTest (l : List ℤ) (c : ℤ) (F : List (List ℤ)) : Bool :=
  !Int.beq' c 0 && zeroL (addL l (scaleL (-1) (prodL c F)))

/-- **A polynomial does not vanish where its factors do not vanish.** -/
theorem evp_ne_zero_of_factors {l : List ℤ} {c : ℤ} {F : List (List ℤ)}
    (h : factorTest l c F = true) {x : ℝ} (hF : ∀ f ∈ F, evp f x ≠ 0) : evp l x ≠ 0 := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  have h3 := evp_of_zeroL h2 x
  rw [evp_addL, evp_scaleL, evp_prodL] at h3
  have h4 : c ≠ 0 := fun h0 => by
    subst h0
    exact absurd h1 (by decide)
  have h5 : pevp F x ≠ 0 := List.prod_ne_zero fun h0 => by
    obtain ⟨f, hf, h6⟩ := List.mem_map.1 h0
    exact hF f hf h6
  have h6 : evp l x = c * pevp F x := by push_cast at h3; linarith
  rw [h6]
  exact mul_ne_zero (Int.cast_ne_zero.2 h4) h5

/-! ### The coefficients of the polynomials of a certificate -/

/-- The coefficients in `x` of the order `t` in `d - 4` of the polynomial read off from `g`. -/
def coefL (P : QED.Algebra.RowCert.Box) (g t : ℕ) : List ℤ :=
  bif Nat.blt t P.E then (List.range P.D).map fun i => P.digit g i t else []

theorem blt_true {a b : ℕ} (h : a < b) : Nat.blt a b = true := by simpa using h

theorem blt_false {a b : ℕ} (h : b ≤ a) : Nat.blt a b = false := by
  rw [Bool.eq_false_iff]
  simpa using h

theorem evp_map_range (f : ℕ → ℤ) (n : ℕ) (x : ℝ) :
    evp ((List.range n).map f) x = ∑ i ∈ Finset.range n, (f i : ℝ) * x ^ i := by
  induction n generalizing f with
  | zero => simp [evp]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, evp_cons, ih, Finset.sum_range_succ',
      Finset.mul_sum, add_comm]
    simp only [Function.comp_apply, pow_zero, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring

theorem evp_coefL (P : QED.Algebra.RowCert.Box) (g t : ℕ) (x : ℝ) :
    evp (coefL P g t) x = coefAt (P.pol g) t x := by
  rw [coefAt, Box.pol, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' (Finset.range P.E) t]
  by_cases h : t < P.E
  · rw [coefL, blt_true h, Bool.cond_true, evp_map_range,
      ite_eq_left (Finset.mem_range.2 h), Polynomial.eval₂_finsetSum]
    simp [Polynomial.eval₂_monomial]
  · rw [coefL, blt_false (not_lt.1 h), Bool.cond_false,
      ite_eq_right (by simpa using h), Polynomial.eval₂_zero]
    rfl

theorem coefL_of_le {P : QED.Algebra.RowCert.Box} {g t : ℕ} (h : P.E ≤ t) : coefL P g t = [] := by
  rw [coefL, blt_false h, Bool.cond_false]

theorem ev_pol (P : QED.Algebra.RowCert.Box) (g : ℕ) (x y : ℝ) :
    ev x y (P.pol g) = ∑ t ∈ Finset.range P.E, evp (coefL P g t) x * y ^ t := by
  rw [Box.pol, map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [ev_monomial, coefL, blt_true (Finset.mem_range.1 ht), Bool.cond_true,
    evp_map_range, Polynomial.eval₂_finsetSum]
  simp [Polynomial.eval₂_monomial]

/-! ### The test -/

/-- The coefficients of the order `t` of the numerator of the function `j`, without the sign. -/
def Cert.numL (C : Cert N) (j : Fin N) (t : ℕ) : List ℤ :=
  sumL (((List.finRange C.l).filter fun i => decide (C.σ i = j)).map fun i => coefL C.P (C.g i) t)

/-- The quotient of the polynomials that the certificate gives for the function `j`. -/
def Cert.quot (C : Cert N) (d x : ℝ) (j : Fin N) : ℝ :=
  -(∑ i, if C.σ i = j then ev x (d - 4) (C.P.pol (C.g i)) else 0) / ev x (d - 4) (C.P.pol C.g₀)

/-- **The test for the expansion** of the quotient of the function `j` times
`(d - 4) ^ s / (d - 4) ^ κ`, up to the order `n`: its coefficient of the order `l` is `a l / e`. -/
def Cert.entTest (C : Cert N) (j : Fin N) (s κ n : ℕ) (e : List ℤ) (a : List (List ℤ)) : Bool :=
  (List.range (κ + C.ρ + n + 1)).all fun t => zeroL (addL
    (bif Nat.ble s t then mulL e (C.numL j (t - s)) else [])
    (sumL ((List.range (n + 1)).map fun l =>
      bif Nat.ble (κ + l) t then mulL (coefL C.P C.g₀ (t - (κ + l))) (a.getD l []) else [])))

theorem evp_bif (b : Bool) (l : List ℤ) (x : ℝ) :
    evp (bif b then l else []) x = if b = true then evp l x else 0 := by cases b <;> rfl

theorem sum_filter_map {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    ((l.filter fun i => decide (p i)).map f).sum = (l.map fun i => if p i then f i else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons, ih,
        List.map_cons, List.sum_cons, ite_eq_left h]
    · rw [List.filter_cons_of_neg (by simpa using h), ih, List.map_cons, List.sum_cons,
        ite_eq_right h, zero_add]

theorem Cert.evp_numL (C : Cert N) (j : Fin N) (t : ℕ) (x : ℝ) :
    evp (C.numL j t) x = ∑ i, if C.σ i = j then evp (coefL C.P (C.g i) t) x else 0 := by
  rw [Cert.numL, evp_sumL, List.map_map, sum_filter_map, Fin.sum_univ_def]
  rfl

theorem Cert.evp_numL_of_le (C : Cert N) (j : Fin N) {t : ℕ} (h : C.P.E ≤ t) (x : ℝ) :
    evp (C.numL j t) x = 0 := by
  rw [Cert.evp_numL]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coefL_of_le h]
  simp [evp]

/-- **The expansion of one coefficient of a certificate.** -/
theorem Cert.tendsto_of_test {C : Cert N} {j : Fin N} {s κ n : ℕ} {e : List ℤ} {a : List (List ℤ)}
    (h : C.entTest j s κ n e a = true) (hlow : C.P.low C.ρ C.g₀ = true) {x₀ : ℝ}
    (h0 : evp (coefL C.P C.g₀ C.ρ) x₀ ≠ 0) (he : evp e x₀ ≠ 0) {m : ℕ} (hm : m ≤ n) :
    Tendsto (fun w : ℝ × ℝ => expRem (w.1 - 4) (fun l => evp (a.getD l []) w.2 / evp e w.2)
      (C.quot w.1 w.2 j * (w.1 - 4) ^ s / (w.1 - 4) ^ κ) m) (toFour ×ˢ 𝓝 x₀)
        (𝓝 (evp (a.getD m []) x₀ / evp e x₀)) := by
  have hq0 (r : ℕ) (hr : r < C.ρ) (x : ℝ) : evp (coefL C.P C.g₀ r) x = 0 := by
    rw [evp_coefL, coefAt, Box.low_sound hlow r hr, Polynomial.eval₂_zero]
  have h1 := tendsto_expRem_quot (N := C.P.E + s) (ρ := C.ρ) (κ := κ) (n := m) (x₀ := x₀)
    (p := fun t x => if s ≤ t then -evp (C.numL j (t - s)) x else 0)
    (q := fun t x => evp (coefL C.P C.g₀ t) x)
    (A := fun l x => evp (a.getD l []) x / evp e x)
    (fun t => by
      by_cases ht : s ≤ t
      · simp only [ht, ite_true]
        exact (continuous_evp _).neg.continuousAt
      · simp only [ht, ite_false]
        exact continuousAt_const)
    (fun t => (continuous_evp _).continuousAt)
    (fun l _ => (continuous_evp _).continuousAt.div (continuous_evp _).continuousAt he)
    (fun t ht x => by
      rw [ite_eq_left (by omega), C.evp_numL_of_le j (by omega), neg_zero])
    (fun t ht x => by rw [coefL_of_le (by omega)]; rfl) hq0 h0 fun t ht => ?_
  · refine h1.congr fun w => ?_
    congr 1
    have h2 (y : ℝ) : ∑ t ∈ Finset.range (C.P.E + s),
        (if s ≤ t then -evp (C.numL j (t - s)) w.2 else 0) * y ^ t =
          y ^ s * -∑ i, if C.σ i = j then ev w.2 y (C.P.pol (C.g i)) else 0 := by
      rw [sum_shift (fun r => -evp (C.numL j r) w.2) y (N := C.P.E) le_rfl fun r hr => by
        rw [C.evp_numL_of_le j hr, neg_zero]]
      simp only [neg_mul, Finset.sum_neg_distrib, Cert.evp_numL, ev_pol, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    have h3 (y : ℝ) : ∑ r ∈ Finset.range (C.P.E + s), evp (coefL C.P C.g₀ r) w.2 * y ^ r =
        ev w.2 y (C.P.pol C.g₀) := by
      rw [ev_pol, Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range s), add_zero]
      intro r _
      rw [coefL_of_le (Nat.le_add_right _ _)]
      simp [evp]
    rw [h2, h3, Cert.quot]
    ring
  · have h2 := evp_of_zeroL (List.all_eq_true.1 h t (List.mem_range.2 (by omega)))
    filter_upwards [(continuous_evp e).continuousAt.eventually_ne he] with x hx
    have h3 := h2 x
    rw [evp_addL, evp_bif, evp_sumL, List.map_map, evp_mulL] at h3
    simp only [Function.comp_def, evp_bif, evp_mulL, Nat.ble_eq] at h3
    have h4 : ((List.range (n + 1)).map fun l => if κ + l ≤ t then
        evp (coefL C.P C.g₀ (t - (κ + l))) x * evp (a.getD l []) x else 0).sum =
        ∑ l ∈ Finset.range (m + 1), if κ + l ≤ t then
          evp (coefL C.P C.g₀ (t - (κ + l))) x * evp (a.getD l []) x else 0 := by
      rw [show ((List.range (n + 1)).map fun l => if κ + l ≤ t then
        evp (coefL C.P C.g₀ (t - (κ + l))) x * evp (a.getD l []) x else 0).sum =
        ∑ l ∈ Finset.range (n + 1), if κ + l ≤ t then
          evp (coefL C.P C.g₀ (t - (κ + l))) x * evp (a.getD l []) x else 0 from rfl]
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hl => ?_).symm
      have hl := mt Finset.mem_range.2 hl
      split_ifs
      · rw [hq0 _ (by omega), zero_mul]
      · rfl
    rw [h4] at h3
    rw [← mul_right_inj' hx, Finset.mul_sum]
    have h5 : ∑ l ∈ Finset.range (m + 1), evp e x * ((if κ + l ≤ t then
        evp (coefL C.P C.g₀ (t - (κ + l))) x else 0) * (evp (a.getD l []) x / evp e x)) =
        ∑ l ∈ Finset.range (m + 1), if κ + l ≤ t then
          evp (coefL C.P C.g₀ (t - (κ + l))) x * evp (a.getD l []) x else 0 := by
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs
      · field_simp
      · simp
    rw [h5]
    split_ifs at h3 ⊢ <;> linarith

/-! ### The matrix of the system -/

/-- The value at a complex point of the lowest coefficient, as in `Red.Passed`. -/
theorem evp_lead {P : QED.Algebra.RowCert.Box} {g t : ℕ} {x : ℝ}
    (h : ((P.pol g).coeff t).eval₂ (Int.castRingHom ℂ) (x : ℂ) ≠ 0) : evp (coefL P g t) x ≠ 0 := by
  rw [evp_coefL, coefAt]
  intro h0
  refine h ?_
  have h1 := Polynomial.hom_eval₂ ((P.pol g).coeff t) (Int.castRingHom ℝ) Complex.ofRealHom x
  rw [RingHom.ext_int (Complex.ofRealHom.comp (Int.castRingHom ℝ)) (Int.castRingHom ℂ)] at h1
  exact h1.symm.trans (by rw [h0, map_zero])

/-- **The stored expansion of the matrix**: the coefficient of the order `l` of the entry `(i, j)`
is the quotient of the polynomials `a i j` with the number `l` and `e i j`. -/
structure Ents (N : ℕ) where
  e : Fin N → Fin N → List ℤ
  a : Fin N → Fin N → List (List ℤ)

/-- The matrices of the orders. -/
def Ents.mats (M : Ents N) (l : ℕ) (x : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  of fun i j => evp ((M.a i j).getD l []) x / evp (M.e i j) x

/-- **The finite checks of the stored expansion.** -/
structure Ents.Ok (M : Ents N) (D : Red N) (o : Fin N → ℕ) : Prop where
  test : ∀ i j, (D.row i).entTest j (D.k j) (D.k i) (o i) (M.e i j) (M.a i j) = true
  low : ∀ i, (D.row i).P.low (D.row i).ρ (D.row i).g₀ = true
  /-- The common denominators vanish at most in the set `bad`: see `evp_ne_zero_of_factors`. -/
  den : ∀ i j, ∀ x : ℝ, 0 < x → x ∉ D.bad → evp (M.e i j) x ≠ 0
  /-- The orders are closed. -/
  closed : ∀ i j, ∀ a < o i, o j + a < o i → zeroL ((M.a i j).getD a []) = true

variable {M : Ents N} {D : Red N} {o : Fin N → ℕ}

/-- **The field `matrix` of `Orders.Passed`.** -/
theorem Ents.Ok.matrix (h : M.Ok D o) {T : ℝ → ℝ} (hD : D.Passed T) (i j : Fin N) (n : ℕ)
    (hn : n ≤ o i) (x₀ : ℝ) (h0 : 0 < x₀) (hb : x₀ ∉ D.bad) : Tendsto (fun p : ℝ × ℝ =>
      expRem (p.1 - 4) (fun l => M.mats l p.2 i j) (D.sys p.1 p.2 i j) n) (toFour ×ˢ 𝓝 x₀)
        (𝓝 (M.mats n x₀ i j)) :=
  Cert.tendsto_of_test (h.test i j) (h.low i) (evp_lead (hD.rowLead i x₀ h0 hb))
    (h.den i j x₀ h0 hb) hn

/-- **The field `cont` of `Orders.Passed`.** -/
theorem Ents.Ok.cont (h : M.Ok D o) (i j : Fin N) (n : ℕ) (x₀ : ℝ) (h0 : 0 < x₀)
    (hb : x₀ ∉ D.bad) : ContinuousAt (fun x => M.mats n x i j) x₀ :=
  (continuous_evp _).continuousAt.div (continuous_evp _).continuousAt (h.den i j x₀ h0 hb)

/-- **The field `closed` of `Orders.Passed`.** -/
theorem Ents.Ok.mats_eq_zero (h : M.Ok D o) (i j : Fin N) (a : ℕ) (ha : o j + a < o i) (x : ℝ) :
    M.mats a x i j = 0 := by
  rw [Ents.mats, of_apply, evp_of_zeroL (h.closed i j a (by omega) ha), zero_div]

/-! ### The rows at `x = 1` -/

theorem eval₂_one_ne {P : QED.Algebra.RowCert.Box} {g t : ℕ}
    (h : ((P.pol g).coeff t).eval₂ (Int.castRingHom ℂ) 1 ≠ 0) : evp (coefL P g t) 1 ≠ 0 :=
  evp_lead (by rwa [Complex.ofReal_one])

/-- The expansion of one coefficient of a certificate at `x = 1`. -/
theorem Cert.tendsto_one_of_test {C : Cert N} {j : Fin N} {s κ n : ℕ} {e : List ℤ}
    {a : List (List ℤ)} (h : C.entTest j s κ n e a = true) (hlow : C.P.low C.ρ C.g₀ = true)
    (h0 : ((C.P.pol C.g₀).coeff C.ρ).eval₂ (Int.castRingHom ℂ) 1 ≠ 0) (he : evp e 1 ≠ 0) {m : ℕ}
    (hm : m ≤ n) :
    Tendsto (fun d : ℝ => expRem (d - 4) (fun l => evp (a.getD l []) 1 / evp e 1)
      (C.quot d 1 j * (d - 4) ^ s / (d - 4) ^ κ) m) toFour (𝓝 (evp (a.getD m []) 1 / evp e 1)) :=
  (Cert.tendsto_of_test h hlow (eval₂_one_ne h0) he hm).comp tendsto_single

/-- **The field `row` of `Rel.Passed`.** The coefficients of the row are the values at `x = 1` of
the stored polynomials. -/
theorem Rel.tendsto_row {R : Rel N} (hlow : R.C.P.low R.C.ρ R.C.g₀ = true)
    (hlead : ((R.C.P.pol R.C.g₀).coeff R.C.ρ).eval₂ (Int.castRingHom ℂ) 1 ≠ 0) {i : Fin N}
    {e : List ℤ} {a : List (List ℤ)}
    (h : R.C.entTest i (R.P + R.z + D.k i) R.κ R.P e a = true) (he : evp e 1 ≠ 0)
    (hτ : ∀ l ≤ R.P, R.τ l i = evp (a.getD l []) 1 / evp e 1) (n : ℕ) (hn : n ≤ R.P) :
    Tendsto (fun d => expRem (d - 4) (fun l => R.τ l i)
      ((d - 4) ^ (R.P + R.z) * R.C.coeff D.k R.κ d 1 i) n) toFour (𝓝 (R.τ n i)) := by
  rw [hτ n hn]
  refine (Cert.tendsto_one_of_test h hlow hlead he hn).congr fun d => ?_
  rw [expRem_congr _ fun l hl => (hτ l (hl.le.trans hn)).symm]
  congr 1
  rw [Cert.coeff, Cert.quot, pow_add _ (R.P + R.z)]
  ring

/-- **The field `target` of `Orders.Passed`.** The factor `h` of the target has an expansion with
the coefficients `β`; the row has the coefficients of the product. -/
theorem Red.tendsto_target {T : ℝ → ℝ} (hD : D.Passed T) {P : ℕ} {β : ℕ → ℝ}
    (hβ : ∀ n ≤ P, Tendsto (fun d => expRem (d - 4) β (D.h d) n) toFour (𝓝 (β n))) {i : Fin N}
    {e : List ℤ} {a : List (List ℤ)} (h : D.one.entTest i (P + D.k i) 0 P e a = true)
    (he : evp e 1 ≠ 0) (n : ℕ) (hn : n ≤ P) :
    Tendsto (fun d => expRem (d - 4) (conv (fun l => evp (a.getD l []) 1 / evp e 1) β)
      ((d - 4) ^ P * D.tar d i) n) toFour
        (𝓝 (conv (fun l => evp (a.getD l []) 1 / evp e 1) β n)) := by
  have h1 := tendsto_expRem_mul (l := toFour) (h := fun d => d - 4)
    (toFour_dims.mono fun d hd => (sub_pos.2 hd.1).ne')
    (α := fun l _ => evp (a.getD l []) 1 / evp e 1) (β := fun l _ => β l)
    (u := fun d => D.one.quot d 1 i * (d - 4) ^ (P + D.k i) / (d - 4) ^ 0) (v := D.h)
    (a := fun l => evp (a.getD l []) 1 / evp e 1) (b := β) (n := n)
    (fun _ _ => tendsto_const_nhds)
    (Cert.tendsto_one_of_test h hD.one.low hD.oneLead he hn) fun k hk => hβ k (hk.trans hn)
  refine h1.congr fun d => ?_
  congr 1
  rw [Red.tar, Cert.coeff, Cert.quot, pow_add]
  ring

end

end QED.FourLoop.LoopB.Passage
