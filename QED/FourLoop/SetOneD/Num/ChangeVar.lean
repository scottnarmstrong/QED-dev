/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedMatrix
public import QED.FourLoop.SetOneD.Num.ZeroTerms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The change of variable `s = y ^ 2 / (1 - y)`

* `gauge`: the thirty polynomials in `y` by which the functions are multiplied.
* `entryTest`, `entry_tests`: the matrix `aMat` of the limit system and the matrix of the system in
  `y` belong together. The tests compare lists of integers.
* `gauged F`: the thirty functions of a solution `F` of the limit system.
* `input_gauged`: they satisfy `Input`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace QED.FourLoop.QuenchedLoop.Num
noncomputable section
open QED.Quadrature.Residual (lval lval_cons lval_nil plus times scaled lval_plus lval_times
  lval_scaled gmat)
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)
open QED.TwoLoop.UnitVPLink (photonVar)
open QED.FourLoop.QuenchedLoop.Copies
open Red (aNum aCon aExp aDen aMat aDen_ne)

/-! ### Lists -/

/-- All coefficients vanish. -/
def vanish (l : List ℤ) : Bool := l.all fun c => Int.beq' c 0

theorem vanish_sound (y : ℝ) : ∀ {l : List ℤ}, vanish l = true → lval l y = 0
  | [], _ => rfl
  | c :: l, h => by
    rw [vanish, List.all_cons, Bool.and_eq_true] at h
    have h₁ : c = 0 := by simpa using h.1
    rw [lval_cons, vanish_sound y (l := l) h.2, h₁]; simp

/-- Two lists are equal as polynomials. -/
def equal (l l' : List ℤ) : Bool := vanish (plus l (scaled (-1) l'))

theorem equal_sound {l l' : List ℤ} (h : equal l l' = true) (y : ℝ) : lval l y = lval l' y := by
  have := vanish_sound y h
  rw [lval_plus, lval_scaled] at this
  push_cast at this; linarith

/-- The derivative of a polynomial. -/
def derList : List ℤ → List ℤ
  | [] => []
  | _ :: l => plus l (0 :: derList l)

theorem hasDerivAt_lval : ∀ (l : List ℤ) (y : ℝ), HasDerivAt (lval l) (lval (derList l) y) y
  | [], y => hasDerivAt_const y 0
  | c :: l, y => by
    have h := ((hasDerivAt_id y).mul (hasDerivAt_lval l y)).const_add (c : ℝ)
    refine h.congr_deriv ?_
    rw [derList, lval_plus, lval_cons]; simp

/-- A polynomial in `s = y ^ 2 / (1 - y)` times a power of `1 - y`. -/
def homog : List ℤ → List ℤ
  | [] => []
  | c :: l => plus (scaled c (powerOf [1, -1] (l.length + 1))) (0 :: 0 :: homog l)

theorem lval_homog {y : ℝ} (hy : 1 - y ≠ 0) : ∀ l : List ℤ,
    lval (homog l) y = (1 - y) ^ l.length * ev l (photonVar y)
  | [] => by simp [homog, ev_nil]
  | c :: l => by
    have e : lval [1, -1] y = 1 - y := by simp; ring
    rw [homog, lval_plus, lval_scaled, lval_powerOf, e, lval_cons, lval_cons, lval_homog hy l,
      ev_cons, photonVar, List.length_cons]
    field_simp
    push_cast; ring

/-! ### The factors -/

/-- **The factors of the thirty functions.** -/
def gauge : List (List ℤ) :=
  [[0, 0, 0, 0, 4, -16, 29, -31, 20, -7, 1], [0, 0, 0, 0, 16, -96, 280, -520, 673, -628, 424,
    -202, 64, -12, 1], [0, 0, 0, 0, 0, 0, 128, -1024, 4128, -10976, 21320, -31824, 37502,
    -35358, 26775, -16216, 7757, -2865, 787, -151, 18, -1], [1], [0, 0, 4, -4, 1], [0, 0, 8,
    -24, 30, -20, 7, -1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1],
    [1], [1, -1], [1, -1], [1], [1, -1], [0, 0, 4, -4, 1], [0, 0, 4, -8, 5, -1], [0, 0, 4, -12,
    13, -6, 1], [0, 0, 4, -4, 1], [0, 0, 0, 2, -1]]

/-- The denominator of the system without the zeros at the end. -/
def shortDen : List ℤ := [0, 9216, -41472, 88128, -114912, 97920, -54288, 18432, -3168, 144]

theorem shortDen_eq (y : ℝ) : lval shortDen y = lval systemDen y := by
  rw [systemDen_eq]
  simp only [shortDen, lval_cons, lval_nil]
  push_cast; ring

theorem gauge_first (y : ℝ) : lval (gauge.getD 0 []) y = firstFactor y := by
  simp only [gauge, List.getD_cons_zero, lval_cons, lval_nil, firstFactor]
  push_cast; ring

theorem gauge_last (y : ℝ) : lval (gauge.getD 29 []) y = lastFactor y := by
  simp only [gauge, List.getD_cons_zero, List.getD_cons_succ, lval_cons, lval_nil, lastFactor]
  push_cast; ring

/-- The exponent `k` in the denominator of the row `i` of the limit system. -/
def expo (i k : ℕ) : ℕ := (aExp.getD i []).getD k 0

/-- The sum of the exponents. -/
def expoSum (i : ℕ) : ℕ := expo i 0 + expo i 1 + expo i 2 + expo i 3 + expo i 4

/-- The denominator of the row `i` in the variable `y`. -/
def denList (i : ℕ) : List ℤ := scaled (aCon.getD i 0) (times (powerOf [0, 0, 1] (expo i 0))
  (times (powerOf [1, -1, 1] (expo i 1)) (times (powerOf [2, -2, 1] (expo i 2))
    (times (powerOf [4, -4, 1] (expo i 3)) (powerOf [16, -16, 1] (expo i 4))))))

theorem lval_denList {i : ℕ} {y : ℝ} (hy : 1 - y ≠ 0) :
    lval (denList i) y = (1 - y) ^ expoSum i * aDen i (photonVar y) := by
  have e₀ : lval [0, 0, 1] y = (1 - y) * photonVar y := by
    simp [photonVar]; field_simp
  have e₁ : lval [1, -1, 1] y = (1 - y) * (photonVar y + 1) := by
    simp [photonVar]; field_simp; ring
  have e₂ : lval [2, -2, 1] y = (1 - y) * (photonVar y + 2) := by
    simp [photonVar]; field_simp; ring
  have e₃ : lval [4, -4, 1] y = (1 - y) * (photonVar y + 4) := by
    simp [photonVar]; field_simp; ring
  have e₄ : lval [16, -16, 1] y = (1 - y) * (photonVar y + 16) := by
    simp [photonVar]; field_simp; ring
  rw [denList, lval_scaled]
  simp only [lval_times, lval_powerOf, e₀, e₁, e₂, e₃, e₄, mul_pow]
  rw [aDen, expoSum]
  simp only [pow_add, Int.cast_natCast]
  change _ = _ * (_ * (photonVar y ^ expo i 0 * (photonVar y + 1) ^ expo i 1 *
    (photonVar y + 2) ^ expo i 2 * (photonVar y + 4) ^ expo i 3 * (photonVar y + 16) ^ expo i 4))
  ring

/-- The numerator of the limit system. -/
def limitCell (i j : ℕ) : List ℤ := (aNum.getD i []).getD j []

/-- The left side of the identity for the row `i`, without the numerator. -/
def leftList (i : ℕ) : List ℤ :=
  times (gauge.getD i []) (times [0, 2, -1] (times (powerOf [1, -1] (expoSum i)) shortDen))

/-- The right side of the identity for the row `i`, without the numerator. -/
def rightList (i n : ℕ) : List ℤ := times (powerOf [1, -1] (2 + n)) (denList i)

/-- **The entry `i j` of the two systems.** The first case is the case of two zero entries. -/
def entryTest (i j : ℕ) : Bool :=
  ((limitCell i j).isEmpty && (cell i j).isEmpty && !(Nat.beq i j)) ||
    equal (times (homog (limitCell i j)) (leftList i))
      (times (plus (times (cell i j) (gauge.getD j []))
        (scaled (cond (Nat.beq i j) (-1) 0) (times shortDen (derList (gauge.getD i [])))))
        (rightList i (limitCell i j).length))

theorem entry_tests₀ : ∀ i < 10, ∀ j < 29, entryTest i j = true := by decide +kernel
theorem entry_tests₁ : ∀ i < 10, ∀ j < 29, entryTest (10 + i) j = true := by decide +kernel
theorem entry_tests₂ : ∀ i < 9, ∀ j < 29, entryTest (20 + i) j = true := by decide +kernel

theorem entry_tests {i j : ℕ} (hi : i < 29) (hj : j < 29) : entryTest i j = true := by
  rcases lt_or_ge i 10 with h | h
  · exact entry_tests₀ i h j hj
  rcases lt_or_ge i 20 with h' | h'
  · have := entry_tests₁ (i - 10) (by omega) j hj
    rwa [Nat.add_sub_cancel' h] at this
  · have := entry_tests₂ (i - 20) (by omega) j hj
    rwa [Nat.add_sub_cancel' h'] at this

/-- The last function occurs in its own equation only, and there with the function 0. -/
theorem last_tests : (∀ i < 29, cell i 29 = []) ∧ (∀ j < 28, cell 29 (j + 1) = []) ∧
    equal (times shortDen (derList (gauge.getD 29 [])))
      (times (cell 29 29) (gauge.getD 29 [])) = true ∧
    equal (times (times shortDen (gauge.getD 29 [])) [1, -1])
      (times (cell 29 0) (gauge.getD 0 [])) = true := by decide +kernel

/-! ### The entries -/

theorem gmat_eq (y : ℝ) (i j : Fin 30) :
    gmat systemDen systemNum y i j = lval (cell i j) y / lval systemDen y := rfl

/-- **The identity between the two matrices.** -/
theorem entry_eq {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (i j : Fin 29) :
    lval (gauge.getD i []) y * (y * (2 - y) / (1 - y) ^ 2 * aMat (photonVar y) i j) +
      (if i = j then lval (derList (gauge.getD i [])) y else 0) =
    gmat systemDen systemNum y i.castSucc j.castSucc * lval (gauge.getD j []) y := by
  have hu : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  have hd := (systemDen_pos hy).ne'
  have ha := aDen_ne i.2 (photonVar_pos hy)
  rw [gmat_eq, Fin.val_castSucc, Fin.val_castSucc, aMat]
  change _ * (_ * (ev (limitCell i j) _ / _)) + _ = _
  have h := entry_tests i.2 j.2
  rw [entryTest, Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at h
    have hij : i ≠ j := fun e => by simp [e] at h
    rw [h.1.1, h.1.2, ite_eq_right hij, ev_nil, lval_nil]; simp
  · have key := equal_sound h y
    simp only [lval_times, lval_plus, lval_scaled, leftList, rightList, lval_homog hu, lval_powerOf,
      lval_denList hu, shortDen_eq] at key
    have e₁ : lval [1, -1] y = 1 - y := by simp; ring
    have e₂ : lval [0, 2, -1] y = y * (2 - y) := by
      simp only [lval_cons, lval_nil]; push_cast; ring
    have e₃ : ((cond (Nat.beq i j) (-1) 0 : ℤ) : ℝ) * (lval systemDen y *
        lval (derList (gauge.getD i [])) y) = -(lval systemDen y *
          (if i = j then lval (derList (gauge.getD i [])) y else 0)) := by
      by_cases hij : i = j
      · subst hij; simp
      · have : Nat.beq i j = false :=
          Bool.eq_false_iff.mpr fun h => hij (Fin.ext (Nat.eq_of_beq_eq_true h))
        rw [this, ite_eq_right hij]; simp
    rw [e₁, e₂, e₃] at key
    generalize (if i = j then lval (derList (gauge.getD i [])) y else 0) = δ at key ⊢
    generalize lval (gauge.getD (i : ℕ) []) y = p at key ⊢
    generalize lval (gauge.getD (j : ℕ) []) y = q at key ⊢
    generalize lval (cell i j) y = c at key ⊢
    generalize ev (limitCell i j) (photonVar y) = a at key ⊢
    generalize (limitCell i j).length = n at key
    generalize expoSum i = m at key
    generalize lval systemDen y = D at key hd ⊢
    generalize aDen i (photonVar y) = b at key ha ⊢
    generalize 1 - y = u at key hu ⊢
    have h₁ : p * (y * (2 - y)) * a * D = (c * q - D * δ) * (u ^ 2 * b) := by
      refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n hu) (pow_ne_zero m hu)) ?_
      rw [pow_add] at key
      linear_combination key
    field_simp
    linear_combination h₁

/-! ### The thirty functions -/

/-- **The thirty functions of a solution of the limit system.** -/
def gauged (F : ℝ → Fin 29 → ℝ) (y : ℝ) (i : Fin 30) : ℝ :=
  Fin.lastCases (motive := fun _ => ℝ) (lastFactor y * primitive (fun s => F s 0) y)
    (fun i => lval (gauge.getD i []) y * F (photonVar y) i) i

theorem gauged_last (F : ℝ → Fin 29 → ℝ) (y : ℝ) :
    gauged F y (Fin.last 29) = lastFactor y * primitive (fun s => F s 0) y := by
  rw [gauged, Fin.lastCases_last]

theorem gauged_cast (F : ℝ → Fin 29 → ℝ) (y : ℝ) (i : Fin 29) :
    gauged F y i.castSucc = lval (gauge.getD i []) y * F (photonVar y) i := by
  rw [gauged, Fin.lastCases_castSucc]

theorem hasDerivAt_photonVar {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt photonVar (y * (2 - y) / (1 - y) ^ 2) y := by
  have hu : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  have h := (hasDerivAt_pow 2 y).div ((hasDerivAt_id y).const_sub 1) hu
  refine h.congr_deriv ?_
  simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp; ring

/-- The primitive of a continuous function with the growth. -/
theorem hasDerivAt_primitive {V : ℝ → ℝ} (hV : ∀ s, 0 < s → ContinuousAt V s) (hg : Growth V)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (primitive V) ((1 - y) * V (photonVar y)) y := by
  have hc : ContinuousOn (fun t => (1 - t) * V (photonVar t)) (Ioo 0 1) := fun t ht =>
    ((continuousAt_const.sub continuousAt_id).mul ((hV _ (photonVar_pos ht)).comp
      (hasDerivAt_photonVar ht).continuousAt)).continuousWithinAt
  obtain ⟨C, -, hC⟩ := weighted_bound hg
  have hi : IntegrableOn (fun t => (1 - t) * V (photonVar t)) (Ioo 0 1) :=
    Integrable.of_bound (hc.aestronglyMeasurable measurableSet_Ioo) C
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht => hC t ht))
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hc.continuousAt (Ioo_mem_nhds hy.1 hy.2))
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hy.1.le]
    exact hi.mono_set (Ioo_subset_Ioo_right hy.2.le)
  · exact hc.stronglyMeasurableAtFilter isOpen_Ioo y hy

variable {F : ℝ → Fin 29 → ℝ}

/-- **The functions solve the system in `y`.** -/
theorem isSol_gauged (hF : ∀ s, 0 < s → HasDerivAt F (fun i => ∑ j, aMat s i j * F s j) s)
    (hg : Growth fun s => F s 0) : IsSol (gauged F) := by
  intro y hy
  have hd := (systemDen_pos hy).ne'
  have hs := photonVar_pos hy
  refine hasDerivAt_pi.mpr fun i => ?_
  rw [Fin.sum_univ_castSucc]
  obtain ⟨t₁, t₂, t₃, t₄⟩ := last_tests
  induction i using Fin.lastCases with
  | last =>
    have hV : ∀ s, 0 < s → ContinuousAt (fun s => F s 0) s := fun s h =>
      (hasDerivAt_pi.mp (hF s h) 0).continuousAt
    have h := (hasDerivAt_lval (gauge.getD 29 []) y).mul (hasDerivAt_primitive hV hg hy)
    have e : (fun y => gauged F y (Fin.last 29)) =
        fun y => lval (gauge.getD 29 []) y * primitive (fun s => F s 0) y :=
      funext fun y => by rw [gauged_last, gauge_last]
    rw [e]
    refine h.congr_deriv ?_
    have k₁ := equal_sound t₃ y
    have k₂ := equal_sound t₄ y
    have e₁ : lval [1, -1] y = 1 - y := by simp; ring
    simp only [lval_times, shortDen_eq, e₁] at k₁ k₂
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => ?_]
    · rw [gmat_eq, gmat_eq, gauged_last, gauged_cast, ← gauge_last]
      change _ = lval (cell 29 0) y / _ * (_ * F (photonVar y) 0) + 0 +
        lval (cell 29 29) y / _ * _
      have k₁' : lval (derList (gauge.getD 29 [])) y =
          lval (cell 29 29) y / lval systemDen y * lval (gauge.getD 29 []) y := by
        rw [div_mul_eq_mul_div, eq_div_iff hd]; linarith
      have k₂' : lval (gauge.getD 29 []) y * (1 - y) =
          lval (cell 29 0) y / lval systemDen y * lval (gauge.getD 0 []) y := by
        rw [div_mul_eq_mul_div, eq_div_iff hd]; linarith
      change _ + lval (gauge.getD 29 []) y * ((1 - y) * F (photonVar y) 0) = _ * (lval
        (gauge.getD 0 []) y * F (photonVar y) 0) + 0 + _
      rw [k₁', ← mul_assoc (lval (gauge.getD 29 []) y), k₂']; ring
    · rw [gmat_eq]
      change lval (cell 29 (j + 1)) y / _ * _ = 0
      rw [t₂ j j.2]; simp
  | cast i =>
    have h₁ := (hasDerivAt_pi.mp (hF _ hs) i).comp y (hasDerivAt_photonVar hy)
    have h := (hasDerivAt_lval (gauge.getD i []) y).mul h₁
    have e : (fun y => gauged F y i.castSucc) =
        fun y => lval (gauge.getD i []) y * F (photonVar y) i := funext fun y => gauged_cast F y i
    rw [e]
    refine h.congr_deriv ?_
    have z : gmat systemDen systemNum y i.castSucc (Fin.last 29) = 0 := by
      rw [gmat_eq]
      change lval (cell i 29) y / _ = 0
      rw [t₁ i i.2]; simp
    rw [z, zero_mul, add_zero]
    simp only [gauged_cast, ← mul_assoc, ← entry_eq hy i, add_mul]
    rw [Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [add_comm]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- **The thirty functions of a solution of the limit system** satisfy the hypotheses of the
numerical integration. -/
theorem input_gauged (hF : ∀ s, 0 < s → HasDerivAt F (fun i => ∑ j, aMat s i j * F s j) s)
    (hg : Growth fun s => F s 0) : Input (gauged F) fun s => F s 0 where
  sol := isSol_gauged hF hg
  first y _ := by
    rw [← gauge_first]
    exact gauged_cast F y 0
  last y _ := gauged_last F y
  growth := hg

end
end QED.FourLoop.QuenchedLoop.Num
end
