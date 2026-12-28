/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegCheck
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The first coefficients of a row at the centre of a leg

At a singular point and at infinity the first coefficients of the row matter, not only its size.
`rowPol` is the polynomial with integer coefficients that belongs to one component of the row and
one power of the logarithm. The test `lowTest` compares its first coefficients with given integers
(`lowTest_sound`). It needs only the value of the polynomial at `2 ^ w`, modulo a power of `2 ^ w`.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Polynomial Finset
open QED.Quadrature.ComplexPanel (bindN bindN_eq bindZ bindZ_eq)

noncomputable section

/-! ### The polynomials of a row -/

/-- **The polynomial of a component of the row**: the function `j`, the power `t` of the logarithm
and the order `b`. -/
def rowPol (G : Geo) (W : ITree (Fn (List (List ℕ)))) (U : ℕ → ℕ → ℕ → ℤ[X]) (c : Col)
    (j t b : ℕ) : ℤ[X] :=
  ∑ n ∈ range c.e.length, U j t (b + n) * G.e W j (c.e.getD n [])

/-- The first coefficients of a polynomial vanish if its value at a large number is divisible by a
power of this number. -/
theorem coeff_eq_zero_of_dvd {B : ℤ} : ∀ (κ : ℕ) {r : ℤ[X]}, (∀ k, |r.coeff k| < B) →
    B ^ κ ∣ r.eval B → ∀ k < κ, r.coeff k = 0
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | κ + 1, r, hr, h, k, hk => by
    have h1 : r.eval B = r.divX.eval B * B + r.coeff 0 := by
      conv_lhs => rw [← divX_mul_X_add r]
      simp
    have h2 : r.coeff 0 = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd ?_ (hr 0)
      have h3 : B ∣ r.eval B := (Dvd.intro_left (B ^ κ) (pow_succ B κ).symm).trans h
      rw [h1] at h3
      exact (Int.dvd_add_right (Dvd.intro_left _ rfl)).1 h3
    have hB : B ≠ 0 := ((abs_nonneg _).trans_lt (hr 0)).ne'
    rcases k with _ | k
    · exact h2
    · rw [← coeff_divX]
      refine coeff_eq_zero_of_dvd κ (fun k => by rw [coeff_divX]; exact hr _) ?_ k (by omega)
      rw [h1, h2, add_zero, pow_succ] at h
      exact Int.dvd_of_mul_dvd_mul_right hB h

/-! ### The program -/

/-- The test `c` at the value at `B` of the polynomial with the coefficients `l`, all of which must
be at most `m`. -/
def hornK (B : ℤ) (m : ℕ) (l : List ℤ) : (ℤ → Bool) → Bool :=
  List.rec (motive := fun _ => (ℤ → Bool) → Bool) (fun c => c 0)
    (fun a _ ih c => bindZ a fun a => and (Nat.ble (Int.natAbs a) m)
      (ih fun h => bindZ (Int.add a (Int.mul B h)) c)) l

/-- The test of one component. The list `l` contains the first coefficients. -/
def lowComp (B : ℕ) (m low : ℕ) (us : List ℕ) (E l : List ℤ) : Bool :=
  conv us E 0 0 0 0 fun p n s t => hornK (Int.ofNat B) m l fun h =>
    bindZ (Int.sub (Int.sub (Int.ofNat (Nat.add p (Nat.mul low t)))
      (Int.ofNat (Nat.add n (Nat.mul low s)))) h) fun z =>
        Nat.beq (Nat.mod (Int.natAbs z) (Nat.pow B l.length)) 0

/-- The test of the column `j`. -/
def lowCol (B m low D T : ℕ) (Y : List ℕ) (U : ITree Vals) (tgt : ℕ → ℕ → ℕ → List ℤ) (j : ℕ)
    (c : Col) : Bool :=
  Fn.rec (fun a q _ o V => evsK (dropL (Nat.sub (Nat.add D a) q) Y) c.e fun E =>
    allBelow (fun t => allBelow (fun b =>
      lowComp B m low (dropL b (logOf t V).1) E (tgt j t b)) o) T) (U.get j)

/-- The tests of all columns. -/
def lowCols (B m low D T : ℕ) (Y : List ℕ) (U : ITree Vals) (tgt : ℕ → ℕ → ℕ → List ℤ)
    (S : List Col) : ℕ → Bool :=
  List.rec (fun _ => true) (fun c _ ih j =>
    and (lowCol B m low D T Y U tgt j c) (ih (Nat.succ j))) S

/-- **The test of the first coefficients** of the row, with the powers `g` of the variable, and
their bound `y`. The list `tgt j t b` contains the first coefficients of the component `b` of the
function `j`, for the power `t` of the logarithm. -/
def lowTest (S : List Col) (L : LegData) (m₁ y : ℕ) (g : ℕ → ℕ) (tgt : ℕ → ℕ → ℕ → List ℤ) : Bool :=
  bindN (Nat.mul (Nat.pow 2 L.v) (Nat.mul y m₁)) fun m => bindN (Nat.pow 2 L.w) fun B =>
  and (and (Nat.ble L.v L.w) (Nat.blt (Nat.mul 2 m) B))
    (withPieces L.w L.σ 0 0 fun ps low =>
      bindN (digSum L.w (fun _ => Nat.pred (Nat.pow 2 L.v)) L.M) fun lim =>
      and (Nat.beq (Nat.land low lim) low) (withFun g (Nat.succ L.D) 0 fun Y =>
        withWide ps L.es.length L.U fun W => treeK [] lim W fun U =>
          lowCols B m low L.D L.es.length Y U tgt S 0))

/-! ### Soundness -/

theorem hornK_sound {B : ℤ} {m : ℕ} : ∀ {l : List ℤ} {c : ℤ → Bool}, hornK B m l c = true →
    (∀ a ∈ l, a.natAbs ≤ m) ∧ c (∑ i ∈ range l.length, l.getD i 0 * B ^ i) = true
  | [], _, h => ⟨by simp, h⟩
  | a :: l, c, h => by
    replace h : bindZ a (fun a => and (Nat.ble (Int.natAbs a) m)
      (hornK B m l fun h => bindZ (Int.add a (Int.mul B h)) c)) = true := h
    rw [bindZ_eq, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := hornK_sound h.2
    rw [bindZ_eq] at h2
    refine ⟨List.forall_mem_cons.2 ⟨Nat.le_of_ble_eq_true h.1, h1⟩, ?_⟩
    rw [List.length_cons, sum_range_succ']
    refine Eq.trans (congrArg c ?_) h2
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    change _ = a + B * _
    rw [mul_sum, add_comm]
    congr 1
    exact sum_congr rfl fun i _ => by ring

/-- The polynomial with given coefficients. -/
def listPol (l : List ℤ) : ℤ[X] := ∑ i ∈ range l.length, C (l.getD i 0) * X ^ i

theorem coeff_listPol (l : List ℤ) (k : ℕ) : (listPol l).coeff k = l.getD k 0 := by
  rw [listPol, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]; rfl

/-- **The soundness of the test of the first coefficients.** -/
theorem lowTest_sound {S : List Col} {L : LegData} {m₁ m₂ y : ℕ} {g : ℕ → ℕ}
    {tgt : ℕ → ℕ → ℕ → List ℤ} {G : Geo} (hD : G.D = L.D)
    (hg : ∀ k ≤ L.D, ((g k : ℕ) : ℤ) = (G.g k).eval (2 ^ L.w))
    (hy : ∀ k ≤ L.D, MulLe (G.g k) y) (h1 : sumTest S m₁ m₂ = true)
    (h2 : lowTest S L m₁ y g tgt = true) : ∀ j < S.length, ∀ t < L.es.length,
      ∀ b < (L.U.get j).o, ∀ i < (tgt j t b).length,
        (rowPol G L.wide L.u (S.getD j default) j t b).coeff i = (tgt j t b).getD i 0 := by
  unfold lowTest at h2
  rw [bindN_eq, bindN_eq, Bool.and_eq_true, Bool.and_eq_true, withPieces_eq, bindN_eq,
    Bool.and_eq_true, withFun_eq, withWide_eq] at h2
  obtain ⟨⟨hv, hw⟩, h4, h5⟩ := h2
  replace hv := Nat.le_of_ble_eq_true hv
  replace hw := Nat.blt_eq.mp hw
  obtain ⟨h6, h7⟩ := treeK_sound h5
  have hl : Fits L.w L.v L.M L.pieces.2 := fits_of_land hv h4
  have hW : ∀ i, ∀ us ∈ (L.wide.get i).u, ∀ x ∈ us, Fits L.w L.v L.M x :=
    fun i us hu x hx => fits_of_land hv (h6 i us hu x hx)
  change lowCols _ _ L.pieces.2 L.D L.es.length _ (L.wide.map (Fn.map (valsOf []))) tgt S 0 = true
    at h7
  obtain ⟨Y, hY₀⟩ : ∃ Y, Y = (List.range' 0 (L.D + 1)).map g := ⟨_, rfl⟩
  have hY : Y.length = G.D + 1 := by simp [hY₀, hD]
  have hY' : ∀ k ≤ G.D, ((Y.getD k 0 : ℕ) : ℤ) = (G.g k).eval (2 ^ L.w) := fun k hk => by
    rw [← hg k (hD ▸ hk), getD_of_lt 0 _ (by rw [hY]; omega)]
    simp [hY₀]
  have key : ∀ (R : List Col) (j₀ : ℕ), lowCols (Nat.pow 2 L.w)
      (Nat.mul (Nat.pow 2 L.v) (Nat.mul y m₁)) L.pieces.2 L.D L.es.length Y
        (L.wide.map (Fn.map (valsOf []))) tgt R j₀ = true → ∀ j < R.length,
          lowCol (Nat.pow 2 L.w) (Nat.mul (Nat.pow 2 L.v) (Nat.mul y m₁)) L.pieces.2 L.D
            L.es.length Y (L.wide.map (Fn.map (valsOf []))) tgt (j₀ + j) (R.getD j default) =
              true := by
    intro R
    induction R with
    | nil => intro _ _ j hj; exact absurd hj (Nat.not_lt_zero _)
    | cons c R ih =>
      intro j₀ h j hj
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
      cases j with
      | zero => exact h1
      | succ j =>
        have h3 := ih _ h2 j (Nat.lt_of_succ_lt_succ hj)
        rw [show j₀ + (j + 1) = j₀ + 1 + j by omega]
        exact h3
  intro j hj t ht b hb
  have h8 := key S 0 (hY₀ ▸ h7) j hj
  rw [zero_add, lowCol, ITree.get_map] at h8
  set c := S.getD j default with hc
  replace h8 : evsK (dropL (Nat.sub (Nat.add L.D (L.wide.get j).a) (L.wide.get j).q) Y) c.e
      (fun E => allBelow (fun t => allBelow (fun b => lowComp (Nat.pow 2 L.w)
        (Nat.mul (Nat.pow 2 L.v) (Nat.mul y m₁)) L.pieces.2
          (dropL b (logOf t (valsOf [] (L.wide.get j).u)).1) E (tgt j t b)) (L.wide.get j).o)
            L.es.length) = true := h8
  obtain ⟨h9, h10⟩ := evsK_sound h8
  have h11 := allBelow_sound (allBelow_sound h10 t ht) b (by rwa [wide_o])
  rw [logOf_valsOf, dropL_eq (Nat.sub _ _)] at h11
  rw [dropL_eq] at h9
  simp only [List.length_drop] at h9
  obtain ⟨X, Z, a1, a2⟩ := conv_sound L.pieces.2 ((L.wide.get j).u.getD t []) b
    (c.e.map fun l => dot l (Y.drop (Nat.sub (Nat.add L.D (L.wide.get j).a) (L.wide.get j).q)))
  obtain ⟨p, n, s, t', h12, h13, h14⟩ := a1 _ _ _ _ _ h11
  obtain ⟨h15, h16⟩ := hornK_sound h12
  rw [bindZ_eq] at h16
  -- the polynomial, minus the one with the given coefficients
  have hE (l : List ℤ) (hl : l ∈ c.e) : l.length ≤ Y.length -
      (G.D + (L.wide.get j).a - (L.wide.get j).q) := by rw [hD]; exact h9 l hl
  have h17 : (rowPol G L.wide L.u c j t b).eval (2 ^ L.w) = X - L.pieces.2 * Z := by
    rw [a2, rowPol, eval_finsetSum, List.length_map]
    refine sum_congr rfl fun n hn => ?_
    have hn' := mem_range.1 hn
    rw [eval_mul, getD_of_lt 0 _ (by simpa using hn'), List.getElem_map, ← getD_of_lt [] _ hn',
      Geo.e, ← dot_drop hY hY' (hE _ (getD_mem _ _ hn')), hD]
    congr 1
    exact eval_upol hl (fits_num (i := j) (t := t) (n := b + n) hl hW)
  have hmem := (sumTest_sound h1 c (hc ▸ getD_mem default S hj)).1
  have h18 : CfLe (rowPol G L.wide L.u c j t b) (2 ^ L.v * (y * m₁)) := by
    refine (CfLe.sum (B := fun n => 2 ^ L.v * (absSum (c.e.getD n []) * y)) _
      fun n hn => ?_).mono ?_
    · exact pol_mulLe (fun k hk => hy k (hD ▸ hk))
        (hY ▸ hE _ (getD_mem _ _ (mem_range.1 hn))) _ _ (cfLe_legPol hl hW)
    · rw [← mul_sum, ← sum_mul, ← sumAbs_eq, mul_comm y]
      gcongr
  have h19 := coeff_eq_zero_of_dvd (B := 2 ^ L.w) (tgt j t b).length
    (r := rowPol G L.wide L.u c j t b - listPol (tgt j t b)) (fun k => ?_) ?_
  · intro i hi
    have := h19 i hi
    rw [coeff_sub, coeff_listPol] at this
    linarith
  · have h20 : |(listPol (tgt j t b)).coeff k| ≤ (2 ^ L.v * (y * m₁) : ℕ) := by
      rw [coeff_listPol]
      by_cases hk : k < (tgt j t b).length
      · have := h15 _ (getD_mem 0 _ hk)
        rw [← Int.natCast_natAbs]
        exact_mod_cast this
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hk)]
        exact abs_zero.trans_le (Int.natCast_nonneg _)
    rw [coeff_sub]
    refine (abs_sub _ _).trans_lt ((add_le_add (h18 k) h20).trans_lt ?_)
    replace hw : 2 * (2 ^ L.v * (y * m₁)) < 2 ^ L.w := hw
    rw [← two_mul]
    exact_mod_cast hw
  · have h20 : (listPol (tgt j t b)).eval (2 ^ L.w) = ∑ i ∈ range (tgt j t b).length,
        (tgt j t b).getD i 0 * (2 ^ L.w) ^ i := by simp [listPol, eval_finsetSum]
    replace h16 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h16)
    rw [eval_sub, h17, h20, ← Int.dvd_natAbs, show ((2 : ℤ) ^ L.w) ^ (tgt j t b).length =
      ((Nat.pow (Nat.pow 2 L.w) (tgt j t b).length : ℕ) : ℤ) from (by simp)]
    refine Int.natCast_dvd_natCast.2 (h16.trans (dvd_of_eq (congrArg Int.natAbs ?_)))
    change ((p + L.pieces.2 * t' : ℕ) : ℤ) - ((n + L.pieces.2 * s : ℕ) : ℤ) - _ = _
    have h21 : (Int.ofNat (Nat.pow 2 L.w)) = 2 ^ L.w := by simp
    rw [h21]
    push_cast
    simp only [Nat.cast_zero, sub_zero, zero_add] at h13 h14
    linear_combination h13 - (L.pieces.2 : ℤ) * h14

end

end QED.FourLoop.Passage.Leg
