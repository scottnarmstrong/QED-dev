/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LineBound
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The finite sum of a bound with natural numbers

`LineBound.total` is a finite sum of products of values of the Gamma function and of powers. Here
it is bounded by a function that computes with natural numbers only. A number `v` stands for the
bound `v / unit`; each operation rounds up. An exponent is `(p - q) / den`.

* `gamUp`, `powUp`: upper bounds for `Γ (m / den)` and `c ^ (m / den)`;
* `oneUp`: the bound for the integral of one variable;
* `totUp`: **the bound for the sum**, with `total_le_totUp`.
-/

@[expose] public section

open QED.DimReg.LineBound Function
open scoped ENNReal

namespace QED.DimReg.GaussCert

/-! ### Rounding -/

/-- The number that stands for `1`. -/
def unit : ℕ := 1048576

/-- The number of a natural number. -/
noncomputable def ofUnit (v : ℕ) : ℝ := v / unit

theorem unit_pos : (0 : ℝ) < unit := by norm_num [unit]

theorem ofUnit_nonneg (v : ℕ) : 0 ≤ ofUnit v := by unfold ofUnit; positivity

theorem ofUnit_unit : ofUnit unit = 1 := div_self unit_pos.ne'

theorem ofUnit_add (v w : ℕ) : ofUnit (v + w) = ofUnit v + ofUnit w := by
  rw [ofUnit, Nat.cast_add, add_div]; rfl

/-- A product, rounded up. -/
def mulUp (v w : ℕ) : ℕ := v * w / unit + 1

/-- A quotient, rounded up. -/
def divUp (a b : ℕ) : ℕ := unit * a / b + 1

theorem lt_div_add_one (a : ℕ) {b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ (a / b + 1 : ℕ) := by
  have h : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ h]
  exact_mod_cast (Nat.lt_div_mul_add hb).le.trans (by rw [add_mul, one_mul])

theorem mul_le_mulUp {x y : ℝ} (hy : 0 ≤ y) {v w : ℕ} (hx : x ≤ ofUnit v) (hw : y ≤ ofUnit w) :
    x * y ≤ ofUnit (mulUp v w) := by
  refine (mul_le_mul hx hw hy (ofUnit_nonneg v)).trans ?_
  have h := lt_div_add_one (v * w) (b := unit) (by norm_num [unit])
  rw [ofUnit, ofUnit, ofUnit, mulUp, div_mul_div_comm, ← div_div]
  refine div_le_div_of_nonneg_right ?_ unit_pos.le
  exact_mod_cast h

theorem div_le_divUp (a : ℕ) {b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ ofUnit (divUp a b) := by
  have h := lt_div_add_one (unit * a) hb
  rw [ofUnit, divUp, le_div_iff₀ unit_pos]
  refine le_trans (le_of_eq ?_) h
  push_cast
  ring

theorem beq_eq_false {m k : ℕ} (h : m ≠ k) : Nat.beq m k = false :=
  Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')

theorem ble_eq_false {m k : ℕ} (h : ¬ m ≤ k) : Nat.ble m k = false :=
  Bool.eq_false_iff.2 fun h' => h (Nat.le_of_ble_eq_true h')

theorem ble_eq_true {m k : ℕ} (h : m ≤ k) : Nat.ble m k = true := Nat.ble_eq_true_of_le h

/-! ### Values of the Gamma function and powers -/

theorem Gamma_le_one {b : ℝ} (h1 : 1 ≤ b) (h2 : b ≤ 2) : Real.Gamma b ≤ 1 := by
  have h := Real.convexOn_Gamma.2 (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 two_pos)
    (show (0 : ℝ) ≤ 2 - b by linarith) (show 0 ≤ b - 1 by linarith) (by ring)
  simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at h
  rw [show (2 - b) * 1 + (b - 1) * 2 = b by ring] at h
  linarith

/-- An upper bound for `Γ (m / den)`. -/
def gamUp (den : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | f + 1, m => bif Nat.beq m 0 then none else bif Nat.ble m den then some (divUp den m) else
      bif Nat.ble m (2 * den) then some unit else
        (gamUp den f (m - den)).map (mulUp (divUp (m - den) den))

theorem Gamma_le_gamUp {den : ℕ} (hd : 0 < den) : ∀ {f m v : ℕ}, gamUp den f m = some v →
    0 < m ∧ Real.Gamma ((m : ℝ) / den) ≤ ofUnit v
  | 0, m, v, h => by simp [gamUp] at h
  | f + 1, m, v, h => by
    have hd' : (0 : ℝ) < den := by exact_mod_cast hd
    rw [gamUp] at h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at h
    refine ⟨hm, ?_⟩
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [beq_eq_false hm.ne', Bool.cond_false] at h
    by_cases h1 : m ≤ den
    · rw [ble_eq_true h1, Bool.cond_true, Option.some.injEq] at h
      rw [← h]
      refine le_trans ?_ (div_le_divUp den hm)
      have h2 := Real.Gamma_add_one (s := (m : ℝ) / den) (by positivity)
      have h3 : (m : ℝ) / den ≤ 1 := by rw [div_le_one hd']; exact_mod_cast h1
      have h4 := Gamma_le_one (b := (m : ℝ) / den + 1) (by linarith [div_pos hm' hd'])
        (by linarith)
      rw [h2, div_mul_eq_mul_div, div_le_one hd'] at h4
      rw [le_div_iff₀ hm']
      linarith
    · rw [ble_eq_false h1, Bool.cond_false] at h
      have h1' : (den : ℝ) < m := by exact_mod_cast not_le.1 h1
      by_cases h2 : m ≤ 2 * den
      · rw [ble_eq_true h2, Bool.cond_true, Option.some.injEq] at h
        rw [← h, ofUnit_unit]
        refine Gamma_le_one ?_ ?_
        · rw [le_div_iff₀ hd']; linarith
        · rw [div_le_iff₀ hd']; exact_mod_cast h2
      · rw [ble_eq_false h2, Bool.cond_false,
          Option.map_eq_some_iff] at h
        obtain ⟨w, hw, rfl⟩ := h
        obtain ⟨h3, h4⟩ := Gamma_le_gamUp hd hw
        have h5 : ((m - den : ℕ) : ℝ) = m - den := by
          rw [Nat.cast_sub (by omega)]
        have h6 : (m : ℝ) / den = ((m - den : ℕ) : ℝ) / den + 1 := by
          rw [h5]
          field_simp
          ring
        have h7 : (0 : ℝ) < ((m - den : ℕ) : ℝ) / den := by
          have : (0 : ℝ) < ((m - den : ℕ) : ℝ) := by exact_mod_cast h3
          positivity
        rw [h6, Real.Gamma_add_one h7.ne']
        exact mul_le_mulUp (Real.Gamma_pos_of_pos h7).le (div_le_divUp _ hd) h4

/-- An upper bound for `c ^ (m / den)`. -/
def powUp (den c m : ℕ) : ℕ := divUp (c ^ (m / den) * (den + m % den * (c - 1))) den

theorem rpow_le_powUp {den c : ℕ} (hd : 0 < den) (hc : 0 < c) (m : ℕ) :
    (c : ℝ) ^ ((m : ℝ) / den) ≤ ofUnit (powUp den c m) := by
  have hd' : (0 : ℝ) < den := by exact_mod_cast hd
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  refine le_trans ?_ (div_le_divUp _ hd)
  have h1 : (m : ℝ) / den = (m / den : ℕ) + ((m % den : ℕ) : ℝ) / den := by
    have h2 : (m : ℝ) = den * (m / den : ℕ) + (m % den : ℕ) := by
      exact_mod_cast (Nat.div_add_mod m den).symm
    rw [h2, add_div, mul_div_cancel_left₀ _ hd'.ne']
  have h3 : (c : ℝ) ^ (((m % den : ℕ) : ℝ) / den) ≤ 1 + ((m % den : ℕ) : ℝ) / den * (c - 1) := by
    have h4 := rpow_one_add_le_one_add_mul_self (s := (c : ℝ) - 1) (by linarith)
      (p := ((m % den : ℕ) : ℝ) / den) (by positivity) (by
        rw [div_le_one hd']
        exact_mod_cast (Nat.mod_lt m hd).le)
    rwa [add_sub_cancel] at h4
  rw [h1, Real.rpow_add (by linarith), Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
  push_cast [Nat.cast_sub (show 1 ≤ c from hc)]
  field_simp

/-! ### The integral of one variable -/

/-- One line of the bound: its kind and the numbers `p` and `q` of its exponent. The kinds are `0`
for a line with a constant, `1` and `2` for a photon with a parameter below and above `1`, and `3`
for an electron. -/
abbrev Row := ℕ × ℕ × ℕ

/-- The value of an exponent. -/
noncomputable def Row.exp (den : ℕ) (r : Row) : ℝ := ((r.2.1 : ℝ) - r.2.2) / den

/-- The integral of one variable, without the power of the constant. -/
noncomputable def kindVal (k : ℕ) (b : ℝ) : ℝ≥0∞ :=
  if k = 0 then if 0 < b then ENNReal.ofReal (Real.Gamma b) else ⊤
  else if k = 1 then if 0 < b then ENNReal.ofReal (1 / b) else ⊤
  else if k = 2 then if b < 0 then ENNReal.ofReal (1 / -b) else ⊤
  else 1

/-- The bound for the integral of one variable. -/
def oneUp (den : ℕ) (r : Row) : Option ℕ :=
  bif Nat.beq r.1 0 then gamUp den 9 (r.2.1 - r.2.2) else
  bif Nat.beq r.1 1 then
    bif Nat.blt r.2.2 r.2.1 then some (divUp den (r.2.1 - r.2.2)) else none else
  bif Nat.beq r.1 2 then
    bif Nat.blt r.2.1 r.2.2 then some (divUp den (r.2.2 - r.2.1)) else none else some unit

theorem kindVal_le_oneUp {den : ℕ} (hd : 0 < den) {r : Row} {v : ℕ} (h : oneUp den r = some v) :
    kindVal r.1 (r.exp den) ≤ ENNReal.ofReal (ofUnit v) := by
  obtain ⟨k, p, q⟩ := r
  have hd' : (0 : ℝ) < den := by exact_mod_cast hd
  have key {p q : ℕ} (hpq : q < p) : (0 : ℝ) < ((p : ℝ) - q) / den ∧
      ((p : ℝ) - q) / den = ((p - q : ℕ) : ℝ) / den := by
    have : (q : ℝ) < p := by exact_mod_cast hpq
    exact ⟨div_pos (by linarith) hd', by rw [Nat.cast_sub hpq.le]⟩
  change kindVal k (((p : ℝ) - q) / den) ≤ _
  simp only [oneUp] at h
  unfold kindVal
  by_cases h0 : k = 0
  · subst h0
    simp only [Nat.beq_refl, Bool.cond_true, ite_true] at h ⊢
    obtain ⟨h1, h2⟩ := Gamma_le_gamUp hd h
    obtain ⟨h3, h4⟩ := key (Nat.lt_of_sub_pos h1)
    rw [ite_eq_left h3, h4]
    exact ENNReal.ofReal_le_ofReal h2
  rw [beq_eq_false h0, Bool.cond_false] at h
  rw [ite_eq_right h0]
  by_cases h1 : k = 1
  · subst h1
    simp only [Nat.beq_refl, Bool.cond_true, ite_true] at h ⊢
    by_cases hpq : q < p
    · rw [Nat.blt, ble_eq_true hpq, Bool.cond_true, Option.some.injEq] at h
      obtain ⟨h3, h4⟩ := key hpq
      rw [ite_eq_left h3, h4, one_div_div, ← h]
      exact ENNReal.ofReal_le_ofReal (div_le_divUp _ (Nat.sub_pos_of_lt hpq))
    · rw [Nat.blt, ble_eq_false hpq] at h
      simp at h
  rw [beq_eq_false h1, Bool.cond_false] at h
  rw [ite_eq_right h1]
  by_cases h2 : k = 2
  · subst h2
    simp only [Nat.beq_refl, Bool.cond_true, ite_true] at h ⊢
    by_cases hpq : p < q
    · rw [Nat.blt, ble_eq_true hpq, Bool.cond_true, Option.some.injEq] at h
      obtain ⟨h3, h4⟩ := key hpq
      have h5 : -(((p : ℝ) - q) / den) = ((q : ℝ) - p) / den := by ring
      rw [ite_eq_left (by linarith), h5, h4, one_div_div, ← h]
      exact ENNReal.ofReal_le_ofReal (div_le_divUp _ (Nat.sub_pos_of_lt hpq))
    · rw [Nat.blt, ble_eq_false hpq] at h
      simp at h
  rw [beq_eq_false h2, Bool.cond_false, Option.some.injEq] at h
  rw [ite_eq_right h2, ← h, ofUnit_unit, ENNReal.ofReal_one]

/-! ### The sum -/

/-- The product over the lines. -/
def prodUp (den : ℕ) : List Row → Option ℕ
  | [] => some unit
  | r :: l => (oneUp den r).bind fun v => (prodUp den l).map (mulUp v)

theorem prod_le_prodUp {den : ℕ} (hd : 0 < den) : ∀ {l : List Row} {v : ℕ},
    prodUp den l = some v → (l.map fun r => kindVal r.1 (r.exp den)).prod ≤
      ENNReal.ofReal (ofUnit v)
  | [], v, h => by
    simp only [prodUp, Option.some.injEq] at h
    simp [← h, ofUnit_unit]
  | r :: l, v, h => by
    simp only [prodUp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨w, h1, z, h2, rfl⟩ := h
    rw [List.map_cons, List.prod_cons]
    refine (mul_le_mul' (kindVal_le_oneUp hd h1) (prod_le_prodUp hd h2)).trans ?_
    rw [← ENNReal.ofReal_mul (ofUnit_nonneg w)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mulUp (ofUnit_nonneg z) le_rfl le_rfl)

/-- The power of a line is raised. -/
def bump (m : ℕ) : List Row → ℕ → List Row
  | [], _ => []
  | r :: l, 0 => (r.1, r.2.1 + m, r.2.2) :: l
  | r :: l, j + 1 => r :: bump m l j

theorem length_bump (m : ℕ) : ∀ (l : List Row) (j : ℕ), (bump m l j).length = l.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, j + 1 => by simp [bump, length_bump m l j]

theorem getD_bump (m : ℕ) (r₀ : Row) : ∀ (l : List Row) (j i : ℕ), j < l.length →
    (bump m l j).getD i r₀ = if i = j then
      ((l.getD i r₀).1, (l.getD i r₀).2.1 + m, (l.getD i r₀).2.2) else l.getD i r₀
  | [], j, i, h => by simp at h
  | r :: l, 0, 0, _ => by simp [bump]
  | r :: l, 0, i + 1, _ => by simp [bump]
  | r :: l, j + 1, 0, _ => by simp [bump]
  | r :: l, j + 1, i + 1, h => by
    simpa [bump] using getD_bump m r₀ l j i (by simpa using h)

/-- One electron: the numbers `A` and `B`, the numerator of half its exponent, and the lines of
its route. -/
abbrev El := ℕ × ℕ × ℕ × List ℕ

/-- A sum of bounds. -/
def sumUp : List (Option ℕ) → Option ℕ
  | [] => some 0
  | o :: l => o.bind fun v => (sumUp l).map (v + ·)

/-- **The bound for the sum.** -/
def totUp (den : ℕ) : List El → List Row → Option ℕ
  | [], l => prodUp den l
  | e :: es, l => (totUp den es l).bind fun v =>
      (sumUp (e.2.2.2.map fun j => totUp den es (bump e.2.2.1 l j))).map fun w =>
        mulUp e.1 v + mulUp e.2.1 w

theorem sum_le_sumUp {γ : Type*} {f : γ → ℝ≥0∞} {g : γ → Option ℕ}
    (h : ∀ j v, g j = some v → f j ≤ ENNReal.ofReal (ofUnit v)) : ∀ {l : List γ} {w : ℕ},
      sumUp (l.map g) = some w → (l.map f).sum ≤ ENNReal.ofReal (ofUnit w)
  | [], w, hw => by simp
  | j :: l, w, hw => by
    simp only [List.map_cons, sumUp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw
    obtain ⟨v, h1, z, h2, rfl⟩ := hw
    rw [List.map_cons, List.sum_cons, ofUnit_add,
      ENNReal.ofReal_add (ofUnit_nonneg v) (ofUnit_nonneg z)]
    exact add_le_add (h j v h1) (sum_le_sumUp h h2)

/-- **The sum is at most the computed number.** The electrons are the lines of the kind `3`; the
data of the electron `e` are `d e`. -/
theorem total_le_totUp {N den : ℕ} (hd : 0 < den) {O : Finset (Fin N)} {k : Fin N → ℕ}
    (hk : ∀ i ∉ O, k i = 3) {A B : Fin N → ℝ≥0∞} {α : Fin N → ℝ} {K : Fin N → List (Fin N)}
    {d : Fin N → El} (hA : ∀ e, k e = 3 → A e ≤ ENNReal.ofReal (ofUnit (d e).1))
    (hB : ∀ e, k e = 3 → B e ≤ ENNReal.ofReal (ofUnit (d e).2.1))
    (hα : ∀ e, k e = 3 → α e = ((d e).2.2.1 : ℝ) / den)
    (hK : ∀ e, (K e).map Fin.val = (d e).2.2.2) :
    ∀ (l : List (Fin N)) (b : Fin N → ℝ) (r : List Row) (v : ℕ), (∀ e ∈ l, k e = 3) → r.length = N →
      (∀ i : Fin N, (r.getD i (0, 0, 0)).1 = k i ∧ (r.getD i (0, 0, 0)).exp den = b i) →
        totUp den (l.map d) r = some v →
          total (fun i => kindVal (k i)) O A B α K l b ≤ ENNReal.ofReal (ofUnit v)
  | [], b, r, v, _, hr, hb, h => by
    refine le_trans (le_of_eq ?_) (prod_le_prodUp hd h)
    rw [total]
    have h1 : ∏ i ∈ O, kindVal (k i) (b i) = ∏ i, kindVal (k i) (b i) :=
      Finset.prod_subset (Finset.subset_univ O) fun i _ hi => by
        rw [hk i hi]
        simp [kindVal]
    have h2 (i : Fin N) : kindVal (k i) (b i) =
        kindVal (r.getD i (0, 0, 0)).1 ((r.getD i (0, 0, 0)).exp den) := by
      rw [(hb i).1, (hb i).2]
    rw [h1, Finset.prod_congr rfl fun i _ => h2 i]
    clear h1 h2 hb hk h
    subst hr
    rw [← List.prod_ofFn]
    refine congrArg _ (List.ext_getElem (by simp) fun i h3 h4 => ?_)
    simp only [List.length_map] at h4
    simp [List.getD_eq_getElem?_getD]
  | e :: l, b, r, v, hl, hr, hb, h => by
    have he := hl e List.mem_cons_self
    have hl' : ∀ e ∈ l, k e = 3 := fun e he => hl e (List.mem_cons_of_mem _ he)
    simp only [List.map_cons, totUp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, h1, w, h2, rfl⟩ := h
    have h3 := total_le_totUp hd hk hA hB hα hK l b r x hl' hr hb h1
    rw [← hK e, List.map_map] at h2
    have h4 := sum_le_sumUp (f := fun j => total (fun i => kindVal (k i)) O A B α K l
      (update b j (b j + α e))) (g := (fun j => totUp den (l.map d) (bump (d e).2.2.1 r j)) ∘
        Fin.val) (fun j z hz => ?_) h2
    · rw [total, ofUnit_add, ENNReal.ofReal_add (ofUnit_nonneg _) (ofUnit_nonneg _)]
      refine add_le_add ((mul_le_mul' (hA e he) h3).trans ?_) ((mul_le_mul' (hB e he) h4).trans ?_)
      · rw [← ENNReal.ofReal_mul (ofUnit_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mulUp (ofUnit_nonneg _) le_rfl le_rfl)
      · rw [← ENNReal.ofReal_mul (ofUnit_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mulUp (ofUnit_nonneg _) le_rfl le_rfl)
    · refine total_le_totUp hd hk hA hB hα hK l _ _ z hl' (by rw [length_bump, hr]) (fun i => ?_) hz
      rw [getD_bump _ _ _ _ _ (by rw [hr]; exact j.2)]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, update_self]
        refine ⟨(hb i).1, ?_⟩
        rw [← (hb i).2, hα e he, Row.exp, Row.exp]
        push_cast
        ring
      · rw [ite_eq_right fun h => hij (Fin.ext h), update_of_ne hij]
        exact hb i

end QED.DimReg.GaussCert

end
