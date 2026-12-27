/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedReg
public import QED.FourLoop.SetOneD.Num.RedRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# The closed system of the reduction

For the data `reduction ρ z`:

* `firstRow`: the first combination has the coefficients of the four sums times the factors;
* `closed`: the identities `C' + C D = B C + R`;
* `matrixLimit`: the matrix has the limit `aMat`;
* `smallRest`: the remainder `R` is small at `d = 4`, if the last factor has the poles
  `9/8 / (4 - d)^2 + 45/32 / (4 - d)` and the finite part `z` (`FactorLimit`).

The last statement is the content of the two kernel checks of `RedRun`.
-/

@[expose] public section

open Filter Set Topology
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)
open QED.DimReg.GaussCert (evL)

namespace QED.FourLoop.QuenchedLoop.Num.Red

/-! ### The data and the functions -/

theorem Near.all {ι : Type} [Finite ι] {R : ι → ℝ → ℝ → Prop} (h : ∀ i, Near (R i)) :
    Near fun d s => ∀ i, R i d s :=
  fun s₀ h0 => eventually_all.2 fun i => h i s₀ h0

/-- The common denominator of the derivatives. -/
noncomputable def dDen (d s : ℝ) : ℝ := system.dk * mon fac system.de (d - 4) s

/-- The denominator of the combinations without the power of `d - 4`. -/
noncomputable def qDen (d s : ℝ) : ℝ := system.qk * mon fac system.qe (d - 4) s

/-- The denominator of a row of the matrix. -/
noncomputable def bDen (i : ℕ) (d s : ℝ) : ℝ :=
  system.bk.getD i 0 * mon fac (system.be.getD i []) (d - 4) s

theorem qDen_eq (d s : ℝ) :
    qDen d s = 442368 * (s ^ 4 * (s + 1) ^ 3 * (s + 2) ^ 2 * (s + 4) ^ 4) := by
  simp [qDen, system, mon, fac, pv_cons, ev_cons, ev_nil]
  ring

theorem qOut_eq (t s : ℝ) :
    pv qOut t s = 442368 * (s ^ 4 * (s + 1) ^ 3 * (s + 2) ^ 2 * (s + 4) ^ 4) := by
  simp only [qOut, pv_cons, pv_nil, ev_cons, ev_nil]
  push_cast
  ring

theorem aExp_length : ∀ i < 29, (aExp.getD i []).length = 5 := by decide +kernel

theorem be_eq : ∀ i < 29, system.be.getD i [] = 0 :: aExp.getD i [] := by decide +kernel

theorem bDen_eq {i : ℕ} (hi : i < 29) (d s : ℝ) : bDen i d s = aDen i s := by
  have h1 := aExp_length i hi
  rw [bDen, be_eq i hi, aDen]
  change (aCon.getD i 0 : ℝ) * _ = _
  generalize aExp.getD i [] = e at *
  obtain ⟨a, b, c, k, l, rfl⟩ : ∃ a b c k l, e = [a, b, c, k, l] := by
    rcases e with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨k, _ | ⟨l, _ | ⟨m, e⟩⟩⟩⟩⟩⟩ <;> simp at h1
    exact ⟨a, b, c, k, l, rfl⟩
  simp only [mon, fac, pv_cons, pv_nil, ev_cons, ev_nil, List.getD_cons_zero, List.getD_cons_succ]
  push_cast
  ring

theorem withT_eq (l : List ℤ) {r : List (List ℤ)} (h : 3 ≤ r.length) (j : ℕ) (t s : ℝ) :
    pv ((withT l r).getD j []) t s =
      ev (r.getD j []) s + t * if j = 2 then ev l s else 0 := by
  obtain ⟨a, b, c, r, rfl⟩ : ∃ a b c r', r = a :: b :: c :: r' := by
    rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> simp at h
    exact ⟨a, b, c, r, rfl⟩
  rcases j with _ | _ | _ | j
  · simp [withT, pv_cons]
  · simp [withT, pv_cons]
  · simp [withT, pv_cons]
  · simp only [withT, List.getD_cons_succ]
    rw [ite_eq_right (by omega), mul_zero, add_zero]
    rcases lt_or_ge j r.length with h1 | h1
    · simp [h1, pv_cons]
    · simp [h1, ev_nil]

theorem bm_eq : ∀ i < 29, system.bm.getD i [] = withT (aLam.getD i []) (aNum.getD i []) ∧
    3 ≤ (aNum.getD i []).length := by decide +kernel

theorem bMat_eq (d s : ℝ) (i j : Fin 29) :
    bMat d s i j = pv ((system.bm.getD i []).getD j []) (d - 4) s / bDen i d s := by
  rw [(bm_eq i i.2).1, withT_eq _ (bm_eq i i.2).2, bMat, aMat, bDen_eq i.2]
  split_ifs <;> ring

theorem reg_dDen : Reg dDen := (Reg.const _).mul (reg_mon _ _)

theorem dDen_ne {s : ℝ} (hs : 0 < s) : dDen 4 s ≠ 0 := by
  rw [dDen, sub_self]
  exact mul_ne_zero (by norm_num [system]) (mon_fac_ne _ hs)

theorem reg_qDen : Reg qDen := (Reg.const _).mul (reg_mon _ _)

theorem qDen_ne (d : ℝ) {s : ℝ} (hs : 0 < s) : qDen d s ≠ 0 := by
  rw [qDen_eq]; positivity

theorem reg_bDen (i : ℕ) : Reg (bDen i) := (Reg.const _).mul (reg_mon _ _)

theorem combF_eq (d s : ℝ) (i a : ℕ) : combF d s i a =
    pv ((system.U.getD i []).getD a []) (d - 4) s / ((d - 4) ^ 4 * qDen d s) := by
  rw [qDen_eq]; rfl

theorem slopes_plain : ∀ r ∈ slopes, ∀ E ∈ r, E.plain = true := by decide +kernel

theorem getD_mem {α : Type} (l : List α) (n : ℕ) (x : α) : l.getD n x ∈ l ∨ l.getD n x = x := by
  rcases lt_or_ge n l.length with h | h
  · left; simp [h]
  · right; simp [h]

theorem reg_slopeF (a b : ℕ) : Reg fun d s => slopeF d s a b := by
  refine Ent.reg ?_
  rcases getD_mem slopes a [] with h | h
  · rcases getD_mem (slopes.getD a []) b .o with h' | h'
    · exact slopes_plain _ h _ h'
    · rw [h']; rfl
  · rw [h]; rfl

theorem slopeF_eq (a b : ℕ) {d s : ℝ} (h : dDen d s ≠ 0) : slopeF d s a b =
    ((system.dm.getD a []).getD b .o).cof fac system.dk system.de (d - 4) s / dDen d s := by
  have h1 : ((system.dm.getD a []).getD b .o).ok system.dk system.de = true := by
    have h2 := (systemK_ok system_check (by decide)).1
    rcases getD_mem slopes a [] with h | h
    · rcases getD_mem (slopes.getD a []) b .o with h' | h'
      · exact h2 _ h _ h'
      · change ((slopes.getD a []).getD b .o).ok _ _ = true
        rw [h']; decide +kernel
    · change ((slopes.getD a []).getD b .o).ok _ _ = true
      rw [h, List.getD_nil]; decide +kernel
  exact Ent.val_eq h1 (by decide) (right_ne_zero_of_mul h)

/-! ### The rows of the combinations -/

/-- The derivative of a combination and the terms of the system. -/
theorem combF_row {i b : ℕ} (hi : i < 29) {d s : ℝ} (hd : d - 4 ≠ 0) (hs : 0 < s)
    (h : dDen d s ≠ 0) :
    deriv (fun s => combF d s i b) s + ∑ a ∈ Finset.range 38, combF d s i a * slopeF d s a b -
      ∑ j ∈ Finset.range 29, pv ((system.bm.getD i []).getD j []) (d - 4) s / bDen i d s *
        combF d s j b =
    system.rem 29 38 i b (d - 4) s /
      ((d - 4) ^ 4 * (qDen d s ^ 2 * dDen d s * bDen i d s)) := by
  have hq := qDen_ne d hs
  have hb : bDen i d s ≠ 0 := by rw [bDen_eq hi]; exact aDen_ne hi hs
  have ht := pow_ne_zero 4 hd
  have h1 : HasDerivAt (fun s => combF d s i b)
      ((pv (dS ((system.U.getD i []).getD b [])) (d - 4) s * ((d - 4) ^ 4 * qDen d s) -
        pv ((system.U.getD i []).getD b []) (d - 4) s * ((d - 4) ^ 4 * pv (dS qOut) (d - 4) s)) /
          ((d - 4) ^ 4 * qDen d s) ^ 2) s := by
    have h2 : HasDerivAt (qDen d) (pv (dS qOut) (d - 4) s) s := by
      have h3 := hasDerivAt_pv qOut (d - 4) s
      rwa [show pv qOut (d - 4) = qDen d from funext fun s => by rw [qOut_eq, qDen_eq]] at h3
    have h3 := (hasDerivAt_pv ((system.U.getD i []).getD b []) (d - 4) s).fun_div
      (h2.const_mul ((d - 4) ^ 4)) (mul_ne_zero ht hq)
    simpa only [combF_eq] using h3
  have h2 : ∑ a ∈ Finset.range 38, combF d s i a * slopeF d s a b =
      (∑ a ∈ Finset.range 38, bDen i d s * qDen d s *
        pv ((system.U.getD i []).getD a []) (d - 4) s *
          ((system.dm.getD a []).getD b .o).cof fac system.dk system.de (d - 4) s) /
        ((d - 4) ^ 4 * (qDen d s ^ 2 * dDen d s * bDen i d s)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [combF_eq, slopeF_eq a b h]
    field_simp
  have h3 : ∑ j ∈ Finset.range 29, pv ((system.bm.getD i []).getD j []) (d - 4) s / bDen i d s *
        combF d s j b =
      (∑ j ∈ Finset.range 29, dDen d s * qDen d s *
        pv ((system.bm.getD i []).getD j []) (d - 4) s *
          pv ((system.U.getD j []).getD b []) (d - 4) s) /
        ((d - 4) ^ 4 * (qDen d s ^ 2 * dDen d s * bDen i d s)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [combF_eq]
    field_simp
  have h4 : system.rem 29 38 i b (d - 4) s = bDen i d s * dDen d s * (qDen d s *
      pv (dS ((system.U.getD i []).getD b [])) (d - 4) s - pv (dS qOut) (d - 4) s *
        pv ((system.U.getD i []).getD b []) (d - 4) s) +
      (∑ a ∈ Finset.range 38, bDen i d s * qDen d s *
        pv ((system.U.getD i []).getD a []) (d - 4) s *
          ((system.dm.getD a []).getD b .o).cof fac system.dk system.de (d - 4) s) -
      ∑ j ∈ Finset.range 29, dDen d s * qDen d s *
        pv ((system.bm.getD i []).getD j []) (d - 4) s *
          pv ((system.U.getD j []).getD b []) (d - 4) s := rfl
  rw [h1.deriv, h2, h3, h4]
  field_simp

/-- The order in `t` of the remainders. -/
def ord (b : ℕ) : ℕ := if b < 36 then 1 else 4

theorem orders_eq : ∀ b < 38, orders.getD b 0 = 4 + ord b ∧ orders₀.getD b 0 = 6 + ord b := by
  decide +kernel

theorem reg_bMat (i j : Fin 29) : Reg fun d s => bMat d s i j := by
  simp only [bMat_eq]
  exact (reg_pv _).div (reg_bDen i) fun s hs => by rw [bDen_eq i.2]; exact aDen_ne i.2 hs

/-- **The remainder of the combinations for `d` close to `4`.** -/
theorem combF_rem (i : Fin 29) {b : ℕ} (hb : b < 38) : ∃ g, Reg g ∧ Near fun d s =>
    deriv (fun s => combF d s i b) s + ∑ a ∈ Finset.range 38, combF d s i a * slopeF d s a b -
      ∑ j : Fin 29, bMat d s i j * combF d s j b = (d - 4) ^ ord b * g d s := by
  obtain ⟨l, hl⟩ := (systemK_ok system_check (by decide)).2 i i.2 b hb
  refine ⟨fun d s => evL l (s - 1) (d - 4) / (qDen d s ^ 2 * dDen d s * bDen i d s),
    (reg_evL l).div (((reg_qDen.pow 2).mul reg_dDen).mul (reg_bDen i)) fun s hs => ?_, ?_⟩
  · refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (qDen_ne 4 hs)) (dDen_ne hs)) ?_
    rw [bDen_eq i.2]; exact aDen_ne i.2 hs
  · refine ((near_ne.and near_dims).and (reg_dDen.ne fun s hs => dDen_ne hs)).mono
      fun d s ⟨⟨hd, h1⟩, h2⟩ => ?_
    have h3 := combF_row (b := b) i.2 hd h1.2 h2
    rw [Finset.sum_range] at h3
    simp only [bMat_eq]
    rw [Finset.sum_range (n := 29)] at h3
    rw [Finset.sum_range (n := 38), h3, hl, (orders_eq b hb).1, pow_add]
    have := pow_ne_zero 4 hd
    field_simp

/-! ### The first row -/

/-- The part of the last factor with the limit zero. -/
noncomputable def small (ρ : ℝ → ℝ) (z d : ℝ) : ℝ :=
  factor ρ z d 3 - 9 / 8 / (4 - d) ^ 2 - 45 / 32 / (4 - d)

theorem last_plain : ∀ E ∈ sums.getD 3 [], E.plain = true := by decide +kernel

theorem reg_last (a : ℕ) : Reg fun d s => sumF d s 3 a := by
  refine Ent.reg ?_
  rcases getD_mem (sums.getD 3 []) a .o with h | h
  · exact last_plain _ h
  · rw [h]; rfl

theorem chi_eq (t s : ℝ) : pv (chi.getD 0 []) t s = 32 * t ^ 2 * (t + 1) ^ 2 ∧
    pv (chi.getD 1 []) t s = 16 * t * (t + 1) * (t + 3) ∧
    pv (chi.getD 2 []) t s = 8 * (t + 3) ^ 2 ∧
    pv (chi.getD 3 []) t s = (36 - 45 * t) * (t + 1) ^ 2 := by
  simp only [chi, List.getD_cons_zero, List.getD_cons_succ, pv_cons, pv_nil, ev_cons, ev_nil]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The factors of the four sums. -/
theorem factor_eq {ρ : ℝ → ℝ} {z d : ℝ} (hd : d ∈ Dims) (s : ℝ) (w : Fin 4) : factor ρ z d w =
    pv (chi.getD w []) (d - 4) s / pv (chi.getD 0 []) (d - 4) s +
      if w = 3 then small ρ z d else 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := chi_eq (d - 4) s
  have h5 : 3 < d := by linarith [hd.1]
  have h6 : d - 4 ≠ 0 := by linarith [hd.2.1]
  have h7 : d - 4 + 1 ≠ 0 := by linarith
  have h8 : 4 - d ≠ 0 := by linarith [hd.2.1]
  have h9 : d - 3 ≠ 0 := by linarith
  have h10 := shiftAt_sub h5 hd.2.1
  have h11 : -(d - 1) / (2 * (4 - d) * (d - 3)) =
      16 * (d - 4) * (d - 4 + 1) * (d - 4 + 3) / (32 * (d - 4) ^ 2 * (d - 4 + 1) ^ 2) := by
    rw [show 4 - d = -(d - 4) by ring, show d - 3 = d - 4 + 1 by ring,
      show d - 1 = d - 4 + 3 by ring]
    field_simp
    ring
  fin_cases w
  · change (1 : ℝ) = _
    simp only [Fin.zero_eta, h1]
    rw [div_self (by positivity)]
    simp
  · change shiftAt d - shiftRat d = pv (chi.getD 1 []) (d - 4) s / _ + _
    rw [h10, h11, h1, h2]
    simp
  · change (shiftAt d - shiftRat d) ^ 2 = pv (chi.getD 2 []) (d - 4) s / _ + _
    rw [h10, h11, h1, h3]
    simp only [Fin.reduceFinMk, Fin.reduceEq, ite_false, add_zero]
    field_simp
    ring
  · change factor ρ z d 3 = pv (chi.getD 3 []) (d - 4) s / _ + _
    rw [h1, h4, small]
    simp only [Fin.reduceFinMk, ite_true]
    rw [show 4 - d = -(d - 4) by ring]
    field_simp
    ring

theorem first_aux {t v q p u S L T : ℝ} (ht : t ≠ 0) (hv : v ≠ 0) (hq : q ≠ 0) (hp : p ≠ 0)
    (h : q * S = 32 * t ^ 2 * v ^ 2 * p * u + t ^ 6 * T * L) :
    S / (32 * t ^ 2 * v ^ 2 * (t ^ 4 * p)) = u / (t ^ 4 * q) + T * (L / (32 * v ^ 2 * p * q)) := by
  have h1 : S = (32 * t ^ 2 * v ^ 2 * p * u + t ^ 6 * T * L) / q := by
    rw [← h]; field_simp
  rw [h1]
  field_simp

/-- **The first row** is the row of the system, up to a term which vanishes at `d = 4` and a
multiple of the part of the last factor with the limit zero. -/
theorem first_rem (ρ : ℝ → ℝ) (z : ℝ) {b : ℕ} (hb : b < 38) : ∃ g, Reg g ∧ Near fun d s =>
    rowF ρ z d s 0 b = combF d s 0 b + (d - 4) ^ ord b * g d s + small ρ z d * sumF d s 3 b := by
  obtain ⟨hE, hl⟩ := firstK_ok first_check (by decide)
  obtain ⟨l, hl⟩ := hl b hb
  set e' := [0, 3, 1, 1, 2, 0, 3, 1, 1, 1, 1, 2, 2, 1, 2, 1] with he'
  have hm : ∀ t s, mon fac [4, 3, 1, 1, 2, 0, 3, 1, 1, 1, 1, 2, 2, 1, 2, 1] t s =
      t ^ 4 * mon fac e' t s := fun t s => mon_fac 4 _ t s
  have hp : Reg fun d s => (36864 : ℕ) * mon fac e' (d - 4) s := (Reg.const _).mul (reg_mon _ _)
  have hp0 : ∀ s, 0 < s → ((36864 : ℕ) : ℝ) * mon fac e' (4 - 4) s ≠ 0 := fun s hs => by
    rw [sub_self]; exact mul_ne_zero (by norm_num) (mon_fac_ne _ hs)
  refine ⟨fun d s => evL l (s - 1) (d - 4) /
    (32 * (d - 4 + 1) ^ 2 * ((36864 : ℕ) * mon fac e' (d - 4) s) * qDen d s),
    (reg_evL l).div ((((Reg.const 32).mul (((Reg.fst.sub (Reg.const 4)).add (Reg.const 1)).pow
        2)).mul
      hp).mul reg_qDen) fun s hs => mul_ne_zero (mul_ne_zero (by norm_num) (hp0 s hs))
        (qDen_ne 4 hs), ?_⟩
  refine ((near_ne.and near_dims).and (hp.ne hp0)).mono fun d s ⟨⟨hd, h1⟩, h2⟩ => ?_
  have hq := qDen_ne d h1.2
  have h7 : d - 4 + 1 ≠ 0 := by linarith [h1.1.1]
  have h3 : ∀ w : Fin 4, sumF d s w b = ((sums.getD w []).getD b .o).cof fac 36864
      [4, 3, 1, 1, 2, 0, 3, 1, 1, 1, 1, 2, 2, 1, 2, 1] (d - 4) s /
        ((d - 4) ^ 4 * ((36864 : ℕ) * mon fac e' (d - 4) s)) := by
    intro w
    have h4 : ((sums.getD w []).getD b .o).ok 36864
        [4, 3, 1, 1, 2, 0, 3, 1, 1, 1, 1, 2, 2, 1, 2, 1] = true := by
      rcases getD_mem sums w [] with h | h
      · rcases getD_mem (sums.getD w []) b .o with h' | h'
        · exact hE _ h _ h'
        · rw [h']; decide +kernel
      · rw [h, List.getD_nil]; decide +kernel
    have h5 := Ent.val_eq (F := fac) h4 (by decide) (t := d - 4) (s := s)
      (by rw [hm]; exact mul_ne_zero (pow_ne_zero _ hd) (right_ne_zero_of_mul h2))
    rw [sumF, h5, hm]
    congr 1
    ring
  have h4 := hl (d - 4) s
  rw [Finset.sum_range, (orders_eq b hb).2, (chi_eq (d - 4) s).1] at h4
  have h5 : rowF ρ z d s 0 b = (∑ w : Fin 4, pv (chi.getD w []) (d - 4) s *
      ((sums.getD w []).getD b .o).cof fac 36864
        [4, 3, 1, 1, 2, 0, 3, 1, 1, 1, 1, 2, 2, 1, 2, 1] (d - 4) s) /
      (32 * (d - 4) ^ 2 * (d - 4 + 1) ^ 2 *
        ((d - 4) ^ 4 * ((36864 : ℕ) * mon fac e' (d - 4) s))) + small ρ z d * sumF d s 3 b := by
    rw [rowF, ite_eq_left rfl, Finset.sum_div]
    simp only [factor_eq h1.1 s, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ => ?_) rfl
    rw [h3 w, (chi_eq (d - 4) s).1, div_mul_div_comm]
  rw [h5, add_left_inj, combF_eq]
  have h6 : (qDen d s) * (∑ w : Fin 4, pv (chi.getD w []) (d - 4) s *
      ((sums.getD w []).getD b .o).cof fac 36864
        [4, 3, 1, 1, 2, 0, 3, 1, 1, 1, 1, 2, 2, 1, 2, 1] (d - 4) s) =
      32 * (d - 4) ^ 2 * (d - 4 + 1) ^ 2 * ((36864 : ℕ) * mon fac e' (d - 4) s) *
        pv ((system.U.getD 0 []).getD b []) (d - 4) s +
          (d - 4) ^ (6 + ord b) * evL l (s - 1) (d - 4) := by
    rw [← h4, Finset.mul_sum]
    change _ = _ * pv (comb0.getD b []) (d - 4) s + _
    simp only [← mul_assoc]
    change _ = _ + ((∑ w : Fin 4, qDen d s * _ * _) - _)
    ring
  rw [pow_add] at h6
  exact first_aux hd h7 hq h2 h6

/-! ### The remainder -/

theorem col_rest : ∀ a < 38, ∀ b < 38, 36 ≤ b → ((slopes.getD a []).getD b .o).num = [] := by
  decide +kernel

theorem last_rest : ∀ b < 38, 36 ≤ b → ((sums.getD 3 []).getD b .o).num = [] := by decide +kernel

theorem scale_rest : ∀ b < 38, 36 ≤ b → scale.getD b 0 = 0 := by decide +kernel

theorem col_zero : ∀ i < 29, i ≠ 0 → (aNum.getD i []).getD 0 [] = [] := by decide +kernel

theorem slopeF_rest {a b : ℕ} (ha : a < 38) (hb : b < 38) (h : 36 ≤ b) (d s : ℝ) :
    slopeF d s a b = 0 := by rw [slopeF, Ent.val, col_rest a ha b hb h, pv_nil, zero_div]

theorem bMat_zero (d s : ℝ) {i : Fin 29} (h : i ≠ 0) : bMat d s i 0 = 0 := by
  have h1 := col_zero i i.2 fun h' => h (Fin.ext h')
  rw [bMat, aMat]
  change ev ((aNum.getD i []).getD 0 []) s / _ + _ = 0
  rw [h1]
  simp [ev_nil]

/-- The remainder in the terms of the lists. -/
noncomputable def remF (ρ : ℝ → ℝ) (z d s : ℝ) (i : Fin 29) (b : ℕ) : ℝ :=
  deriv (fun s => rowF ρ z d s i b) s + ∑ a ∈ Finset.range 38, rowF ρ z d s i a * slopeF d s a b -
    ∑ j : Fin 29, bMat d s i j * rowF ρ z d s j b

theorem Near.deriv_eq {f g : ℝ → ℝ → ℝ} (h : Near fun d s => f d s = g d s) :
    Near fun d s => deriv (f d) s = deriv (g d) s :=
  h.eventually.mono fun _ _ h => Filter.EventuallyEq.deriv_eq h

theorem combF_reg (i a : ℕ) : ∃ g, Reg g ∧ ∀ d s, combF d s i a = ((d - 4) ^ 4)⁻¹ * g d s := by
  refine ⟨fun d s => pv ((system.U.getD i []).getD a []) (d - 4) s / qDen d s,
    (reg_pv _).div reg_qDen fun s hs => qDen_ne 4 hs, fun d s => ?_⟩
  rw [combF_eq, div_mul_eq_div_mul_one_div]
  ring

theorem combF_diff (i a : ℕ) : Near fun d s => DifferentiableAt ℝ (fun s => combF d s i a) s := by
  obtain ⟨g, hg, h⟩ := combF_reg i a
  simp only [h]
  exact hg.differentiable.mono fun d s h => h.const_mul _

/-- **The remainder is of the order `ord b` in `d - 4`**, up to a multiple of the part of the last
factor with the limit zero. -/
theorem remF_eq (ρ : ℝ → ℝ) (z : ℝ) (i : Fin 29) {b : ℕ} (hb : b < 38) : ∃ g h, Reg g ∧ Reg h ∧
    (36 ≤ b → h = 0) ∧ (Near fun d s => DifferentiableAt ℝ (fun s => rowF ρ z d s i b) s) ∧
    Near fun d s => remF ρ z d s i b = (d - 4) ^ ord b * g d s + small ρ z d * h d s := by
  obtain ⟨g, hg, h1⟩ := combF_rem i hb
  by_cases hi : i = 0
  · subst hi
    have hX := fun a : Fin 38 => first_rem ρ z a.2
    choose u hu h2 using hX
    have h2' := Near.all h2
    have hub := hu ⟨b, hb⟩
    have hL := reg_last b
    let y : Fin 38 → ℝ → ℝ → ℝ := fun a d s =>
      if b < 36 then (d - 4) ^ (ord a - 1) * slopeF d s a b else 0
    have hy : ∀ a, Reg (y a) := fun a => by
      by_cases h : b < 36
      · simp only [y, h, ite_true]
        exact ((Reg.fst.sub (Reg.const 4)).pow _).mul (reg_slopeF _ _)
      · simp only [y, h, ite_false]; exact Reg.const 0
    have hy' : ∀ (a : Fin 38) d s, (d - 4) ^ ord a * slopeF d s a b = (d - 4) ^ ord b * y a d
        s := by
      intro a d s
      by_cases h : b < 36
      · have h3 : ord a = 1 + (ord a - 1) := by unfold ord; split_ifs <;> rfl
        simp only [y, h, ite_true]
        rw [show ord b = 1 by simp [ord, h], h3, pow_add]
        simp only [Nat.add_sub_cancel_left]
        ring
      · simp only [y, h, ite_false]
        rw [slopeF_rest a.2 hb (not_lt.1 h)]
        ring
    refine ⟨fun d s => g d s + deriv (u ⟨b, hb⟩ d) s + ∑ a, u a d s * y a d s -
        bMat d s 0 0 * u ⟨b, hb⟩ d s,
      fun d s => deriv (fun s => sumF d s 3 b) s + ∑ a : Fin 38, sumF d s 3 a * slopeF d s a b -
        bMat d s 0 0 * sumF d s 3 b,
      ((hg.add hub.deriv).add (Reg.sum _ fun a _ => (hu a).mul (hy a))).sub
        ((reg_bMat 0 0).mul hub),
      (hL.deriv.add (Reg.sum Finset.univ (f := fun (a : Fin 38) d s => sumF d s 3 a * slopeF d s a
          b)
        fun a _ => (reg_last a).mul (reg_slopeF _ _))).sub
        ((reg_bMat 0 0).mul hL), ?_, ?_, ?_⟩
    · intro h
      have h3 : ∀ d s, sumF d s 3 b = 0 := fun d s => by
        rw [sumF, Ent.val, last_rest b hb h, pv_nil, zero_div]
      funext d s
      simp [h3, slopeF_rest (Fin.is_lt _) hb h]
    · refine (((h2 ⟨b, hb⟩).eventually.and (combF_diff 0 b)).and
        (hub.differentiable.and hL.differentiable)).mono fun d s ⟨⟨h3, h4⟩, h5, h6⟩ => ?_
      exact ((h4.add (h5.const_mul _)).add (h6.const_mul _)).congr_of_eventuallyEq h3
    · refine (((h2'.and (Near.deriv_eq (h2 ⟨b, hb⟩))).and (h1.and (combF_diff 0 b))).and
        (hub.differentiable.and hL.differentiable)).mono
          fun d s ⟨⟨⟨h3, h4⟩, h5, h6⟩, h7, h8⟩ => ?_
      have h9 : deriv (fun s => rowF ρ z d s 0 b) s = deriv (fun s => combF d s 0 b) s +
          (d - 4) ^ ord b * deriv (u ⟨b, hb⟩ d) s + small ρ z d * deriv (fun s => sumF d s 3 b)
              s := by
        refine h4.trans ?_
        exact ((h6.hasDerivAt.add (h7.hasDerivAt.const_mul _)).add (h8.hasDerivAt.const_mul
            _)).deriv
      have h10 : ∑ a ∈ Finset.range 38, rowF ρ z d s 0 a * slopeF d s a b =
          ∑ a ∈ Finset.range 38, combF d s 0 a * slopeF d s a b +
            (d - 4) ^ ord b * ∑ a, u a d s * y a d s +
              small ρ z d * ∑ a : Fin 38, sumF d s 3 a * slopeF d s a b := by
        rw [Finset.sum_range, Finset.sum_range, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [h3 a]
        linear_combination u a d s * hy' a d s
      have h11 : ∑ j : Fin 29, bMat d s 0 j * rowF ρ z d s j b =
          ∑ j : Fin 29, bMat d s 0 j * combF d s j b +
            bMat d s 0 0 * ((d - 4) ^ ord b * u ⟨b, hb⟩ d s + small ρ z d * sumF d s 3 b) := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ (n := 28)]
        have h12 := h3 ⟨b, hb⟩
        have h13 : ∀ j : Fin 28, rowF ρ z d s (j.succ : Fin 29) b = combF d s (j.succ : Fin 29) b
            :=
          fun j => ite_eq_right (by simp)
        simp only [h13]
        change bMat d s 0 0 * rowF ρ z d s 0 b + _ = bMat d s 0 0 * combF d s 0 b + _ + _
        rw [h12]
        ring
      have h14 : remF ρ z d s 0 b = deriv (fun s => rowF ρ z d s 0 b) s +
        ∑ a ∈ Finset.range 38, rowF ρ z d s 0 a * slopeF d s a b -
          ∑ j : Fin 29, bMat d s 0 j * rowF ρ z d s j b := rfl
      rw [h14, h9, h10, h11]
      change deriv (fun s => combF d s 0 b) s + ∑ a ∈ Finset.range 38, combF d s 0 a * slopeF d s
          a b -
        ∑ j : Fin 29, bMat d s 0 j * combF d s j b = _ at h5
      linear_combination h5
  · have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    have h3 : ∀ d s a, rowF ρ z d s i a = combF d s i a := fun d s a => ite_eq_right hi'
    refine ⟨g, 0, hg, Reg.const 0, fun _ => rfl, by simpa only [h3] using combF_diff i b, ?_⟩
    refine h1.mono fun d s h => ?_
    have h4 : ∑ j : Fin 29, bMat d s i j * rowF ρ z d s j b =
        ∑ j : Fin 29, bMat d s i j * combF d s j b := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = 0
      · rw [hj, bMat_zero d s hi, zero_mul, zero_mul]
      · rw [rowF, ite_eq_right (show (j : ℕ) ≠ 0 from fun h => hj (Fin.ext h))]
    rw [remF, h4]
    simp only [h3]
    rw [h]
    simp

/-! ### The propositions of the statement -/

/-- **The first row.** -/
theorem firstRow (ρ : ℝ → ℝ) (z : ℝ) : (reduction ρ z).FirstRow ρ z :=
  Near.of_forall fun d _ s _ a => by
    change (d - 4) ^ scale.getD a 0 * rowF ρ z d s 0 a =
      ∑ w : Fin 4, factor ρ z d w * ((d - 4) ^ scale.getD a 0 * sumF d s w a)
    rw [rowF, ite_eq_left rfl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring

/-- **The closed system.** -/
theorem closed (ρ : ℝ → ℝ) (z : ℝ) : (reduction ρ z).Closed := by
  refine Near.all (ι := Fin 29) fun i => Near.all (ι := Fin 38) fun a => ?_
  obtain ⟨-, -, -, -, -, h, -⟩ := remF_eq ρ z i a.2
  refine h.mono fun d s h => ?_
  have h1 := (h.const_mul ((d - 4) ^ scale.getD a 0)).hasDerivAt
  have h2 : ∀ x y u : ℝ, x + (u + y - x) - y = u := fun x y u => by ring
  exact (h2 (∑ j : Fin 29, bMat d s i j * ((d - 4) ^ scale.getD a 0 * rowF ρ z d s j a))
    (∑ b : Fin 38, (d - 4) ^ scale.getD b 0 * rowF ρ z d s i b *
      ((d - 4) ^ scale.getD a 0 / (d - 4) ^ scale.getD b 0 * slopeF d s b a)) _).symm ▸ h1

/-- **The limit of the matrix.** -/
theorem matrixLimit (ρ : ℝ → ℝ) (z : ℝ) : (reduction ρ z).MatrixLimit := by
  have h1 : ∀ (i j : Fin 29) (s : ℝ), bMat 4 s i j = aMat s i j := fun i j s => by simp [bMat]
  refine ⟨?_, fun i j s₀ h => ?_⟩
  · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j s hs => ?_
    have h2 := (reg_bMat i j s hs).continuousAt.comp
      (f := fun s : ℝ => ((4, s) : ℝ × ℝ)) (by fun_prop : ContinuousAt _ s)
    refine ContinuousAt.continuousWithinAt ?_
    exact h2.congr (Eventually.of_forall fun s => h1 i j s)
  · have h2 := (reg_bMat i j).tendsto h
    rw [h1 i j s₀] at h2
    exact h2

/-- **The remainder is small.** -/
theorem smallRest {ρ : ℝ → ℝ} {z : ℝ} (hρ : FactorLimit ρ (9 / 8) (45 / 32) z) :
    (reduction ρ z).SmallRest := by
  intro (i : Fin 29) (a : Fin 38) s₀ h
  have hsm : Tendsto (fun p : ℝ × ℝ => small ρ z p.1) (toFour ×ˢ 𝓝 s₀) (𝓝 0) := hρ.comp tendsto_fst
  have ht : Tendsto (fun p : ℝ × ℝ => p.1 - 4) (toFour ×ˢ 𝓝 s₀) (𝓝 0) := by
    simpa using (Reg.fst.sub (Reg.const 4)).tendsto h
  obtain ⟨g, u, hg, hu, hu0, -, h1⟩ := remF_eq ρ z i a.2
  have h2 : ∀ {d s : ℝ}, d - 4 ≠ 0 → (reduction ρ z).R d s i a =
      (d - 4) ^ scale.getD a 0 * remF ρ z d s i a := by
    intro d s hd
    have h3 : (reduction ρ z).R d s i a =
      deriv (fun s => (d - 4) ^ scale.getD a 0 * rowF ρ z d s i a) s +
        ∑ b : Fin 38, (d - 4) ^ scale.getD b 0 * rowF ρ z d s i b *
          ((d - 4) ^ scale.getD a 0 / (d - 4) ^ scale.getD b 0 * slopeF d s b a) -
        ∑ j : Fin 29, bMat d s i j * ((d - 4) ^ scale.getD a 0 * rowF ρ z d s j a) := rfl
    rw [h3, remF, deriv_const_mul_field, Finset.sum_range, mul_sub, mul_add, Finset.mul_sum,
      Finset.mul_sum]
    refine congrArg₂ _ (congrArg₂ _ rfl (Finset.sum_congr rfl fun b _ => ?_))
      (Finset.sum_congr rfl fun j _ => by ring)
    have := pow_ne_zero (scale.getD b 0) hd
    field_simp
  have h3 : ∀ᶠ p : ℝ × ℝ in toFour ×ˢ 𝓝 s₀, (reduction ρ z).R p.1 p.2 i a *
      ((4 - p.1) ^ (reduction ρ z).order a)⁻¹ = if (a : ℕ) < 36 then (-1) ^ scale.getD a 0 *
        ((p.1 - 4) * g p.1 p.2 + small ρ z p.1 * u p.1 p.2) else -((p.1 - 4) * g p.1 p.2) := by
    filter_upwards [near_ne s₀ h, h1 s₀ h] with p hd h4
    have h5 : (reduction ρ z).order a = if (a : ℕ) < 36 then scale.getD a 0 else 3 := rfl
    rw [h2 hd, h4, h5, show 4 - p.1 = -(p.1 - 4) by ring]
    by_cases ha : (a : ℕ) < 36
    · rw [ite_eq_left ha, ite_eq_left ha, neg_pow, show ord a = 1 by simp [ord, ha]]
      have h6 := pow_ne_zero (scale.getD a 0) hd
      have h7 : ((-1 : ℝ) ^ scale.getD a 0) * (-1) ^ scale.getD a 0 = 1 := by
        rw [← mul_pow]; norm_num
      have h8 : ((-1 : ℝ) ^ scale.getD a 0)⁻¹ = (-1) ^ scale.getD a 0 := inv_eq_of_mul_eq_one_left
          h7
      rw [mul_inv, h8]
      field_simp
    · rw [ite_eq_right ha, ite_eq_right ha, scale_rest a a.2 (not_lt.1 ha), hu0 (not_lt.1 ha),
        show ord a = 4 by simp [ord, ha]]
      simp only [Pi.zero_apply]
      field_simp
      ring
  refine Tendsto.congr' (h3.mono fun _ h => h.symm) ?_
  have h4 := ht.mul (hg.tendsto h)
  split_ifs
  · simpa using (h4.add (hsm.mul (hu.tendsto h))).const_mul ((-1) ^ scale.getD a 0)
  · simpa using h4.neg

end QED.FourLoop.QuenchedLoop.Num.Red
