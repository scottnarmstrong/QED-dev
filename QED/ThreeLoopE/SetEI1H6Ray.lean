/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H6Data
public import QED.ThreeLoopE.SetEI1H6Mem
import Mathlib.Tactic.FieldSimp

/-!
# The limit of `i1uF` on the ray `p t = v`

`h6F_ray`: at `p = v / t`, `t = exp Y → ∞`, the function `i1uF p q t` is a polynomial in `Y` with
the coefficients `h6A q k v`, up to terms that are smaller than every power of `1 / Y`.
-/

@[expose] public section

open Set Real Filter Topology QED.Polylog

namespace QED.ThreeLoopE

/-- The letters in `v`, as functions of `q`. -/
noncomputable def h6Rat : ℕ → I1URat
  | 0 => ((0, 0, 0), (1, 0, 0))
  | 1 => ((1, 0, 0), (1, 0, 0))
  | _ => ((0, 1, 0), (1, 1, 0))

/-- The letters `0`, `1`, `q / (q + 1)`. -/
noncomputable def h6Let (q : ℝ) (i : ℕ) : ℝ := i1uRat (h6Rat i) q

variable {q v Y : ℝ}

@[simp] theorem h6Let_zero : h6Let q 0 = 0 := by simp [h6Let, h6Rat, i1uRat, i1uQuad]

@[simp] theorem h6Let_one : h6Let q 1 = 1 := by simp [h6Let, h6Rat, i1uRat, i1uQuad]

theorem h6Let_two (k : ℕ) : h6Let q (k + 2) = q / (q + 1) := by
  simp [h6Let, h6Rat, i1uRat, i1uQuad, add_comm]

theorem h6Let_pos (hq : 0 < q) : ∀ k, k ≠ 0 → 0 < h6Let q k
  | 0, h => absurd rfl h
  | 1, _ => by simp
  | k + 2, _ => by rw [h6Let_two]; positivity

theorem h6Let_nonneg (hq : 0 < q) (k : ℕ) : 0 ≤ h6Let q k := by
  rcases eq_or_ne k 0 with rfl | h
  · simp
  · exact (h6Let_pos hq k h).le

theorem h6Let_eq_zero (hq : 0 < q) (k : ℕ) : h6Let q k = 0 ↔ k = 0 :=
  ⟨fun h => by_contra fun h' => (h6Let_pos hq k h').ne' h, fun h => by simp [h]⟩

theorem h6Let_word (hq : 0 < q) (w : List ℕ) : ∀ r ∈ w.map (h6Let q), 0 ≤ r :=
  List.forall_mem_map.2 fun k _ => h6Let_nonneg hq k

/-! ### The three parts of a word -/

theorem s2Eq_self {g : ℝ → ℝ} (h : ∃ P : Polynomial ℝ, ∀ Y, P.eval Y = g Y) : S2Eq g g :=
  .of_le (C := 0) one_pos h fun Y _ => by simp

theorem h6LetY_eq_zero (hq : 0 < q) {y : ℝ} (hy : 0 ≤ y) (i : ℕ) :
    h6LetY q i y = 0 ↔ ¬(i = 6 ∨ i = 7 ∨ i = 8) := by
  unfold h6LetY
  split_ifs with h1 h2 h3
  · simpa [h1] using by positivity
  · have : q / ((q + 1) * (1 + y)) ≠ 0 := by positivity
    simpa [h2] using this
  · have : (q + 1 + q * y) / ((q + 1) * (1 + y) ^ 2) ≠ 0 := by positivity
    simpa [h3] using this
  · simp [h1, h2, h3]

theorem h6Pow_letY (hq : 0 < q) {y : ℝ} (hy : 0 ≤ y) (Z : ℝ) (w : List ℕ) :
    h6Pow Z (w.map (h6LetY q · y)) = if ∀ i ∈ w, ¬(i = 6 ∨ i = 7 ∨ i = 8) then
      Z ^ w.length / (w.length.factorial : ℝ) else 0 := by
  simp only [h6Pow, List.forall_mem_map, h6LetY_eq_zero hq hy, List.length_map]

/-- The part in `p`. -/
theorem h6P_ray (hq : 0 < q) (T : ℝ) (w : List ℕ) :
    S2Eq (fun Y => i1uInP (exp (T - Y)) q (exp (1 * Y)) w) fun Y => wordCode h6CodeP (fun u =>
      mwordConv (fun u => mword u (exp T)) (h6Pow (-Y)) (u.map (h6Let q))) w := by
  have e (Y : ℝ) := wordCode_ite (f := h6CodeP) (g := (h6LetY q · 0)) (r := h6Let q)
    (S := [2, 6, 7, 8]) (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> refine ⟨_, rfl, ?_⟩
      · simp [h6LetY]
      · simp [h6LetY]
      · rw [h6Let_two]; simp [h6LetY]
      · have : q + 1 ≠ 0 := by positivity
        simp [h6LetY, this]) (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      unfold h6CodeP; split <;> simp_all)
    (mwordConv (fun u => mword u (exp T)) (h6Pow (-Y))) w
  simp only [← e, i1uInP]
  by_cases hw : ∀ i ∈ w, i ∈ [2, 6, 7, 8]
  · simp only [ite_eq_left hw, mwordConv_map]
    refine S2Eq.congr (S2Eq.conv (w := w)
      (F := fun Y u => mword (u.map (h6LetY q · (exp (-Y)))) (exp T))
      (F' := fun _ u => mword (u.map (h6LetY q · 0)) (exp T))
      (G := fun Y u => h6Pow (-Y) (u.map (h6LetY q · 0)))
      (G' := fun Y u => h6Pow (-Y) (u.map (h6LetY q · 0))) (fun u => ?_) fun u => ?_)
      (fun Y hY => ?_) fun _ => rfl
    · refine h6_letters (fun i _ => ?_) (exp_pos T)
      by_cases hi : i = 6 ∨ i = 7 ∨ i = 8
      · refine .inr ⟨?_, h6_diff ?_⟩
        · rcases hi with rfl | rfl | rfl <;> simp [h6LetY] <;> positivity
        · have : q + 1 ≠ 0 := by positivity
          change DifferentiableAt ℝ (fun y => h6LetY q i y) 0
          rcases hi with rfl | rfl | rfl <;>
            simp only [h6LetY, ite_true, Nat.reduceEqDiff, ite_false] <;>
          exact DifferentiableAt.div (by fun_prop) (by fun_prop) (by simp [this])
      · simp only [not_or] at hi
        exact .inl (by simp [h6LetY, hi])
    · refine s2Eq_self ?_
      simp only [h6Pow_letY hq le_rfl]
      exact s2_poly_pow _ _
    · have e1 : w.map (i1uLetP q (exp (1 * Y))) =
          (w.map (h6LetY q · (exp (-Y)))).map (exp (-Y) * ·) := by
        rw [List.map_map]
        exact List.map_congr_left fun i _ => by rw [one_mul, h6LetP_top]; rfl
      have h0 : ∀ r ∈ w.map (h6LetY q · (exp (-Y))), 0 ≤ r := List.forall_mem_map.2 fun i _ => by
        unfold h6LetY; split_ifs <;> positivity
      rw [e1, show exp (T - Y) = exp (-Y) * exp T by rw [← exp_add]; ring_nf,
        h6_scale (exp_pos _) h0 (exp_pos T), log_exp, mwordConv_map]
      simp only [h6Pow_letY hq le_rfl, h6Pow_letY hq (exp_pos (-Y)).le]
  · simpa only [ite_eq_right hw] using S2Eq.const 0

/-- The part in `q`. -/
theorem h6Q_ray (hq : 0 < q) (w : List ℕ) : S2Eq (fun Y => i1uInQ q (exp (1 * Y)) w)
    fun _ => wordCode h6CodeQ (fun u => mword (u.map i1uRootT) q) w := by
  have e := wordCode_ite (f := h6CodeQ) (g := fun i => if i = 3 ∨ i = 5 ∨ i = 8 then (1 : ℝ) else 0)
    (r := i1uRootT) (S := [0, 3, 5, 7, 8]) (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, by simp [i1uRootT]⟩)
    (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      unfold h6CodeQ; split <;> simp_all) (fun u => mword u q) w
  simp only [← e, i1uInQ]
  split_ifs with hw
  · refine (h6_letters
      (d := fun i y => if i = 3 then 1 else if i = 5 ∨ i = 8 then 1 / (1 + y) else 0)
      (k := fun i => if i = 3 ∨ i = 5 ∨ i = 8 then (1 : ℝ) else 0) (w := w) (fun i _ => ?_)
      hq).congr (fun Y _ => ?_) fun _ => rfl
    · by_cases h3 : i = 3
      · exact .inr ⟨by simp [h3], 0, by simp [h3]⟩
      · by_cases h5 : i = 5 ∨ i = 8
        · refine .inr ⟨by simp [h5], ?_⟩
          have := h6_diff (G := fun y : ℝ => 1 / (1 + y))
            (DifferentiableAt.div (by fun_prop) (by fun_prop) (by simp))
          simpa [h3, h5] using this
        · exact .inl (by simp [h3, h5])
    · congr 1
      refine List.map_congr_left fun i _ => ?_
      unfold i1uLetQ
      split_ifs
      · rfl
      · have := h6LetQ_top Y
        simp only [i1uLetQ, true_or, ite_true, Nat.reduceEqDiff, ite_false] at this
        rw [one_mul, this]
      · rfl
  · exact .const 0

/-- The part in `t`. -/
theorem h6T_ray (w : List ℕ) : S2Eq (fun Y => i1uInT (exp (1 * Y)) w) fun Y =>
    wordCode i1uCodeT (fun u => mwordConv (fun u => Y ^ u.length / (u.length.factorial : ℝ))
      mwordInf (u.map (h6Let q))) w := by
  have e (Y : ℝ) := wordCode_ite (f := i1uCodeT) (g := i1uLetT) (r := h6Let q)
    (S := [1, 4, 5, 8]) (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, by simp [i1uLetT]⟩)
    (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      unfold i1uCodeT; split <;> simp_all)
    (mwordConv (fun u => Y ^ u.length / (u.length.factorial : ℝ)) mwordInf) w
  simp only [← e, i1uInT, one_mul]
  split_ifs with hw
  · exact h6_word_exp (List.forall_mem_map.2 fun i _ => by unfold i1uLetT; split_ifs <;> simp)
  · exact .const 0

/-! ### A word -/

/-- A term of a word without its power of `Y`. -/
noncomputable def h6Coef (q v : ℝ) (c : List ℕ × ℕ × List ℕ × ℕ × List ℕ) : ℝ :=
  mword (c.1.map (h6Let q)) v * ((-1) ^ c.2.1 / ((c.2.1.factorial : ℝ) * c.2.2.2.1.factorial)) *
    (mword (c.2.2.1.map i1uRootT) q * mwordInf (c.2.2.2.2.map (h6Let q)))

theorem h6_sum_flatMap {α β : Type*} (L : List α) (f : α → List β) (g : β → ℝ) :
    ((L.flatMap f).map g).sum = (L.map fun a => ((f a).map g).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

theorem h6Cuts_sum (hq : 0 < q) (w : List ℕ) :
    mwordConv (wordCode h6CodeP fun u =>
        mwordConv (fun u => mword u v) (h6Pow (-Y)) (u.map (h6Let q)))
      (mwordConv (wordCode h6CodeQ fun u => mword (u.map i1uRootT) q)
        (wordCode i1uCodeT fun u => mwordConv (fun u => Y ^ u.length / (u.length.factorial : ℝ))
          mwordInf (u.map (h6Let q)))) w =
      ((h6Cuts w).map fun c => Y ^ (c.2.1 + c.2.2.2.1) * h6Coef q v c).sum := by
  rw [mwordConv_code, h6Cuts, h6_sum_flatMap]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  rw [h6_sum_flatMap, mwordConv_map, mwordConv_splits, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  have e : (∀ r ∈ s.2.map (h6Let q), r = 0) ↔ s.2.all (Nat.beq 0) = true := by
    simp only [List.forall_mem_map, h6Let_eq_zero hq, List.all_eq_true]
    exact forall₂_congr fun k _ =>
      ⟨fun h => by rw [h]; rfl, fun h => (Nat.eq_of_beq_eq_true h).symm⟩
  by_cases hs : s.2.all (Nat.beq 0) = true
  · rw [ite_eq_left hs, h6_sum_flatMap, h6Pow, ite_eq_left (e.2 hs), List.length_map,
      mwordConv_code, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun z _ => ?_
    rw [wordCode_eq, h6_sum_flatMap, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    rw [mwordConv_map, mwordConv_splits, List.map_map, ← List.sum_map_mul_left,
      ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp_apply, h6Coef, List.length_map]
    rw [neg_pow, pow_add]
    field_simp
  · rw [ite_eq_right hs, h6Pow, ite_eq_right fun h => hs (e.1 h)]
    simp

theorem h6Word_ray (hq : 0 < q) (T : ℝ) (w : List ℕ) :
    S2Eq (fun Y => i1uWord (exp (T - Y)) q (exp (1 * Y)) w) fun Y =>
      ((h6Cuts w.reverse).map fun c => Y ^ (c.2.1 + c.2.2.2.1) * h6Coef q (exp T) c).sum :=
  (S2Eq.conv (h6P_ray hq T) fun _ => S2Eq.conv (h6Q_ray hq) (h6T_ray (q := q))).congr
    (fun _ _ => rfl) fun _ => h6Cuts_sum hq _

/-! ### The sums -/

/-- The coefficient of a word. -/
noncomputable def h6Zeta (a : List ℕ × ℤ × ℤ × ℤ) : ℝ :=
  a.2.1 + a.2.2.1 * (π ^ 2 / 6) + a.2.2.2 * zeta3

/-- The coefficient of `Y ^ k` in a sum of words. -/
noncomputable def h6Val (q : ℝ) (L : List (List ℕ × ℤ × ℤ × ℤ)) (k : ℕ) (v : ℝ) : ℝ :=
  (L.map fun a => h6Zeta a * ((h6Cuts a.1.reverse).map fun c =>
    if c.2.1 + c.2.2.2.1 = k then h6Coef q v c else 0).sum).sum

theorem h6Val_sum {L : List (List ℕ × ℤ × ℤ × ℤ)} (hL : h6Small L = true) (φ : ℕ → ℝ) :
    ∑ k ∈ Finset.range 3, φ k * h6Val q L k v = (L.map fun a => h6Zeta a *
      ((h6Cuts a.1.reverse).map fun c => φ (c.2.1 + c.2.2.2.1) * h6Coef q v c).sum).sum := by
  have inner (C : List (List ℕ × ℕ × List ℕ × ℕ × List ℕ))
      (hC : ∀ c ∈ C, c.2.1 + c.2.2.2.1 < 3) :
      ∑ k ∈ Finset.range 3, φ k * (C.map fun c =>
        if c.2.1 + c.2.2.2.1 = k then h6Coef q v c else 0).sum =
        (C.map fun c => φ (c.2.1 + c.2.2.2.1) * h6Coef q v c).sum := by
    induction C with
    | nil => simp
    | cons c C ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
      rw [ih fun c hc => hC c (List.mem_cons_of_mem _ hc)]
      congr 1
      simp [mul_ite, Finset.sum_ite_eq, hC c List.mem_cons_self]
  simp only [h6Small, List.all_eq_true] at hL
  unfold h6Val
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [ih fun a ha => hL a (List.mem_cons_of_mem _ ha),
      ← inner _ fun c hc => Nat.le_of_ble_eq_true (hL a List.mem_cons_self c hc), Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring

theorem h6Sum_ray (hq : 0 < q) (T : ℝ) (L : List (List ℕ × ℤ × ℤ × ℤ)) :
    S2Eq (fun Y => i1uSum L (exp (T - Y)) q (exp (1 * Y))) fun Y => (L.map fun a => h6Zeta a *
      ((h6Cuts a.1.reverse).map fun c => Y ^ (c.2.1 + c.2.2.2.1) * h6Coef q (exp T) c).sum).sum :=
  S2Eq.list_sum L fun a _ => (S2Eq.const _).mul (h6Word_ray hq T a.1)

/-- The coefficient of `Y ^ k` on the ray. -/
noncomputable def h6A (q : ℝ) (k : ℕ) (v : ℝ) : ℝ :=
  1 / 2 * ((1 - v * (v + h6Let q 2)⁻¹) * h6Val q i1uWords3 k v +
    v * (v + h6Let q 2)⁻¹ * h6Val q i1uWords5 k v)

/-- **The limit on the ray.** -/
theorem h6F_ray (hq : 0 < q) (T : ℝ) : S2Eq (fun Y => i1uF (exp (T - Y)) q (exp (1 * Y)))
    fun Y => ∑ k ∈ Finset.range 3, Y ^ k * h6A q k (exp T) := by
  have t1 (r : ℝ) : S2Eq (fun Y => exp (1 * Y) * (exp (1 * Y) + r)⁻¹) fun _ => 1 := by
    refine h6_eq_of_diff (G := fun y => (1 + r * y)⁻¹)
      (DifferentiableAt.inv (by fun_prop) (by simp)) (by simp) fun Y => ?_
    rw [one_mul, exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv, inv_eq_one_div,
      show 1 + r / exp Y = (exp Y + r) / exp Y by field_simp, one_div_div]
  have k : S2Eq (fun Y => exp (T - Y) * (exp (T - Y) + h6Root q (exp (1 * Y)))⁻¹)
      fun _ => exp T * (exp T + h6Let q 2)⁻¹ := by
    refine h6_eq_of_diff (G := fun y => exp T * (exp T + q / (q + 1 + q * y))⁻¹) ?_ ?_ fun Y => ?_
    · refine DifferentiableAt.const_mul (DifferentiableAt.inv ((differentiableAt_const _).add
        (DifferentiableAt.div (by fun_prop) (by fun_prop) ?_)) ?_) _
      · simp; positivity
      · simp only [mul_zero, add_zero]; positivity
    · simp [h6Let_two (q := q) 0]
    · rw [one_mul, h6Root_top hq, show T - Y = -Y + T by ring, exp_add, ← mul_add, mul_inv]
      have := exp_pos (-Y)
      field_simp
  have one := S2Eq.const 1
  have m := S2Eq.const (-1)
  have h := S2Eq.const (1 / 2)
  have b := (S2Eq.const q⁻¹).mul (one.add (m.mul (t1 (q / (q + 1)))))
  have S := h6Sum_ray hq T
  have k' := one.add (m.mul k)
  have H := (((((h.mul ((one.add (m.mul (t1 1))).mul k')).mul (S i1uWords1)).add
    ((h.mul (((t1 1).mul (k.mul b)).mul k')).mul (S i1uWords2))).add
    ((h.mul ((t1 1).mul k')).mul (S i1uWords3))).add
    ((h.mul ((one.add (m.mul (t1 (q / (q + 1))))).mul k)).mul (S i1uWords4))).add
    ((h.mul ((t1 1).mul (k.mul (one.add (k.mul b))))).mul (S i1uWords5))
  refine H.congr (fun Y _ => ?_) fun Y => ?_
  · rw [h6F_eq (exp_pos _) hq (exp_pos _)]
    ring
  · rw [← h6Val_sum h6_small₃ (Y ^ ·), ← h6Val_sum h6_small₅ (Y ^ ·)]
    simp only [h6A, Finset.sum_range_succ, Finset.sum_range_zero]
    ring

end QED.ThreeLoopE

end
