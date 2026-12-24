/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.WordExpansionSwap
public import QED.Polylog.MovingWordConst
public import QED.ThreeLoopE.SetEI1S2Ray

/-!
# The hypothesis of the swap rule for S2

Membership of `s2F` in the class of expansions along rays, term by term, and its corner profiles
`s2H`. The 201 terms enter only through a check on formal sums of words by the kernel.
-/

@[expose] public section

open Set Real Filter Topology QED.Polylog

namespace QED.ThreeLoopE

/-! ### Membership -/

theorem s2_letter_small : WexpLetter 1 fun Y => exp (-1 * Y) / (1 + exp (-1 * Y)) := by
  refine ⟨by fun_prop, 1, 1 / 2, 1, 1, one_pos, by norm_num, zero_le_one, one_pos, fun Y hY => ?_⟩
  have h1 : exp (-Y) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have h0 := exp_pos (-Y)
  simp only [neg_mul, one_mul]
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [show -Y - Y = -Y + -Y by ring, exp_add,
      show exp (-Y) / (1 + exp (-Y)) - exp (-Y) = -(exp (-Y) * exp (-Y) / (1 + exp (-Y))) by
      field_simp; ring, abs_neg, abs_of_pos (by positivity)]
    exact div_le_self (by positivity) (by linarith)

theorem s2_letter_large : WexpLetter 0 fun Y => exp (1 * Y) / (1 + exp (1 * Y)) := by
  refine ⟨by fun_prop, 1, 1 / 2, 1, 1, one_pos, by norm_num, zero_le_one, one_pos, fun Y hY => ?_⟩
  have h1 : 1 ≤ exp Y := one_le_exp hY
  simp only [one_mul, zero_mul, neg_zero, exp_zero, zero_sub, mul_one, exp_neg]
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [show exp Y / (1 + exp Y) - 1 = -(1 + exp Y)⁻¹ by field_simp; ring, abs_neg,
      abs_of_pos (by positivity)]
    exact inv_anti₀ (exp_pos Y) (by linarith)

/-- The three prefactors in terms of kernels. -/
theorem s2F_eq {t q : ℝ} (ht : 0 < t) (hq : 0 < q) : s2F t q =
    1 / 2 * ((1 - t * (t + 1)⁻¹) * (t * (t + s2Let q 4)⁻¹) * (1 - q * (q + 1)⁻¹)) *
      s2Sum s2WordsA t q + 1 / 2 * (1 - t * (t + s2Let q 4)⁻¹) * s2Sum s2WordsB t q +
      1 / 2 * (t * (t + 1)⁻¹) * s2Sum s2WordsC t q := by
  simp only [s2F, s2Let, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ite_false]
  have h1 : 2 * t ^ 2 * q + 2 * t ^ 2 + 4 * t * q + 2 * t + 2 * q =
    2 * (t + 1) * (t * (1 + q) + q) := by ring
  have h2 : 2 * t * q + 2 * t + 2 * q = 2 * (t * (1 + q) + q) := by ring
  rw [h1, h2]
  congr 2
  · congr 1; field_simp; ring
  · congr 1; field_simp; ring
  · field_simp

variable {M : Set ℝ} {ς : ℝ}

theorem s2Sum_mem (h0 : 0 ∈ M) (hς : ς = 1 ∨ ς = -1) {m : ℝ} (hm : m ∈ M)
    (hc : WexpLetter m fun Y => exp (ς * Y) / (1 + exp (ς * Y))) (L : List (List ℕ × ℤ × ℤ × ℤ)) :
    WexpMem M fun X Y => s2Sum L (exp X) (exp (ς * Y)) := by
  have hT (w : List ℕ) : WexpMem M fun X Y => s2InT (exp (ς * Y)) (exp X) w := by
    unfold s2InT
    split_ifs
    · have := wexp_word h0 (w := w.map fun i Y => s2Let (exp (ς * Y)) i) fun c h => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
        unfold s2Let
        split_ifs
        exacts [.inl fun _ _ => rfl, .inr ⟨0, h0, wexpLetter_one⟩, .inr ⟨m, hm, hc⟩]
      simpa only [List.map_map, Function.comp_def] using this
    · exact .const h0 0
  have hQ (w : List ℕ) : WexpMem M fun _ Y => s2InQ (exp (ς * Y)) w := by
    refine WexpMem.right_var h0 (h := fun T => s2InQ (exp T) w) ?_ hς
    unfold s2InQ
    split_ifs
    · have := (wexp_word h0 (w := w.map fun i _ => if i = 3 then 1 else 0) fun c h => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
        split_ifs
        exacts [.inr ⟨0, h0, wexpLetter_one⟩, .inl fun _ _ => rfl]).restrict
      simpa only [List.map_map, Function.comp_def] using this
    · exact .const 0
  refine WexpMem.list_sum h0 L fun p _ => .mul_const ?_ _
  exact mwordConv_rec (β := ℝ × ℝ) (P := fun G => WexpMem M fun X Y => G (X, Y))
    (fun _ _ => WexpMem.add) (F := fun z u => s2InT (exp (ς * z.2)) (exp z.1) u)
    (G := fun z v => s2InQ (exp (ς * z.2)) v) fun u v _ => (hT u).mul (hQ v)

theorem s2F_mem (h0 : 0 ∈ M) (hς : ς = 1 ∨ ς = -1) {m : ℝ} (hm : m ∈ M)
    (hc : WexpLetter m fun Y => exp (ς * Y) / (1 + exp (ς * Y))) :
    WexpMem M fun X Y => s2F (exp X) (exp (ς * Y)) := by
  have k1 := wexpLetter_one.kernel h0
  have kc : WexpMem M fun X Y => exp X * (exp X + s2Let (exp (ς * Y)) 4)⁻¹ := by
    simpa [s2Let] using hc.kernel hm
  have kq := WexpMem.right_var h0 (wexpE_kernel one_pos) hς
  have one := WexpMem.const h0 1
  have S := s2Sum_mem h0 hς hm hc
  refine (((((((one.sub k1).mul kc).mul (one.sub kq)).mul_const (1 / 2)).mul (S _)).add
    (((one.sub kc).mul_const (1 / 2)).mul (S _))).add ((k1.mul_const (1 / 2)).mul (S _))).congr
    fun X Y _ => (s2F_eq (exp_pos X) (exp_pos _)).symm

/-! ### The limit on the ray -/

/-- `g Y` equals `g' Y`, a polynomial in `Y`, up to terms that are smaller than every power of
`1 / Y`; here `q = exp (-Y)`. -/
def S2Eq (g g' : ℝ → ℝ) : Prop := ∃ P : Polynomial ℝ, (∀ Y, P.eval Y = g' Y) ∧
  I4OuterLogExpansion atTop (fun x => g (log x)) P

namespace S2Eq

variable {g g' h h' : ℝ → ℝ}

theorem const (c : ℝ) : S2Eq (fun _ => c) fun _ => c :=
  ⟨.C c, by simp, i4_outer_log_expansion_const _ c⟩

theorem add : S2Eq g g' → S2Eq h h' → S2Eq (fun Y => g Y + h Y) fun Y => g' Y + h' Y :=
  fun ⟨P, h1, h2⟩ ⟨Q, h3, h4⟩ => ⟨P + Q, by simp [h1, h3], i4_outer_log_expansion_add h2 h4⟩

theorem mul : S2Eq g g' → S2Eq h h' → S2Eq (fun Y => g Y * h Y) fun Y => g' Y * h' Y :=
  fun ⟨P, h1, h2⟩ ⟨Q, h3, h4⟩ => ⟨P * Q, by simp [h1, h3], i4_outer_log_expansion_mul h2 h4⟩

theorem tendsto : S2Eq g g' → Tendsto (fun Y => g Y - g' Y) atTop (𝓝 0) := fun ⟨P, h1, h2⟩ =>
  ((h2 0).comp tendsto_exp_atTop).congr fun Y => by simp [h1]

theorem of_le {C δ : ℝ} (hδ : 0 < δ) (h' : ∃ P : Polynomial ℝ, ∀ Y, P.eval Y = g' Y)
    (h : ∀ Y, 0 ≤ Y → |g Y - g' Y| ≤ C * exp (-δ * Y)) : S2Eq g g' := by
  obtain ⟨P, hP⟩ := h'
  refine ⟨P, hP, mword_remainder_atTop (A := C) hδ ?_⟩
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [hP, rpow_def_of_pos (one_pos.trans_le hx), mul_comm (log x)]
  exact h _ (log_nonneg hx)

/-- Functions of `t` and `q` with the rate of `s2_ray_word`. -/
theorem of_rate {f f' : ℝ → ℝ → ℝ} (h : ∀ b, 0 < b → WexpRateAt 1 1 b fun X Y =>
      f X Y - f' (X + 1 * Y) Y) {T : ℝ} (h' : ∃ P : Polynomial ℝ, ∀ Y, P.eval Y = f' T Y) :
    S2Eq (fun Y => f (T - Y) Y) (f' T) := by
  obtain ⟨C, hC, h1⟩ := h (1 / 4) (by norm_num) (1 / 2) (by norm_num) (by norm_num)
  refine of_le (C := C * exp (1 / 2 * T)) (δ := 1 / 4) (by norm_num) h' fun Y hY => ?_
  have := h1 (T - Y) Y hY
  simp only [show T - Y + 1 * Y = T by ring] at this
  refine this.trans (le_of_eq ?_)
  rw [mul_assoc C, ← exp_add]
  ring_nf

end S2Eq

theorem s2_poly_pow (p : Prop) [Decidable p] (n : ℕ) : ∃ P : Polynomial ℝ, ∀ Y, P.eval Y =
    if p then (-Y) ^ n / (n.factorial : ℝ) else 0 := by
  split_ifs
  exacts [⟨(-.X) ^ n * .C (n.factorial : ℝ)⁻¹, fun Y => by simp [div_eq_mul_inv]⟩, ⟨0, by simp⟩]

theorem s2Ray_poly (T : ℝ) (w : List ℕ) : ∃ P : Polynomial ℝ, ∀ Y, P.eval Y = s2Ray T Y w :=
  mwordConv_rec (β := ℝ) (P := fun G => ∃ P : Polynomial ℝ, ∀ Y, P.eval Y = G Y)
    (fun _ _ ⟨P, h⟩ ⟨Q, h'⟩ => ⟨P + Q, by simp [h, h']⟩) (F := fun _ => s2RayT T) (G := s2RayZ)
    fun u v _ => (s2_poly_pow (∀ i ∈ v, i = 0) v.length).imp' (.C (s2RayT T u) * ·)
      fun P h Y => by simp [h, s2RayZ]

/-- The part in `q` on the ray: powers of `log q`, for words without the letter `q + 1`. -/
noncomputable def s2RayQ (Y : ℝ) (u : List ℕ) : ℝ :=
  if ∀ i ∈ u, i = 1 ∨ i = 4 then (-Y) ^ u.length / (u.length.factorial : ℝ) else 0

theorem s2RayQ_eq (u : List ℕ) : S2Eq (fun Y => s2InQ (exp (-1 * Y)) u) fun Y => s2RayQ Y u := by
  suffices h : ∃ C, ∀ Y, 0 ≤ Y → |s2InQ (exp (-1 * Y)) u - s2RayQ Y u| ≤ C * exp (-(1 / 4) * Y) from
    h.elim fun C h => .of_le (by norm_num) (s2_poly_pow _ _) h
  by_cases hu : ∀ i ∈ u, i = 1 ∨ i = 4
  · refine ⟨0, fun Y _ => ?_⟩
    have h1 : MwordZeros (0 : ℝ) (u.map fun i => if i = 3 then (1 : ℝ) else 0) := fun r hr => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      rcases hu i hi with rfl | rfl <;> simp
    rw [s2InQ, ite_eq_left fun i hi => (hu i hi).imp_right .inr, s2RayQ, ite_eq_left hu, mword,
      mwordK_of_zeros h1, log_exp, List.length_map, neg_one_mul]
    simp
  · simp only [s2RayQ, ite_eq_right hu]
    by_cases hu' : ∀ i ∈ u, i = 1 ∨ i = 3 ∨ i = 4
    · simp only [s2InQ, ite_eq_left hu', sub_zero]
      have hz : ¬MwordZeros (0 : ℝ) (u.map fun i => if i = 3 then (1 : ℝ) else 0) := fun h => by
        refine hu fun i hi => ?_
        have h3 := h _ (List.mem_map_of_mem hi)
        have h4 : i ≠ 3 := fun h4 => by simp [h4] at h3
        have := hu' i hi
        omega
      obtain ⟨C, hC, h1⟩ := mwordK_local_bound (K := mwordKernel) (o := 0) (B := 2) (b := 1)
        (fun r hr => mwordGood_real (.inl (s2_nonneg u 3 r hr))) one_lt_two (ε := 1 / 4)
        (by norm_num) le_rfl
      refine ⟨C, fun Y hY => ?_⟩
      refine ((h1 _ ⟨exp_pos _, exp_le_one_iff.2 (by linarith)⟩).2 hz).trans ?_
      rw [← exp_mul]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) hC
    · exact ⟨0, fun Y _ => by simp [s2InQ, hu']⟩

/-- A word of the table on the ray. -/
noncomputable def s2RayWord (T Y : ℝ) (w : List ℕ) : ℝ :=
  mwordConv (fun u => if ∀ i ∈ u, i = 0 ∨ i = 2 ∨ i = 4 then s2Ray T Y u else 0) (s2RayQ Y)
    w.reverse

theorem s2RayWord_eq (T : ℝ) (w : List ℕ) :
    S2Eq (fun Y => s2Word w (exp (T - Y)) (exp (-1 * Y))) fun Y => s2RayWord T Y w := by
  refine mwordConv_rec (β := Bool × ℝ)
    (P := fun G => S2Eq (fun Y => G (true, Y)) fun Y => G (false, Y))
    (fun _ _ => S2Eq.add) (F := fun z u => if z.1 then s2InT (exp (-1 * z.2)) (exp (T - z.2)) u else
      if ∀ i ∈ u, i = 0 ∨ i = 2 ∨ i = 4 then s2Ray T z.2 u else 0)
    (G := fun z v => if z.1 then s2InQ (exp (-1 * z.2)) v else s2RayQ z.2 v) fun u v _ => ?_
  refine S2Eq.mul ?_ (s2RayQ_eq v)
  by_cases hu : ∀ i ∈ u, i = 0 ∨ i = 2 ∨ i = 4
  · simp only [ite_true, Bool.false_eq_true, ite_false, s2InT, ite_eq_left hu, neg_one_mul]
    exact .of_rate (f' := fun T Y => s2Ray T Y u) (fun b hb => s2_ray_word hu hb) (s2Ray_poly T u)
  · simpa only [ite_true, Bool.false_eq_true, ite_false, s2InT, ite_eq_right hu] using .const 0

end QED.ThreeLoopE

end
