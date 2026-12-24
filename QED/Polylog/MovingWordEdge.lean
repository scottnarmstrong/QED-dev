/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.FinitePartCut
public import QED.Polylog.MovingWordInf

/-!
# Words at the edges: end point to zero, and all letters to infinity

* `mword_expansion_zero`: for `x → 0` a word with a letter `≠ 0` is negligible.
* `mword_letters_top`: the same for fixed `x` when all the letters `≠ 0` go to infinity like `y`.
* `expansion_list`: the expansion of a finite sum of terms, each negligible or a power of the
  logarithm, in the form `cutPoly`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology Polynomial QED.ThreeLoopE

namespace QED.Polylog

/-- A power bound at `0` makes a function negligible. -/
theorem expansion_zero_of_bound {f : ℝ → ℝ} {A δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ x in 𝓝[>] (0 : ℝ), |f x| ≤ A * x ^ δ) : I4OuterLogExpansion (𝓝[>] 0) f 0 := by
  intro n
  have h1 : ∀ᶠ y in atTop, |f y⁻¹| ≤ A * y ^ (-δ) := by
    filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually h, eventually_gt_atTop 0] with y hy h0
    rwa [inv_rpow h0.le, ← rpow_neg h0.le] at hy
  have h2 := ((mword_remainder_atTop hδ h1 n).comp tendsto_inv_nhdsGT_zero).const_mul ((-1) ^ n)
  rw [mul_zero] at h2
  refine h2.congr fun x => ?_
  simp only [Function.comp_apply, inv_inv, log_inv, eval_zero, sub_zero, neg_pow (log x)]
  rw [show (-1 : ℝ) ^ n * (f x * ((-1) ^ n * log x ^ n)) =
    ((-1) ^ n * (-1) ^ n) * (f x * log x ^ n) by ring, ← mul_pow]
  simp

/-- A power bound at `∞` makes a function negligible. -/
theorem expansion_top_of_bound {f : ℝ → ℝ} {A δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ x in atTop, |f x| ≤ A * x ^ (-δ)) : I4OuterLogExpansion atTop f 0 := fun n => by
  simpa using mword_remainder_atTop hδ h n

theorem mword_zeros {w : List ℝ} (hw : MwordZeros 0 w) (x : ℝ) :
    mword w x = log x ^ w.length / (w.length.factorial : ℝ) := mwordK_of_zeros hw x

theorem mword_expansion_zero {w : List ℝ} (hw : ∀ r ∈ w, 0 ≤ r) (hz : ¬MwordZeros 0 w) :
    I4OuterLogExpansion (𝓝[>] 0) (mword w) 0 := by
  obtain ⟨C, _, h⟩ := mwordK_local_bound (B := 2) (b := 1) (ε := 1 / 4)
    (fun r hr => mwordGood_real (Or.inl (hw r hr))) (by norm_num) (by norm_num) le_rfl
  refine expansion_zero_of_bound (A := C) (δ := 1 / 4) (by norm_num) ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with x hx using (h x hx).2 hz

/-- Kernels scaled by a factor for each letter. -/
theorem mwordK_scale {α : Type*} [DecidableEq α] {K : α → ℝ → ℝ} {o : α} {l : α → ℝ}
    (hl : l o = 1) (w : List α) (x : ℝ) :
    mwordK (fun a t => l a * K a t) o w x = (w.map l).prod * mwordK K o w x := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    by_cases hz : MwordZeros o (a :: w)
    · rw [mwordK_of_zeros hz, mwordK_of_zeros hz, List.prod_eq_one, one_mul]
      intro r hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
      rw [hz b hb, hl]
    · rw [mwordK_cons hz, mwordK_cons hz, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [ih, List.map_cons, List.prod_cons]
      ring

theorem list_le_prod {L : List ℝ} (h : ∀ r ∈ L, 1 ≤ r) : 1 ≤ L.prod ∧ ∀ r ∈ L, r ≤ L.prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨h1, h2⟩ := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
    have ha := h a List.mem_cons_self
    rw [List.prod_cons]
    refine ⟨by nlinarith, fun r hr => ?_⟩
    rcases List.mem_cons.1 hr with rfl | hr
    · nlinarith
    · nlinarith [h2 r hr]

/-- **All letters to infinity**, the end point `x` fixed. The letter with index `0` is zero. -/
theorem mword_letters_top {c : ℕ → ℝ → ℝ} (h0 : ∀ y, c 0 y = 0)
    (hc : ∀ i, i ≠ 0 → ∀ y, 0 < y → y / 2 ≤ c i y) {w : List ℕ} (hz : ¬∀ i ∈ w, i = 0) {x : ℝ}
    (hx : 0 < x) : I4OuterLogExpansion atTop (fun y => mword (w.map (c · y)) x) 0 := by
  obtain ⟨C, hC, hb⟩ := mwordK_bound (α := ℕ) w.length (ε := 1 / 4) (κ := 2 * max 1 x)
    (by norm_num) le_rfl (by linarith [le_max_left 1 x])
  refine expansion_top_of_bound (A := C * 1 ^ (-(2 * (1 / 4)) : ℝ) * x ^ (1 / 4 : ℝ)) (δ := 1)
    one_pos ?_
  filter_upwards [eventually_ge_atTop 1] with y hy
  have hy0 : 0 < y := one_pos.trans_le hy
  set l : ℕ → ℝ := fun i => if i = 0 then 1 else y with hl
  have h1 := mwordK_scale (K := fun i t => (t + c i y)⁻¹) (o := 0) (l := l) (by simp [hl]) w x
  rw [mwordK_eq_mword (c := (c · y)) (fun i _ => ⟨fun h => h ▸ h0 y, fun h => by
    by_contra hi
    have := hc i hi y hy0
    linarith⟩) (fun _ _ _ => rfl)] at h1
  have h2 := (hb (fun i t => l i * (t + c i y)⁻¹) 0 w rfl 1 x one_pos le_rfl hx fun i _ =>
    ⟨fun hi t => by simp [hl, hi, h0], fun hi t ht => ?_⟩).2.1 hz
  · rw [h1, abs_mul] at h2
    have h3 : y ≤ (w.map l).prod := by
      have h1l (i : ℕ) : 1 ≤ l i := by simp only [hl]; split_ifs <;> linarith
      push Not at hz
      obtain ⟨i, hi, hi0⟩ := hz
      have : l i ≤ (w.map l).prod := (list_le_prod (by simpa using fun a _ => h1l a)).2 _
        (List.mem_map_of_mem hi)
      simpa [hl, hi0] using this
    rw [abs_of_pos (hy0.trans_le h3)] at h2
    rw [rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hy0, mul_comm]
    exact (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)).trans h2
  · have h4 := hc i hi y hy0
    have h5 : 0 < t + c i y := by linarith [ht.1]
    have h6 : l i * (t + c i y)⁻¹ ≤ 2 := by
      simp only [hl, hi, ite_false]
      rw [← div_eq_mul_inv, div_le_iff₀ h5]
      linarith [ht.1]
    have h7 : 0 < l i * (t + c i y)⁻¹ := by simp only [hl, hi, ite_false]; positivity
    have h8 : 1 ≤ max 1 x * min 1⁻¹ t⁻¹ := by
      have hm : (0 : ℝ) < max 1 x := lt_max_of_lt_left one_pos
      rcases min_choice (1 : ℝ)⁻¹ t⁻¹ with h | h <;> rw [h]
      · simp
      · rw [← div_eq_mul_inv, le_div_iff₀ ht.1, one_mul]
        exact ht.2.trans (le_max_right _ _)
    rw [abs_of_pos h7, mul_assoc]
    linarith

/-- **A finite sum of terms**, each negligible (`n c = none`) or a multiple of a power of the
logarithm. -/
theorem expansion_list {β : Type*} {l : Filter ℝ} {F : β → ℝ → ℝ} {n : β → Option ℕ} {b : β → ℝ}
    {K : ℕ} (T : List β) (h0 : ∀ c ∈ T, n c = none → I4OuterLogExpansion l (F c) 0)
    (h1 : ∀ c ∈ T, ∀ k, n c = some k → k < K ∧ I4OuterLogExpansion l (F c) (C (b c) * X ^ k)) :
    I4OuterLogExpansion l (fun x => (T.map (F · x)).sum)
      (cutPoly K fun k => (T.map fun c => if n c = some k then b c else 0).sum) := by
  induction T with
  | nil => simpa [cutPoly] using i4_outer_log_expansion_const l 0
  | cons c T ih =>
    have h2 := ih (fun c hc => h0 c (List.mem_cons_of_mem _ hc))
      fun c hc => h1 c (List.mem_cons_of_mem _ hc)
    have h3 : I4OuterLogExpansion l (F c) (cutPoly K fun k => if n c = some k then b c else 0) := by
      cases hn : n c with
      | none => simpa [cutPoly] using h0 c List.mem_cons_self hn
      | some k =>
        obtain ⟨hk, h⟩ := h1 c List.mem_cons_self k hn
        have : cutPoly K (fun j => if some k = some j then b c else 0) = C (b c) * X ^ k := by
          unfold cutPoly
          rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hk) fun j _ hj => by simp [hj.symm]]
          simp
        rwa [this]
    have := i4_outer_log_expansion_add h3 h2
    simp only [List.map_cons, List.sum_cons]
    convert this using 1
    simp [cutPoly, add_mul, Finset.sum_add_distrib]

theorem sum_filterMap_ite {β γ : Type*} (T : List β) (p : β → Prop) [DecidablePred p] (f : β → γ)
    (V : γ → ℝ) : ((T.filterMap fun c => if p c then some (f c) else none).map V).sum =
      (T.map fun c => if p c then V (f c) else 0).sum := by
  induction T with
  | nil => simp
  | cons c T ih => by_cases h : p c <;> simp [h, ih]

end QED.Polylog

end
