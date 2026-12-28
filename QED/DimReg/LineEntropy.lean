/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LineBoundGauss
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The determinant and the sum of the monomials of several bases

* `sum_prod_le_det`: the determinant of the loop block is at least **the sum** of the monomials of
  different bases;
* `prod_pow_cover_mul_le`: the weighted inequality between the means gives a better factor than the
  bound by single monomials: `∏ x ^ cover * W ^ W ≤ U ^ W * ∏ w ^ w` for the weights `w` with the
  sum `W`;
* `prod_rpow_le_mul_det`: the same bound with a number `C` that contains the factor.
-/

@[expose] public section

open Matrix Finset

namespace QED.DimReg.LineCone

variable {L N : ℕ}

/-- **The determinant is at least the sum** of the monomials of different bases. -/
theorem sum_prod_le_det (u : Fin N → Fin L → ℝ) {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i)
    {s : Finset (Fin L → Fin N)} (hs : ∀ b ∈ s, StrictMono b)
    (hb : ∀ b ∈ s, 1 ≤ (of fun k => u (b k)).det ^ 2) :
    ∑ b ∈ s, ∏ k, x (b k) ≤ (∑ i, x i • vecMulVec (u i) (u i)).det := by
  classical
  have hL : (0 : ℝ) < L.factorial := by exact_mod_cast L.factorial_pos
  rw [← mul_le_mul_iff_right₀ hL, factorial_mul_det]
  let t (q : Fin L → Fin N) : ℝ := (∏ k, x (q k)) * (of fun k => u (q k)).det ^ 2
  have h2 (b : Fin L → Fin N) (hbs : b ∈ s) (σ : Equiv.Perm (Fin L)) :
      ∏ k, x (b k) ≤ t (b ∘ σ) := by
    have h3 : (of fun k => u ((b ∘ σ) k)).det ^ 2 = (of fun k => u (b k)).det ^ 2 := by
      have h4 := det_permute σ (of fun k => u (b k))
      have h5 : (of fun k => u ((b ∘ σ) k)) = (of fun k => u (b k)).submatrix σ id := rfl
      rw [h5, h4, mul_pow, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]
      simp
    simp only [t]
    rw [h3, Function.comp_def, Equiv.prod_comp σ fun k => x (b k)]
    exact le_mul_of_one_le_right (prod_nonneg fun k _ => hx _) (hb b hbs)
  calc (L.factorial : ℝ) * ∑ b ∈ s, ∏ k, x (b k) =
        ∑ p ∈ s ×ˢ (univ : Finset (Equiv.Perm (Fin L))), ∏ k, x (p.1 k) := by
        rw [sum_product, mul_sum]
        refine sum_congr rfl fun b _ => ?_
        simp [Fintype.card_perm]
    _ ≤ ∑ p ∈ s ×ˢ (univ : Finset (Equiv.Perm (Fin L))), t (p.1 ∘ p.2) :=
        sum_le_sum fun p hp => h2 _ (mem_product.1 hp).1 _
    _ = ∑ q ∈ (s ×ˢ (univ : Finset (Equiv.Perm (Fin L)))).image fun p => p.1 ∘ p.2, t q := by
        refine (sum_image fun p hp p' hp' h => ?_).symm
        have h3 := hs _ (mem_product.1 hp).1
        have h4 := hs _ (mem_product.1 hp').1
        have h5 : p.1 = p'.1 := by
          refine (StrictMono.range_inj_of_wellFoundedLT h3 h4).1 ?_
          have h6 := congrArg Set.range h
          simpa only [EquivLike.range_comp] using h6
        refine Prod.ext h5 (Equiv.ext fun k => h3.injective ?_)
        have h6 := congrFun h k
        simp only [Function.comp_apply] at h6
        rw [h6, h5]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ =>
        mul_nonneg (prod_nonneg fun k _ => hx _) (sq_nonneg _)

theorem prod_pow_cover_eq (x : Fin N → ℝ) (l : List (ℕ × (Fin L → Fin N))) :
    ∏ i, x i ^ cover l i = (l.map fun e => (∏ k, x (e.2 k)) ^ e.1).prod := by
  induction l with
  | nil => simp [cover]
  | cons e l ih =>
    rw [List.map_cons, List.prod_cons, ← ih, prod_eq_prod_pow_cnt, ← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_add]
    simp [cover, mul_comm]

/-- **The weighted inequality between the means** for the monomials of different bases. -/
theorem prod_pow_cover_mul_le (u : Fin N → Fin L → ℝ) {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i)
    {l : List (ℕ × (Fin L → Fin N))} (hl : ∀ e ∈ l, 1 ≤ (of fun k => u (e.2 k)).det ^ 2)
    (hs : ∀ e ∈ l, StrictMono e.2) (hn : (l.map Prod.snd).Nodup)
    (h0 : 0 < (l.map Prod.fst).sum) :
    (∏ i, x i ^ cover l i) * ((l.map Prod.fst).sum : ℝ) ^ (l.map Prod.fst).sum ≤
      (∑ i, x i • vecMulVec (u i) (u i)).det ^ (l.map Prod.fst).sum *
        ((l.map fun e => e.1 ^ e.1).prod : ℕ) := by
  classical
  set W := (l.map Prod.fst).sum with hW
  have hW0 : (0 : ℝ) < W := by exact_mod_cast h0
  let w (i : Fin l.length) : ℝ := l[i].1
  let M (i : Fin l.length) : ℝ := ∏ k, x (l[i].2 k)
  have hM (i) : 0 ≤ M i := prod_nonneg fun k _ => hx _
  have hw (i) : 0 ≤ w i := Nat.cast_nonneg _
  have hsum : ∑ i, w i = W := by
    rw [hW, ← Fin.sum_univ_fun_getElem, Nat.cast_sum]
    rfl
  have h1 := Real.geom_mean_le_arith_mean_weighted univ (fun i => w i / W)
    (fun i => M i * W / w i) (fun i _ => div_nonneg (hw i) hW0.le)
    (by rw [← sum_div, hsum, div_self hW0.ne'])
    fun i _ => div_nonneg (mul_nonneg (hM i) hW0.le) (hw i)
  have h2 : ∑ i, w i / W * (M i * W / w i) ≤ (∑ i, x i • vecMulVec (u i) (u i)).det := by
    refine le_trans (sum_le_sum fun i _ => (?_ : _ ≤ M i)) ?_
    · by_cases h3 : w i = 0
      · rw [h3]
        simpa using hM i
      · refine le_of_eq ?_
        field_simp
    · refine le_trans (le_of_eq ?_) (sum_prod_le_det u hx (s := (l.map Prod.snd).toFinset)
        (fun b hb => ?_) fun b hb => ?_)
      · rw [List.sum_toFinset _ hn, List.map_map, ← Fin.sum_univ_fun_getElem]
        rfl
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hb)
        exact hs e he
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hb)
        exact hl e he
  have h3 : ∏ i, (M i * W / w i) ^ l[i].1 ≤ (∑ i, x i • vecMulVec (u i) (u i)).det ^ W := by
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (prod_nonneg fun i _ => Real.rpow_nonneg
      (div_nonneg (mul_nonneg (hM i) hW0.le) (hw i)) _) (h1.trans h2) W)
    rw [← prod_pow]
    refine prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (div_nonneg (mul_nonneg (hM i) hW0.le)
      (hw i)), div_mul_cancel₀ _ hW0.ne', Real.rpow_natCast]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _))
  have h4 : ((l.map fun e => e.1 ^ e.1).prod : ℕ) = ∏ i : Fin l.length, l[i].1 ^ l[i].1 := by
    rw [← Fin.prod_univ_fun_getElem]
    rfl
  have h5 : (W : ℝ) ^ W = ∏ i : Fin l.length, (W : ℝ) ^ l[i].1 := by
    rw [prod_pow_eq_pow_sum]
    congr 1
    rw [hW, ← Fin.sum_univ_fun_getElem]
    rfl
  have h6 : ∏ i, x i ^ cover l i = ∏ i : Fin l.length, M i ^ l[i].1 := by
    rw [prod_pow_cover_eq, ← Fin.prod_univ_fun_getElem]
    rfl
  rw [h4, h5, h6, Nat.cast_prod, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rcases Nat.eq_zero_or_pos l[i].1 with h7 | h7
  · rw [h7]
    simp
  · have h8 : (0 : ℝ) < w i := Nat.cast_pos.2 h7
    rw [Nat.cast_pow, ← mul_pow, ← mul_pow]
    congr 1
    change M i * W = M i * W / w i * w i
    field_simp

/-- The bound with a number `C` for the factor. -/
theorem prod_rpow_le_mul_det (u : Fin N → Fin L → ℝ) {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i)
    {l : List (ℕ × (Fin L → Fin N))} (hl : ∀ e ∈ l, 1 ≤ (of fun k => u (e.2 k)).det ^ 2)
    (hs : ∀ e ∈ l, StrictMono e.2) (hn : (l.map Prod.snd).Nodup)
    (h0 : 0 < (l.map Prod.fst).sum) {C : ℝ} (hC : 0 ≤ C)
    (h : ((l.map fun e => e.1 ^ e.1).prod : ℕ) ≤
      C ^ (l.map Prod.fst).sum * ((l.map Prod.fst).sum : ℝ) ^ (l.map Prod.fst).sum) :
    ∏ i, x i ^ ((cover l i : ℝ) / (l.map Prod.fst).sum) ≤
      C * (∑ i, x i • vecMulVec (u i) (u i)).det := by
  have h1 := prod_pow_cover_mul_le u hx hl hs hn h0
  set W := (l.map Prod.fst).sum with hW
  have hd : 0 ≤ (∑ i, x i • vecMulVec (u i) (u i)).det := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil l fun h => by simp [h] at hW; omega
    exact (prod_nonneg fun k _ => hx _).trans (prod_le_det u hx (hl e he))
  have hW0 : (0 : ℝ) < (W : ℝ) ^ W := by
    have : (0 : ℝ) < W := by exact_mod_cast h0
    positivity
  have h2 : ∏ i, x i ^ cover l i ≤ (C * (∑ i, x i • vecMulVec (u i) (u i)).det) ^ W := by
    refine le_of_mul_le_mul_right (h1.trans ?_) hW0
    rw [mul_pow, mul_right_comm, mul_comm (C ^ W * _)]
    exact mul_le_mul_of_nonneg_left h (pow_nonneg hd _)
  have h3 := Real.rpow_le_rpow (prod_nonneg fun i _ => pow_nonneg (hx i) _) h2
    (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) W))
  rw [Real.pow_rpow_inv_natCast (mul_nonneg hC hd) h0.ne'] at h3
  refine le_trans (le_of_eq ?_) h3
  rw [← Real.finsetProd_rpow _ _ fun i _ => pow_nonneg (hx i) _]
  refine prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i), div_eq_mul_inv]

end QED.DimReg.LineCone

end
