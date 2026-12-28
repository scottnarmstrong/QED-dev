/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LineBound
public import QED.DimReg.GaussNumerator
public import QED.DimReg.GaussCert.PowerBound
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-!
# Explicit bounds for the two polynomials of a set of lines

* `prod_rpow_le_det`: the determinant of the loop block is at least a weighted mean of the
  monomials of the bases, if the minors are at least `1` in absolute value;
* `shellExp`: the exponent of the lines on the mass shell;
* `sum_le_shellExp`: **its lower bound** by the parameters of the electrons and of the lines on
  routes for the external momentum around them.
-/

@[expose] public section

open Matrix Finset

namespace QED.DimReg.LineCone

variable {L N : ℕ}

/-! ### The determinant -/

theorem prod_eq_prod_pow_cnt (b : Fin L → Fin N) (x : Fin N → ℝ) :
    ∏ k, x (b k) = ∏ i, x i ^ cnt b {i} := by
  rw [← Finset.prod_fiberwise' univ b x]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_const]
  simp [cnt]

/-- The determinant is at least the monomial of a base. -/
theorem prod_le_det (u : Fin N → Fin L → ℝ) {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i)
    {b : Fin L → Fin N} (hb : 1 ≤ (of fun k => u (b k)).det ^ 2) :
    ∏ k, x (b k) ≤ (∑ i, x i • vecMulVec (u i) (u i)).det := by
  classical
  have h0 : Function.Injective b := fun i j hij => by
    by_contra h
    have h1 : (of fun k => u (b k)).det = 0 :=
      det_zero_of_row_eq h (by funext c; simp [hij])
    rw [h1] at hb
    norm_num at hb
  have hL : (0 : ℝ) < L.factorial := by exact_mod_cast L.factorial_pos
  rw [← mul_le_mul_iff_right₀ hL, factorial_mul_det]
  have h2 (s : Equiv.Perm (Fin L)) : ∏ k, x (b k) ≤
      (∏ k, x ((b ∘ s) k)) * (of fun k => u ((b ∘ s) k)).det ^ 2 := by
    have h3 : (of fun k => u ((b ∘ s) k)).det ^ 2 = (of fun k => u (b k)).det ^ 2 := by
      have h4 := det_permute s (of fun k => u (b k))
      have h5 : (of fun k => u ((b ∘ s) k)) = (of fun k => u (b k)).submatrix s id := rfl
      rw [h5, h4, mul_pow, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]
      simp
    rw [h3, Function.comp_def, Equiv.prod_comp s fun k => x (b k)]
    exact le_mul_of_one_le_right (prod_nonneg fun k _ => hx _) hb
  calc (L.factorial : ℝ) * ∏ k, x (b k) = ∑ _s : Equiv.Perm (Fin L), ∏ k, x (b k) := by
        simp [Fintype.card_perm]
    _ ≤ ∑ s : Equiv.Perm (Fin L), (∏ k, x ((b ∘ s) k)) * (of fun k => u ((b ∘ s) k)).det ^ 2 :=
        sum_le_sum fun s _ => h2 s
    _ = ∑ q ∈ univ.image fun s : Equiv.Perm (Fin L) => b ∘ s,
          (∏ k, x (q k)) * (of fun k => u (q k)).det ^ 2 := by
        refine (sum_image (f := fun q : Fin L → Fin N =>
          (∏ k, x (q k)) * (of fun k => u (q k)).det ^ 2) fun s _ s' _ h => ?_).symm
        ext k
        exact congrArg _ (h0 (congrFun h k))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ =>
        mul_nonneg (prod_nonneg fun k _ => hx _) (sq_nonneg _)

theorem prod_pow_cover_le (u : Fin N → Fin L → ℝ) {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i)
    {l : List (ℕ × (Fin L → Fin N))} (hl : ∀ e ∈ l, 1 ≤ (of fun k => u (e.2 k)).det ^ 2) :
    ∏ i, x i ^ cover l i ≤
      (∑ i, x i • vecMulVec (u i) (u i)).det ^ (l.map Prod.fst).sum := by
  induction l with
  | nil => simp [cover]
  | cons e l ih =>
    have h1 := ih fun e he => hl e (List.mem_cons_of_mem _ he)
    have h2 := prod_le_det u hx (hl e List.mem_cons_self)
    have h3 : 0 ≤ ∏ k, x (e.2 k) := prod_nonneg fun k _ => hx _
    have h4 : ∏ i, x i ^ cover (e :: l) i = (∏ k, x (e.2 k)) ^ e.1 * ∏ i, x i ^ cover l i := by
      rw [prod_eq_prod_pow_cnt, ← prod_pow, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [← pow_mul, ← pow_add]
      simp [cover, mul_comm]
    rw [h4, List.map_cons, List.sum_cons, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ h3 h2 _) h1
      (prod_nonneg fun i _ => pow_nonneg (hx i) _) (pow_nonneg (h3.trans h2) _)

/-- **The determinant is at least a weighted mean** of the monomials of bases. -/
theorem prod_rpow_le_det (u : Fin N → Fin L → ℝ) {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i)
    {l : List (ℕ × (Fin L → Fin N))} (hl : ∀ e ∈ l, 1 ≤ (of fun k => u (e.2 k)).det ^ 2)
    (h0 : 0 < (l.map Prod.fst).sum) :
    ∏ i, x i ^ ((cover l i : ℝ) / (l.map Prod.fst).sum) ≤
      (∑ i, x i • vecMulVec (u i) (u i)).det := by
  set W := (l.map Prod.fst).sum with hW
  have h1 := prod_pow_cover_le u hx hl
  rw [← hW] at h1
  have hd : 0 ≤ (∑ i, x i • vecMulVec (u i) (u i)).det := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil l fun h => by simp [h] at hW; omega
    exact (prod_nonneg fun k _ => hx _).trans (prod_le_det u hx (hl e he))
  have h2 := Real.rpow_le_rpow (prod_nonneg fun i _ => pow_nonneg (hx i) _) h1
    (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) W))
  rw [Real.pow_rpow_inv_natCast hd h0.ne'] at h2
  refine le_trans (le_of_eq ?_) h2
  rw [← Real.finsetProd_rpow _ _ fun i _ => pow_nonneg (hx i) _]
  refine prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i), div_eq_mul_inv]

/-! ### The exponent on the mass shell -/

/-- **The exponent of the lines on the mass shell**: the coefficient of the external square minus
its value after the integration over the loop momenta. -/
noncomputable def shellExp (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) : ℝ :=
  Q (Fin.last L) (Fin.last L) - schur Q

theorem shellExp_nonneg {Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} (h : (loopBlock Q).PosDef) :
    0 ≤ shellExp Q := by
  have h1 := h.inv.posSemidef.dotProduct_mulVec_nonneg fun i => Q i.castSucc (Fin.last L)
  rwa [shellExp, schur, sub_sub_cancel, ← star_trivial fun i : Fin L => Q i.castSucc (Fin.last L)]

theorem sq_dotProduct_le_shellExp {Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} (hQ : Q.IsSymm)
    (h : (loopBlock Q).PosDef) (y : Fin L → ℝ) :
    (y ⬝ᵥ fun i => Q i.castSucc (Fin.last L)) ^ 2 ≤ (y ⬝ᵥ loopBlock Q *ᵥ y) * shellExp Q := by
  have h1 := dotProduct_mulVec_sq_le h.inv.posSemidef
    (isSymm_loopBlock_inv hQ) (loopBlock Q *ᵥ y) fun i => Q i.castSucc (Fin.last L)
  have h2 (z : Fin L → ℝ) : (loopBlock Q *ᵥ y) ⬝ᵥ (loopBlock Q)⁻¹ *ᵥ z = y ⬝ᵥ z := by
    rw [dotProduct_mulVec_comm_of_isSymm (isSymm_loopBlock_inv hQ),
      mulVec_mulVec, nonsing_inv_mul _ h.det_pos.ne'.isUnit, one_mulVec, dotProduct_comm]
  rw [h2, h2] at h1
  rwa [shellExp, schur, sub_sub_cancel]

/-- **One route**: `y` gives all lines of `E` the value `0` or `1` and `S` is the sum of the
parameters of the other lines with the squares of their values. -/
theorem sum_le_shellExp_of_route {u : Fin N → Fin (L + 1) → ℝ} {x : Fin N → ℝ}
    (hx : ∀ i, 0 < x i) {Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ}
    (hQ : Q = ∑ i, x i • vecMulVec (u i) (u i)) (h : (loopBlock Q).PosDef) (y : Fin L → ℝ)
    {E G : Finset (Fin N)} (hE : ∀ i ∉ E, u i (Fin.last L) = 0)
    (h1 : ∀ i ∈ E, u i (Fin.last L) = 1) (hy : ∀ i ∈ E, u i ∘ Fin.castSucc ⬝ᵥ y = 0 ∨
      u i ∘ Fin.castSucc ⬝ᵥ y = 1) (hG : G ⊆ E)
    (hGy : ∀ i ∈ G, u i ∘ Fin.castSucc ⬝ᵥ y = 1) :
    ∑ e ∈ G, x e ^ 2 / (x e + ∑ j ∈ Eᶜ, (u j ∘ Fin.castSucc ⬝ᵥ y) ^ 2 * x j) ≤ shellExp Q := by
  set S := ∑ j ∈ Eᶜ, (u j ∘ Fin.castSucc ⬝ᵥ y) ^ 2 * x j with hS
  have hS0 : 0 ≤ S := sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hx j).le
  set A := ∑ e ∈ E, x e * (u e ∘ Fin.castSucc ⬝ᵥ y) with hA
  have hsymm : Q.IsSymm := by
    rw [hQ, IsSymm, transpose_sum]
    exact sum_congr rfl fun i _ => by rw [transpose_smul, transpose_vecMulVec]
  have h2 : y ⬝ᵥ (fun i => Q i.castSucc (Fin.last L)) = A := by
    simp only [hQ, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, dotProduct,
      mul_sum]
    rw [sum_comm, ← sum_subset (subset_univ E) fun i _ hi => ?_]
    · refine sum_congr rfl fun i hi => ?_
      rw [h1 i hi, dotProduct, mul_sum]
      exact sum_congr rfl fun j _ => by simp only [Function.comp_apply]; ring
    · simp [hE i hi]
  have h3 : y ⬝ᵥ loopBlock Q *ᵥ y = A + S := by
    have h4 : y ⬝ᵥ loopBlock Q *ᵥ y = ∑ i, x i * (u i ∘ Fin.castSucc ⬝ᵥ y) ^ 2 := by
      simp only [hQ, loopBlock, mulVec, dotProduct, submatrix_apply, Matrix.sum_apply,
        Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, sum_mul, mul_sum, sq,
        Function.comp_apply]
      rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
    rw [h4, ← sum_add_sum_compl E]
    refine congrArg₂ _ (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i _ => mul_comm _ _)
    rcases hy i hi with h5 | h5 <;> simp [h5]
  have h4 := sq_dotProduct_le_shellExp hsymm h y
  rw [h2, h3] at h4
  have h5 : ∑ e ∈ G, x e ≤ A := by
    refine (sum_le_sum fun e he => ?_).trans (sum_le_sum_of_subset_of_nonneg hG fun e he _ => ?_)
    · rw [hGy e he, mul_one]
    · rcases hy e he with h5 | h5 <;> simp [h5, (hx e).le]
  have h6 (e : Fin N) (he : e ∈ G) : x e ≤ A :=
    (single_le_sum (fun i _ => (hx i).le) he).trans h5
  rcases G.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · rw [sum_empty]
    exact shellExp_nonneg h
  have hA0 : 0 < A := (hx e₀).trans_le (h6 e₀ he₀)
  calc _ ≤ ∑ e ∈ G, x e * (A / (A + S)) := by
        refine sum_le_sum fun e he => ?_
        have h7 := hx e
        rw [sq, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ h7.le
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right (h6 e he) hS0]
    _ ≤ A * (A / (A + S)) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right h5 (by positivity)
    _ ≤ _ := by
        rw [← mul_div_assoc, ← sq, div_le_iff₀ (by positivity), mul_comm (shellExp Q)]
        exact h4

/-- **Several routes**: each electron `e` has a route `y e`, and there are at most `m` different
routes. -/
theorem sum_le_shellExp {u : Fin N → Fin (L + 1) → ℝ} {x : Fin N → ℝ} (hx : ∀ i, 0 < x i)
    {Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} (hQ : Q = ∑ i, x i • vecMulVec (u i) (u i))
    (h : (loopBlock Q).PosDef) {E : Finset (Fin N)} (hE : ∀ i ∉ E, u i (Fin.last L) = 0)
    (h1 : ∀ i ∈ E, u i (Fin.last L) = 1) {y : Fin N → Fin L → ℝ}
    (hy : ∀ e ∈ E, ∀ i ∈ E, u i ∘ Fin.castSucc ⬝ᵥ y e = 0 ∨ u i ∘ Fin.castSucc ⬝ᵥ y e = 1)
    (hy1 : ∀ e ∈ E, u e ∘ Fin.castSucc ⬝ᵥ y e = 1) {m : ℕ} (hm : (E.image y).card ≤ m) :
    ∑ e ∈ E, x e ^ 2 / (x e + ∑ j ∈ Eᶜ, (u j ∘ Fin.castSucc ⬝ᵥ y e) ^ 2 * x j) ≤
      m * shellExp Q := by
  rw [← sum_fiberwise_of_maps_to (t := E.image y) (g := y) fun e he => mem_image_of_mem _ he]
  have h2 (z : Fin L → ℝ) (hz : z ∈ E.image y) : ∑ e ∈ E with y e = z,
      x e ^ 2 / (x e + ∑ j ∈ Eᶜ, (u j ∘ Fin.castSucc ⬝ᵥ y e) ^ 2 * x j) ≤ shellExp Q := by
    obtain ⟨e₀, he₀, rfl⟩ := mem_image.1 hz
    refine (sum_congr rfl fun e he => ?_).trans_le (sum_le_shellExp_of_route hx hQ h (y e₀) hE h1
      (hy e₀ he₀) (filter_subset (fun e => y e = y e₀) E) fun e he => ?_)
    · rw [(mem_filter.1 he).2]
    · obtain ⟨h3, h4⟩ := mem_filter.1 he
      rw [← h4]
      exact hy1 e h3
  refine (sum_le_card_nsmul _ _ _ h2).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (shellExp_nonneg h)

/-! ### The integral over one region -/

open MeasureTheory LineBound
open scoped ENNReal

/-- The exponents of the variables after the bound for the determinant. -/
noncomputable def expo (ν : Fin N → ℝ) (D : ℝ) (l : List (ℕ × (Fin L → Fin N))) (κ : Fin N → ℝ)
    (i : Fin N) : ℝ := ν i - D * ((cover l i : ℝ) / (l.map Prod.fst).sum) + κ i

/-- The factor of an electron without its route. -/
noncomputable def elA (c : ℝ) (a : Fin N → ℝ) (e : Fin N) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 / c) ^ a e * Real.Gamma (a e))

/-- The factor of an electron with its route; `C e` is the sum of the coefficients. -/
noncomputable def elB (c : ℝ) (a C : Fin N → ℝ) (e : Fin N) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 / c) ^ (a e / 2) * (Real.Gamma (a e / 2) / 2)) *
    ENNReal.ofReal (C e ^ (a e / 2))

theorem loopBlock_sum (u : Fin N → Fin (L + 1) → ℝ) (x : Fin N → ℝ) :
    loopBlock (∑ i, x i • vecMulVec (u i) (u i)) =
      ∑ i, x i • vecMulVec (loopVec (u i)) (loopVec (u i)) := by
  refine Matrix.ext fun a c => ?_
  simp [loopBlock, Matrix.sum_apply, vecMulVec_apply, loopVec]

theorem posDef_of_bases {u : Fin N → Fin (L + 1) → ℝ} {x : Fin N → ℝ} (hx : ∀ i, 0 < x i)
    {l : List (ℕ × (Fin L → Fin N))}
    (hl : ∀ e ∈ l, 1 ≤ (of fun k => loopVec (u (e.2 k))).det ^ 2)
    (hl0 : 0 < (l.map Prod.fst).sum) :
    (loopBlock (∑ i, x i • vecMulVec (u i) (u i))).PosDef := by
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil l fun h => by simp [h] at hl0
  have h1 := prod_le_det (fun i => loopVec (u i)) (fun i => (hx i).le) (hl e he)
  have h2 : 0 < ∏ k, x (e.2 k) := prod_pos fun k _ => hx _
  rw [loopBlock_sum]
  refine Matrix.PosSemidef.posDef_iff_det_ne_zero ?_ |>.2 (h2.trans_le h1).ne'
  refine posSemidef_sum _ fun i _ => ?_
  have h3 := posSemidef_vecMulVec_self_star (loopVec (u i))
  rw [star_trivial] at h3
  exact h3.smul (hx i).le

/-- **The integral over one region.** The lines of `E` are electrons with the routes `y`; the other
lines have the constants `τ i`. The number `C` is a factor in the bound of the determinant by the
bases of `l`, for example `1`. On the region `R` the powers `κ` give a product that is at least
`1`, and the sums of the routes are at most those over the lists `K e` with the coefficients
`c e j`. -/
theorem lintegral_region_le {u : Fin N → Fin (L + 1) → ℝ} {E : Finset (Fin N)}
    (hE : ∀ i ∉ E, u i (Fin.last L) = 0) (h1 : ∀ i ∈ E, u i (Fin.last L) = 1)
    {y : Fin N → Fin L → ℝ}
    (hy : ∀ e ∈ E, ∀ i ∈ E, u i ∘ Fin.castSucc ⬝ᵥ y e = 0 ∨ u i ∘ Fin.castSucc ⬝ᵥ y e = 1)
    (hy1 : ∀ e ∈ E, u e ∘ Fin.castSucc ⬝ᵥ y e = 1) {m : ℕ} (hm : (E.image y).card ≤ m)
    (hm0 : 0 < m) {l : List (ℕ × (Fin L → Fin N))}
    (hl : ∀ e ∈ l, 1 ≤ (of fun k => loopVec (u (e.2 k))).det ^ 2)
    (hl0 : 0 < (l.map Prod.fst).sum) {C : ℝ} (hC : 0 < C) (hCl : ∀ x : Fin N → ℝ, (∀ i, 0 ≤ x i) →
      ∏ i, x i ^ ((cover l i : ℝ) / (l.map Prod.fst).sum) ≤
        C * (∑ i, x i • vecMulVec (loopVec (u i)) (loopVec (u i))).det)
    {ν κ τ : Fin N → ℝ} {D c₀ : ℝ} (hD : 0 ≤ D) (hc₀ : 0 < c₀)
    {R : Set (Fin N → ℝ)} (hR : ∀ x ∈ R, ∀ i, 0 < x i) (hκ : ∀ x ∈ R, 1 ≤ ∏ i, x i ^ κ i)
    {w : Fin N → ℝ → ℝ≥0∞} (hw : ∀ i, Measurable (w i))
    (hwR : ∀ x ∈ R, ∀ i ∉ E, ENNReal.ofReal (Real.exp (-(τ i * x i))) ≤ w i (x i))
    {K : Fin N → List (Fin N)} (hK : ∀ e, ∀ j ∈ K e, j ∉ E) {c : Fin N → Fin N → ℝ}
    (hc : ∀ e j, 0 ≤ c e j) (hcR : ∀ x ∈ R, ∀ e ∈ E,
      ∑ j ∈ Eᶜ, (u j ∘ Fin.castSucc ⬝ᵥ y e) ^ 2 * x j ≤ ((K e).map fun j => c e j * x j).sum)
    (ha : ∀ e ∈ E, 0 < expo ν D l κ e) {lE : List (Fin N)} (hn : lE.Nodup)
    (hlE : ∀ e, e ∈ lE ↔ e ∈ E) :
    ∫⁻ x, R.indicator (fun x => ENNReal.ofReal ((∏ i, x i ^ (ν i - 1)) *
      (loopBlock (∑ i, x i • vecMulVec (u i) (u i))).det ^ (-D) *
        Real.exp (-(∑ i ∈ Eᶜ, τ i * x i + c₀ * shellExp (∑ i, x i • vecMulVec (u i) (u i)))))) x ≤
      ENNReal.ofReal (C ^ D) * total (one w) Eᶜ (elA (c₀ / m) (expo ν D l κ))
        (elB (c₀ / m) (expo ν D l κ) fun e => ((K e).map (c e)).sum) (fun e => expo ν D l κ e / 2) K
          lE (expo ν D l κ) := by
  classical
  have hCD : 0 ≤ C ^ D := Real.rpow_nonneg hC.le _
  set a := expo ν D l κ with haDef
  have hc' : 0 < c₀ / m := by positivity
  let S : Fin N → (Fin N → ℝ) → ℝ := fun e x => ((K e).map fun j => c e j * x j).sum
  have hSm (e : Fin N) : Measurable (S e) := by
    simp only [S]
    induction K e with
    | nil => simp
    | cons j K ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Measurable.add (by fun_prop) ih
  let g : Fin N → (Fin N → ℝ) → ℝ≥0∞ := fun e x => if e ∈ E then (Set.Ioi 0).indicator (fun r =>
    ENNReal.ofReal (r ^ (a e - 1) * Real.exp (-(c₀ / m * (r ^ 2 / (r + S e x)))))) (x e) else 1
  have hgm (e : Fin N) : Measurable (g e) := by
    by_cases he : e ∈ E
    · simp only [g, he, ite_true, Set.indicator_apply]
      refine Measurable.ite (measurableSet_Ioi.preimage (measurable_pi_apply e)) ?_
        measurable_const
      have := hSm e
      fun_prop
    · simp only [g, he, ite_false]
      exact measurable_const
  have hSu (e e' : Fin N) (he' : e' ∈ E) (x : Fin N → ℝ) (r : ℝ) :
      S e (Function.update x e' r) = S e x := by
    refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
    rw [Function.update_of_ne fun h : j = e' => hK e j hj (h ▸ he')]
  refine le_trans (lintegral_mono fun x => ?_) ((lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top).trans_le (mul_le_mul_right (lintegral_le_total (g := g) hw hgm
    (fun e j hj => mem_compl.2 (hK e j hj)) (fun e e' hee he' x r => ?_)
      (fun e he x hx => ?_) lE hn (fun e he => by simpa using (hlE e).1 he) a) _))
  · by_cases hx : x ∈ R
    · rw [Set.indicator_of_mem hx]
      have hx0 := hR x hx
      have hQp := posDef_of_bases hx0 hl hl0
      have h2 := hCl x fun i => (hx0 i).le
      have h3 := sum_le_shellExp hx0 rfl hQp hE h1 hy hy1 hm
      rw [← loopBlock_sum] at h2
      set U := (loopBlock (∑ i, x i • vecMulVec (u i) (u i))).det
      set Z := shellExp (∑ i, x i • vecMulVec (u i) (u i))
      have hU0 : 0 < U := hQp.det_pos
      have hU : U ^ (-D) ≤
          C ^ D * ∏ i, x i ^ (-(D * ((cover l i : ℝ) / (l.map Prod.fst).sum))) := by
        have h4 : 0 < ∏ i, x i ^ ((cover l i : ℝ) / (l.map Prod.fst).sum) :=
          prod_pos fun i _ => Real.rpow_pos_of_pos (hx0 i) _
        have h13 : U ^ (-D) = C ^ D * (C * U) ^ (-D) := by
          rw [Real.mul_rpow hC.le hU0.le, ← mul_assoc, ← Real.rpow_add hC, add_neg_cancel,
            Real.rpow_zero, one_mul]
        rw [h13]
        refine mul_le_mul_of_nonneg_left ?_ hCD
        refine (Real.rpow_le_rpow_of_nonpos h4 h2 (by linarith)).trans_eq ?_
        rw [← Real.finsetProd_rpow _ _ fun i _ => (Real.rpow_pos_of_pos (hx0 i) _).le]
        refine prod_congr rfl fun i _ => ?_
        rw [← Real.rpow_mul (hx0 i).le]
        congr 1
        ring
      have hP : (∏ i, x i ^ (ν i - 1)) * U ^ (-D) ≤ C ^ D * ∏ i, x i ^ (a i - 1) := by
        have h5 : ∏ i, x i ^ (a i - 1) = (∏ i, x i ^ (ν i - 1)) *
            (∏ i, x i ^ (-(D * ((cover l i : ℝ) / (l.map Prod.fst).sum)))) * ∏ i, x i ^ κ i := by
          rw [← prod_mul_distrib, ← prod_mul_distrib]
          refine prod_congr rfl fun i _ => ?_
          rw [← Real.rpow_add (hx0 i), ← Real.rpow_add (hx0 i), haDef, expo]
          congr 1
          ring
        rw [h5]
        have h6 : 0 ≤ ∏ i, x i ^ (ν i - 1) := prod_nonneg fun i _ => Real.rpow_nonneg (hx0 i).le _
        refine (mul_le_mul_of_nonneg_left hU h6).trans ?_
        rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ?_ (hκ x hx)) hCD
        exact mul_nonneg h6 (prod_nonneg fun i _ => Real.rpow_nonneg (hx0 i).le _)
      have hZ : ∑ e ∈ E, c₀ / m * (x e ^ 2 / (x e + S e x)) ≤ c₀ * Z := by
        have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
        rw [← mul_sum, div_mul_eq_mul_div, div_le_iff₀ hm', mul_assoc, mul_comm Z]
        refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun e he => ?_) h3) hc₀.le
        have h7 := hx0 e
        have h8 : 0 ≤ ∑ j ∈ Eᶜ, (u j ∘ Fin.castSucc ⬝ᵥ y e) ^ 2 * x j :=
          sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hx0 j).le
        have h9 := hcR x hx e he
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have h10 : ∏ i, lineFac w Eᶜ lE a i (x i) =
          ∏ i ∈ Eᶜ, ENNReal.ofReal (x i ^ (a i - 1)) * w i (x i) := by
        rw [← prod_subset (subset_univ Eᶜ) fun i _ hi => ?_]
        · refine prod_congr rfl fun i hi => ?_
          rw [lineFac, ite_eq_left hi, pw, Set.indicator_of_mem (Set.mem_Ioi.2 (hx0 i))]
        · rw [lineFac, ite_eq_right hi, ite_eq_left ((hlE i).2 (by simpa using hi))]
          rfl
      have h11 : (lE.map fun e => g e x).prod = ∏ e ∈ E, ENNReal.ofReal
          (x e ^ (a e - 1) * Real.exp (-(c₀ / m * (x e ^ 2 / (x e + S e x))))) := by
        rw [← show lE.toFinset = E from Finset.ext fun e => by simp [hlE e],
          List.prod_toFinset _ hn]
        refine congrArg List.prod (List.map_congr_left fun e he => ?_)
        have he := (hlE e).1 he
        simp only [g, he, ite_true]
        rw [Set.indicator_of_mem (Set.mem_Ioi.2 (hx0 e))]
      rw [h10, h11]
      have h12 (i : Fin N) : 0 ≤ x i ^ (a i - 1) := Real.rpow_nonneg (hx0 i).le _
      calc _ ≤ ENNReal.ofReal (C ^ D * ((∏ i ∈ Eᶜ, x i ^ (a i - 1) * Real.exp (-(τ i * x i))) *
            ∏ e ∈ E, x e ^ (a e - 1) * Real.exp (-(c₀ / m * (x e ^ 2 / (x e + S e x)))))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [prod_mul_distrib, prod_mul_distrib, mul_mul_mul_comm, mul_comm (∏ i ∈ Eᶜ, _),
              prod_mul_prod_compl, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← mul_assoc]
            refine mul_le_mul hP (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
              (mul_nonneg hCD (prod_nonneg fun i _ => h12 i))
            rw [sum_neg_distrib, sum_neg_distrib, ← neg_add, neg_le_neg_iff]
            exact add_le_add_right hZ _
        _ = ENNReal.ofReal (C ^ D) * ((∏ i ∈ Eᶜ, ENNReal.ofReal
              (x i ^ (a i - 1) * Real.exp (-(τ i * x i)))) * ∏ e ∈ E, ENNReal.ofReal
                (x e ^ (a e - 1) * Real.exp (-(c₀ / m * (x e ^ 2 / (x e + S e x)))))) := by
            rw [ENNReal.ofReal_mul hCD,
              ENNReal.ofReal_mul (prod_nonneg fun i _ => mul_nonneg (h12 i) (Real.exp_pos _).le),
              ENNReal.ofReal_prod_of_nonneg fun i _ => mul_nonneg (h12 i) (Real.exp_pos _).le,
              ENNReal.ofReal_prod_of_nonneg fun i _ => mul_nonneg (h12 i) (Real.exp_pos _).le]
        _ ≤ _ := by
            refine mul_le_mul_right (mul_le_mul_left (prod_le_prod fun i hi => ?_) _) _
            rw [ENNReal.ofReal_mul (h12 i)]
            exact mul_le_mul_right (hwR x hx i (mem_compl.1 hi)) _
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  · have he' : e' ∈ E := by simpa using he'
    simp only [g, hSu e e' he', Function.update_of_ne hee]
  · have he : e ∈ E := by simpa using he
    have hx' (j : Fin N) (hj : j ∈ K e) : 0 < x j := hx j (mem_compl.2 (hK e j hj))
    have hS0 : 0 ≤ S e x := List.sum_nonneg fun z hz => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
      exact mul_nonneg (hc e j) (hx' j hj).le
    simp only [g, he, ite_true, hSu e e he, Function.update_self]
    refine (lintegral_shell_le (ha e he) hc' hS0).trans (add_le_add_right ?_ _)
    rw [elB, mul_assoc]
    refine mul_le_mul_right ?_ _
    have h2 := rpow_sum_le (K := K e) (c e) x (fun j _ => hc e j) (fun j hj => (hx' j hj).le)
      (half_pos (ha e he))
    refine (ENNReal.ofReal_le_ofReal h2).trans ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (List.sum_nonneg fun z hz => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
      exact hc e j) _)]
    refine mul_le_mul_right ?_ _
    have h3 (K' : List (Fin N)) : ENNReal.ofReal (K'.map fun j => x j ^ (a e / 2)).sum ≤
        (K'.map fun j => ENNReal.ofReal (x j ^ (a e / 2))).sum := by
      induction K' with
      | nil => simp
      | cons j K' ih =>
        simp only [List.map_cons, List.sum_cons]
        exact ENNReal.ofReal_add_le.trans (add_le_add_right ih _)
    exact h3 _

end QED.DimReg.LineCone

end
