/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# The exponents of the two polynomials of a set of lines

A set of lines is given by vectors `u i` in the space of the loop momenta. A *base* is a tuple of
`L` lines whose vectors have a determinant that is not zero. The exponents of the first polynomial
are the bases. The exponents of the second polynomial are a set `Phi` of tuples of `L + 1` lines.
There are three kinds of lines: heavy ones (`Hv`), electrons on the mass shell (`El`), and the
rest, the photons. `Kinds` lists what is needed about `Phi`.

The main result `Kinds.exists_le` describes the convex hull of all these exponents by inequalities:

* the sum of all variables is at most `L + 1`;
* the sum over a set `S` of lines is at least the least number of lines of `S` in a base;
* twice the sum over a set `A` of photons plus the sum over a set `E` of electrons is at most twice
  the greatest number of lines of `A ∪ E` in a base.

The proof takes a base of least weight for a given linear form and adds the inequalities for the
sets on which the form is above or below a level.
-/

@[expose] public section

open Matrix Finset

namespace QED.DimReg.LineCone

variable {L N : ℕ} (u : Fin N → Fin L → ℝ)

/-- The vectors of the lines `b` are a base. -/
def IsBase (b : Fin L → Fin N) : Prop := (of fun k => u (b k)).det ≠ 0

/-- The number of entries of a tuple in a set. -/
def cnt {M : ℕ} (q : Fin M → Fin N) (S : Finset (Fin N)) : ℕ := (univ.filter fun k => q k ∈ S).card

/-- **The conditions on the exponents of the second polynomial.** -/
structure Kinds (Hv El : Fin N → Prop) (Phi : (Fin (L + 1) → Fin N) → Prop) : Prop where
  disj : ∀ i, Hv i → ¬ El i
  heavy : ∀ b, IsBase u b → ∀ h, Hv h → Phi (Fin.cons h b)
  shell : ∀ b, IsBase u b → ∀ k, El (b k) → Phi (Fin.cons (b k) b)
  only : ∀ q, Phi q → ∃ j, IsBase u (q ∘ j.succAbove) ∧ (Hv (q j) ∨ El (q j) ∧
    ∃ j', j' ≠ j ∧ IsBase u (q ∘ j'.succAbove) ∧ El (q j'))

variable {u} {b : Fin L → Fin N}

/-! ### Bases -/

theorem IsBase.exists_coeff (hb : IsBase u b) (i : Fin N) : ∃ a : Fin L → ℝ,
    u i = ∑ k, a k • u (b k) ∧ ∀ k, a k ≠ 0 → IsBase u (Function.update b k i) := by
  let M : Matrix (Fin L) (Fin L) ℝ := of fun k => u (b k)
  have hM : IsUnit M.det := isUnit_iff_ne_zero.2 hb
  refine ⟨u i ᵥ* M⁻¹, ?_, fun k hk => ?_⟩
  · have h1 : (u i ᵥ* M⁻¹) ᵥ* M = u i := by
      rw [vecMul_vecMul, nonsing_inv_mul _ hM, vecMul_one]
    rw [← h1]
    conv_lhs => rw [vecMul_eq_sum]
    rw [h1]
    rfl
  · have h1 : (u i ᵥ* M⁻¹) ᵥ* M = u i := by
      rw [vecMul_vecMul, nonsing_inv_mul _ hM, vecMul_one]
    have h2 := det_updateRow_sum M k (u i ᵥ* M⁻¹)
    rw [← vecMul_eq_sum, h1] at h2
    have h3 : (of fun l => u (Function.update b k i l)) = M.updateRow k (u i) := by
      ext l c
      by_cases hl : l = k
      · subst hl; simp
      · simp [hl, M]
    rw [IsBase, h3, h2]
    exact mul_ne_zero hk hb

/-- Lines in the span of `K` vectors of a base: every base has at most `K` of them. -/
theorem IsBase.cnt_le {b' : Fin L → Fin N} (hb' : IsBase u b') {D : Finset (Fin N)}
    {K : Finset (Fin L)}
    (h : ∀ i ∈ D, u i ∈ Submodule.span ℝ ((fun k => u (b k)) '' (K : Set (Fin L)))) :
    cnt b' D ≤ K.card := by
  classical
  have h1 : LinearIndependent ℝ fun k => u (b' k) :=
    linearIndependent_rows_of_det_ne_zero (A := of fun k => u (b' k)) hb'
  have h2 := h1.comp (fun k : {k // k ∈ univ.filter fun k => b' k ∈ D} => k.1)
    Subtype.val_injective
  have h3 := finrank_span_eq_card h2
  rw [Fintype.card_coe] at h3
  rw [cnt, ← h3]
  have h4 : Submodule.span ℝ (Set.range ((fun k => u (b' k)) ∘
      fun k : {k // k ∈ univ.filter fun k => b' k ∈ D} => k.1)) ≤
        Submodule.span ℝ ((fun k => u (b k)) '' (K : Set (Fin L))) := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨k, hk⟩, rfl⟩
    exact h _ (mem_filter.1 hk).2
  refine (Submodule.finrank_mono h4).trans ?_
  rw [← coe_image]
  exact (finrank_span_finset_le_card _).trans card_image_le

theorem mem_span_of_coeff {i : Fin N} {a : Fin L → ℝ} (h : u i = ∑ k, a k • u (b k))
    {K : Finset (Fin L)} (hK : ∀ k, a k ≠ 0 → k ∈ K) :
    u i ∈ Submodule.span ℝ ((fun k => u (b k)) '' (K : Set (Fin L))) := by
  rw [h]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : a k = 0
  · rw [hk, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hK k hk, rfl⟩)

theorem sum_update (c : Fin N → ℝ) (b : Fin L → Fin N) (k : Fin L) (i : Fin N) :
    ∑ l, c (Function.update b k i l) = ∑ l, c (b l) - c (b k) + c i := by
  classical
  rw [← add_sum_erase _ _ (mem_univ k), ← add_sum_erase _ (fun l => c (b l)) (mem_univ k),
    Function.update_self, sum_congr rfl fun l hl => by
      rw [Function.update_of_ne (ne_of_mem_erase hl)]]
  ring

/-! ### Level sets -/

private theorem integral_level (a v : ℝ) :
    MeasureTheory.IntegrableOn (fun t : ℝ => if t ≤ v then a else 0) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (if t ≤ v then a else 0) = a * max v 0 := by
  have h1 : (fun t : ℝ => if t ≤ v then a else 0) = (Set.Iic v).indicator fun _ => a := by
    funext t
    simp [Set.indicator_apply]
  rw [h1]
  constructor
  · rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioi,
      Set.indicator_indicator, MeasureTheory.integrable_indicator_iff
        (measurableSet_Ioi.inter measurableSet_Iic), Set.Ioi_inter_Iic]
    exact MeasureTheory.integrableOn_const (by simp)
  · rw [MeasureTheory.setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      MeasureTheory.setIntegral_const, Real.volume_real_Ioc, sub_zero, smul_eq_mul, mul_comm]

/-- An inequality for all level sets of a function gives one for its positive part. -/
private theorem sum_level {J : Type*} [Fintype J] (a v : J → ℝ)
    (h : ∀ t : ℝ, 0 < t → 0 ≤ ∑ j, if t ≤ v j then a j else 0) : 0 ≤ ∑ j, a j * max (v j) 0 := by
  have h1 : ∑ j, a j * max (v j) 0 =
      ∫ t in Set.Ioi (0 : ℝ), ∑ j, if t ≤ v j then a j else 0 := by
    rw [MeasureTheory.integral_finsetSum _ fun j _ => (integral_level (a j) (v j)).1]
    exact sum_congr rfl fun j _ => (integral_level (a j) (v j)).2.symm
  rw [h1]
  exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi h

/-- The same for two functions. -/
theorem sum_level₂ {J J' : Type*} [Fintype J] [Fintype J'] (a v : J → ℝ) (a' v' : J' → ℝ)
    (h : ∀ t : ℝ, 0 < t →
      0 ≤ (∑ j, if t ≤ v j then a j else 0) + ∑ j, if t ≤ v' j then a' j else 0) :
    0 ≤ ∑ j, a j * max (v j) 0 + ∑ j, a' j * max (v' j) 0 := by
  have h1 := sum_level (J := J ⊕ J') (Sum.elim a a') (Sum.elim v v') fun t ht => by
    rw [Fintype.sum_sum_type]
    exact h t ht
  rwa [Fintype.sum_sum_type] at h1

/-! ### The inequalities -/

/-- **The inequalities** for a point `y`. -/
structure Bounds (u : Fin N → Fin L → ℝ) (Hv El : Fin N → Prop) (y : Fin N → ℝ) : Prop where
  total : ∑ i, y i ≤ L + 1
  lower : ∀ (S : Finset (Fin N)) (m : ℕ), (∀ b, IsBase u b → m ≤ cnt b S) → (m : ℝ) ≤ ∑ i ∈ S, y i
  upper : ∀ (A E : Finset (Fin N)) (m : ℕ), (∀ i ∈ A, ¬ Hv i ∧ ¬ El i) → (∀ i ∈ E, El i) →
    (∀ b, IsBase u b → cnt b (A ∪ E) ≤ m) → 2 * ∑ i ∈ A, y i + ∑ i ∈ E, y i ≤ 2 * m

variable {Hv El : Fin N → Prop} {Phi : (Fin (L + 1) → Fin N) → Prop} {y : Fin N → ℝ}

/-- The inequality for a linear form whose least value is taken at a base. -/
theorem Kinds.sum_le (hK : Kinds u Hv El Phi) (hy : Bounds u Hv El y) {c : Fin N → ℝ}
    (hb : IsBase u b) (hmin : ∀ b', IsBase u b' → ∑ k, c (b k) ≤ ∑ k, c (b' k))
    (hPhi : ∀ q, Phi q → ∑ k, c (b k) ≤ ∑ k, c (q k)) :
    ∑ k, c (b k) ≤ ∑ i, c i * y i := by
  classical
  have hcons (i : Fin N) (h : Phi (Fin.cons i b)) : 0 ≤ c i := by
    have := hPhi _ h
    rw [Fin.sum_univ_succ] at this
    simp only [Fin.cons_zero, Fin.cons_succ] at this
    linarith
  have hHv (h : Fin N) (hh : Hv h) : 0 ≤ c h := hcons h (hK.heavy b hb h hh)
  have hElb (k : Fin L) (hk : El (b k)) : 0 ≤ c (b k) := hcons _ (hK.shell b hb k hk)
  -- the greedy property
  have hG (i : Fin N) (K : Finset (Fin L)) (h : ∀ k, c (b k) ≤ c i → k ∈ K) :
      u i ∈ Submodule.span ℝ ((fun k => u (b k)) '' (K : Set (Fin L))) := by
    obtain ⟨a, ha, h1⟩ := hb.exists_coeff i
    refine mem_span_of_coeff ha fun k hk => h k ?_
    have h2 := hmin _ (h1 k hk)
    rw [sum_update] at h2
    linarith
  have hG' (e : Fin N) (he : El e) (K : Finset (Fin L)) (h : ∀ k, c (b k) ≤ 2 * c e → k ∈ K) :
      u e ∈ Submodule.span ℝ ((fun k => u (b k)) '' (K : Set (Fin L))) := by
    obtain ⟨a, ha, h1⟩ := hb.exists_coeff e
    refine mem_span_of_coeff ha fun k hk => h k ?_
    have h2 := hPhi _ (hK.shell _ (h1 k hk) k (by rwa [Function.update_self]))
    rw [Fin.sum_univ_succ] at h2
    simp only [Fin.cons_zero, Fin.cons_succ, Function.update_self] at h2
    rw [sum_update] at h2
    linarith
  -- positive part
  have h1 := sum_level₂ y c (fun _ : Fin L => -1) (fun k => c (b k)) fun t ht => by
      rw [← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul, mul_neg_one, ← sub_eq_add_neg,
        sub_nonneg]
      refine hy.lower _ _ fun b' hb' => ?_
      have h2 := hb'.cnt_le (b := b) (D := univ.filter fun i => ¬ t ≤ c i)
        (K := univ.filter fun k => ¬ t ≤ c (b k)) fun i hi => hG i _ fun k hk => by
          simp only [mem_filter, mem_univ, true_and, not_le] at hi ⊢
          exact hk.trans_lt hi
      have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin L)))
        fun k => t ≤ c (b k)
      have h4 := card_filter_add_card_filter_not (s := (univ : Finset (Fin L)))
        fun k => t ≤ c (b' k)
      simp only [cnt, mem_filter, mem_univ, true_and] at h2 ⊢
      omega
  -- negative part
  have h2 := sum_level₂ (fun i => -((if El i then 1 else if Hv i then 0 else 2) * y i))
    (fun i => if El i then -(2 * c i) else -c i) (fun _ : Fin L => 2)
    (fun k => -c (b k)) fun t ht => by
      let A := univ.filter fun i => (¬ Hv i ∧ ¬ El i) ∧ t ≤ -c i
      let E := univ.filter fun i => El i ∧ t ≤ -(2 * c i)
      have h3 := hy.upper A E (univ.filter fun k => t ≤ -c (b k)).card
        (fun i hi => (mem_filter.1 hi).2.1) (fun i hi => (mem_filter.1 hi).2.1) fun b' hb' =>
          hb'.cnt_le (b := b) fun i hi => by
            rcases mem_union.1 hi with hi | hi
            · refine hG i _ fun k hk => ?_
              have := (mem_filter.1 hi).2.2
              simp only [mem_filter, mem_univ, true_and]
              linarith
            · refine hG' i (mem_filter.1 hi).2.1 _ fun k hk => ?_
              have := (mem_filter.1 hi).2.2
              simp only [mem_filter, mem_univ, true_and]
              linarith
      have h4 : (∑ i, if t ≤ (if El i then -(2 * c i) else -c i) then
          -((if El i then 1 else if Hv i then 0 else 2) * y i) else 0) =
            -(2 * ∑ i ∈ A, y i + ∑ i ∈ E, y i) := by
        rw [sum_filter, sum_filter, mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
        refine sum_congr rfl fun i _ => ?_
        by_cases he : El i
        · by_cases ht : t ≤ -(2 * c i) <;> simp [he, ht]
        · by_cases hh : Hv i
          · simp [he, hh]
          · by_cases ht : t ≤ -c i <;> simp [he, hh, ht]
      rw [h4, ← sum_filter, sum_const, nsmul_eq_mul]
      linarith
  have h3 (i : Fin N) : -((if El i then 1 else if Hv i then 0 else 2) * y i) *
      max (if El i then -(2 * c i) else -c i) 0 = -(2 * (y i * max (-c i) 0)) := by
    by_cases he : El i
    · have : max (-(2 * c i)) 0 = 2 * max (-c i) 0 := by
        rw [mul_max_of_nonneg _ _ zero_le_two, mul_zero, mul_neg]
      simp only [he, ite_true, this]
      ring
    · by_cases hh : Hv i
      · simp [he, hh, max_eq_right (neg_nonpos.2 (hHv i hh))]
      · simp only [he, hh, ite_false]
        ring
  have h4 (x : ℝ) : max x 0 - max (-x) 0 = x := by
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
  have h5 : ∑ i, c i * y i = ∑ i, y i * max (c i) 0 - ∑ i, y i * max (-c i) 0 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [← mul_sub, h4, mul_comm]
  have h6 : ∑ k, c (b k) = ∑ k, max (c (b k)) 0 - ∑ k, max (-c (b k)) 0 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ => (h4 _).symm
  simp only [h3, sum_neg_distrib, ← mul_sum, neg_mul, one_mul] at h1 h2
  rw [h5, h6]
  linarith

/-- **The inequalities describe the convex hull**: every linear form takes at some exponent a value
that is not greater than its value at `y`. -/
theorem Kinds.exists_le (hK : Kinds u Hv El Phi) (hy : Bounds u Hv El y) (h0 : ∃ b, IsBase u b)
    (c : Fin N → ℝ) : (∃ b, IsBase u b ∧ ∑ k, c (b k) ≤ ∑ i, c i * y i) ∨
      ∃ q, Phi q ∧ ∑ k, c (q k) ≤ ∑ i, c i * y i := by
  classical
  obtain ⟨b, hb, hmin⟩ := (Set.toFinite {b | IsBase u b}).exists_minimalFor
    (fun b => ∑ k, c (b k)) _ h0
  replace hmin (b' : Fin L → Fin N) (h : IsBase u b') : ∑ k, c (b k) ≤ ∑ k, c (b' k) :=
    (le_total _ _).elim id fun h' => hmin h h'
  by_cases h : ∀ q, Phi q → ∑ k, c (b k) ≤ ∑ k, c (q k)
  · exact .inl ⟨b, hb, hK.sum_le hy hb hmin h⟩
  push Not at h
  obtain ⟨q₀, hq₀, hlt⟩ := h
  obtain ⟨q, hq, hq'⟩ := (Set.toFinite {q | Phi q}).exists_minimalFor
    (fun q => ∑ k, c (q k)) _ ⟨q₀, hq₀⟩
  replace hq' (q' : Fin (L + 1) → Fin N) (h : Phi q') : ∑ k, c (q k) ≤ ∑ k, c (q' k) :=
    (le_total _ _).elim id fun h' => hq' h h'
  refine .inr ⟨q, hq, ?_⟩
  set t := ∑ k, c (b k) - ∑ k, c (q k) with ht
  have ht0 : 0 < t := sub_pos.2 ((hq' _ hq₀).trans_lt hlt)
  have hs {M : ℕ} (p : Fin M → Fin N) : ∑ k, (c (p k) + t) = ∑ k, c (p k) + M * t := by
    simp [sum_add_distrib]
  have h1 := hK.sum_le hy (c := fun i => c i + t) hb
    (fun b' h => by rw [hs, hs]; linarith [hmin b' h])
    (fun q' h => by
      rw [hs, hs]
      push_cast
      linarith [hq' q' h])
  rw [hs] at h1
  have h2 : ∑ i, (c i + t) * y i = ∑ i, c i * y i + t * ∑ i, y i := by
    simp only [add_mul, sum_add_distrib, mul_sum]
  have h3 := mul_le_mul_of_nonneg_left hy.total ht0.le
  rw [h2] at h1
  linarith

/-- A point is in the convex hull of a finite set if no linear form separates it. -/
theorem mem_convexHull_of_forall {T : Set (Fin N → ℝ)} (hT : T.Finite)
    (h : ∀ c : Fin N → ℝ, ∃ a ∈ T, ∑ i, c i * a i ≤ ∑ i, c i * y i) : y ∈ convexHull ℝ T := by
  classical
  by_contra hy
  obtain ⟨f, r, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ T)
    (hT.isClosed_convexHull ℝ) hy
  have hf (v : Fin N → ℝ) : f v = ∑ i, f (Pi.single i 1) * v i := by
    conv_lhs => rw [← univ_sum_single v]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show Pi.single i (v i) = v i • (Pi.single i 1 : Fin N → ℝ) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  obtain ⟨a, ha, h3⟩ := h fun i => f (Pi.single i 1)
  rw [← hf, ← hf] at h3
  exact absurd (h2 a (subset_convexHull ℝ T ha)) (not_lt.2 (h3.trans h1.le))

end QED.DimReg.LineCone

end
