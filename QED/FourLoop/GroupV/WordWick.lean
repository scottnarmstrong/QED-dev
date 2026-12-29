/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.WordMomenta
public import QED.DimReg.FormalTraceMatrix
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Data.Fin.Rev

/-!
# The momentum integral of one word in any dimension

`integral_traceSum`: the integral over the photon momenta of a word converges absolutely, and its
value is `wordIntegral`. The denominators become integrals over the lengths of the lines, the
momenta are integrated by Wick's rule, and the traces are the formal ones.

The matrices `γ` are elements of any complex algebra with a linear functional `tr`. The only
hypothesis on them is `HasFormalTraces`: their traces, summed over the indices, are the formal ones.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg MeasureTheory Set Matrix
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF slash)
open QED.FourLoop.ProperTime (pairings gaussianExponent integral_exp_neg_sum
  integral_shifted_gaussian_multilinear)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- The electron lines of a word. -/
private abbrev Lines (v : List (Point 4)) := Fin (lineCount v)

/-! ### Schwinger parameters and Fubini -/

/-- A positive lower bound for the real parts gives an integrable product majorant. -/
private theorem schwinger_fubini {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {N : ℕ}
    (f : X → ℂ) (hf : Integrable f μ) (E : X → Fin N → ℂ)
    (hE : ∀ e, Measurable (fun x => E x e))
    (δ : ℝ) (hδ : 0 < δ) (hlower : ∀ x e, δ ≤ (E x e).re) :
    Integrable (fun x => f x * ∏ e, (E x e)⁻¹) μ ∧
      (∫ x, f x * ∏ e, (E x e)⁻¹ ∂μ) =
      ∫ s in orth (Fin N), ∫ x, f x * Complex.exp (-∑ e, (s e : ℂ) * E x e) ∂μ := by
  let ν := (volume : Measure (Fin N → ℝ)).restrict (orth (Fin N))
  let J := fun p : X × (Fin N → ℝ) => f p.1 * Complex.exp (-∑ e, (p.2 e : ℂ) * E p.1 e)
  let L := fun s : Fin N → ℝ => Complex.exp (-∑ e, (s e : ℂ) * (δ : ℂ))
  have hL : Integrable L ν := (integral_exp_neg_sum N _ (fun _ => by simpa using hδ)).1
  have hJ : Integrable J (μ.prod ν) := by
    refine (hf.norm.mul_prod hL.norm).mono ?_ ?_
    · have hfactor (e : Fin N) :
          Measurable (fun p : X × (Fin N → ℝ) => (p.2 e : ℂ) * E p.1 e) :=
        (Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply e).comp
            measurable_snd)).mul
          ((hE e).comp measurable_fst)
      have hsum : Measurable (fun p : X × (Fin N → ℝ) => ∑ e, (p.2 e : ℂ) * E p.1 e) := by
        have hsumOn (u : Finset (Fin N)) :
            Measurable (fun p : X × (Fin N → ℝ) => ∑ e ∈ u, (p.2 e : ℂ) * E p.1 e) := by
          induction u using Finset.induction_on with
          | empty => simp
          | insert e u he ih =>
            simp only [Finset.sum_insert he]
            exact (hfactor e).add ih
        exact hsumOn Finset.univ
      exact hf.1.comp_fst.mul (Complex.continuous_exp.measurable.comp hsum.neg).aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (μa := μ.prod ν) (ae_restrict_mem
        (μ := (volume : Measure (Fin N → ℝ))) (measurableSet_orth (ι := Fin N)))] with p hp
      change ‖J p‖ ≤ ‖‖f p.1‖ * ‖L p.2‖‖
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      simp only [J, L, norm_mul, Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      simp only [Complex.neg_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, neg_le_neg_iff]
      exact Finset.sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left (hlower p.1 e) ((mem_orth.mp hp e).le)
  have hinner (x : X) : (∫ s, J (x, s) ∂ν) = f x * ∏ e, (E x e)⁻¹ := by
    simp only [J, integral_const_mul]
    rw [(integral_exp_neg_sum N (E x) (fun e => hδ.trans_le (hlower x e))).2]
  constructor
  · simpa only [hinner] using hJ.integral_prod_left
  · simp only [← hinner]
    exact integral_integral_swap hJ

/-! ### The multilinear trace of a word -/

/-- Reverse order on the point slots of a word. -/
private theorem ofFn_reverse {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn (fun k => f k.rev) := by
  apply List.ext_getElem
  · simp
  · intro k hk hl
    simp [List.getElem_reverse]
    apply congrArg f
    apply Fin.ext
    simp [Fin.rev, Nat.sub_sub, Nat.add_comm]

/-- Include the actual line slots among the point slots. -/
private def gapIndex (v : List (Point 4)) (e : Lines v) : Fin v.length :=
  ⟨e.val, by have := e.isLt; unfold lineCount at this; omega⟩

section Slots

variable {𝔄 : Type*} [One 𝔄]

/-- Attach the identity matrix to the point with no following line. -/
private def lineSlots (v : List (Point 4)) (S : Lines v → 𝔄)
    (k : Fin v.length) : 𝔄 :=
  if h : k.val < lineCount v then S ⟨k.val, h⟩ else 1

/-- Changing a line matrix changes precisely its corresponding point slot. -/
private theorem lineSlots_update (v : List (Point 4)) (S : Lines v → 𝔄)
    [DecidableEq (Lines v)]
    (e : Lines v) (a : 𝔄) :
    lineSlots v (Function.update S e a) = Function.update (lineSlots v S) (gapIndex v e) a := by
  funext k
  by_cases hk : k = gapIndex v e
  · subst k
    simp [lineSlots, gapIndex, e.isLt]
  · rw [Function.update_of_ne hk]
    unfold lineSlots
    split
    · rw [Function.update_of_ne]
      intro he
      exact hk (Fin.ext (congrArg (fun j : Lines v => j.val) he))
    · rfl

end Slots

section Traces

variable {D : ℕ} {𝔄 : Type*} [Ring 𝔄] [Algebra ℂ 𝔄] (tr : 𝔄 →ₗ[ℂ] ℂ)

/-- The trace with every point slot allowed to carry a matrix on its left. -/
private def pointTrace (v : List (Point 4)) (O : 𝔄) (G : Point 4 → 𝔄) :
    MultilinearMap ℂ (fun _ : Fin v.length => 𝔄) ℂ :=
  (tr.comp (LinearMap.mulLeft ℂ O)).compMultilinearMap
    (((MultilinearMap.mkPiAlgebraFin ℂ v.length 𝔄).domDomCongr Fin.revPerm).compLinearMap
      (fun k => LinearMap.mulRight ℂ (G (v.get k))))

/-- The actual line matrices enter the word trace multilinearly. -/
private def lineTrace (v : List (Point 4)) (O : 𝔄) (G : Point 4 → 𝔄) :
    MultilinearMap ℂ (fun _ : Lines v => 𝔄) ℂ where
  toFun S := pointTrace tr v O G (lineSlots v S)
  map_update_add' S e a b := by
    simp only [lineSlots_update, MultilinearMap.map_update_add]
  map_update_smul' S e a b := by
    simp only [lineSlots_update, MultilinearMap.map_update_smul]

/-- Evaluate the multilinear trace as the product over the reversed point list. -/
private theorem lineTrace_slots (v : List (Point 4)) (O : 𝔄)
    (G : Point 4 → 𝔄) (S : Lines v → 𝔄) :
    lineTrace tr v O G S =
      tr (O * (List.ofFn fun k => lineSlots v S k * G (v.get k)).reverse.prod) := by
  simp only [lineTrace, MultilinearMap.coe_mk, pointTrace, LinearMap.compMultilinearMap_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.mkPiAlgebraFin_apply, Fin.revPerm_apply, LinearMap.mulRight_apply,
    ofFn_reverse]

/-- Evaluating the multilinear trace gives the original ordered product. -/
private theorem lineTrace_apply (v : List (Point 4)) (O : 𝔄)
    (G : Point 4 → 𝔄) (S : ℕ → 𝔄) :
    lineTrace tr v O G (fun e => S e.val) = tr (O * wordMatrix v S G) := by
  rw [lineTrace_slots]
  rfl

variable [NeZero D]

/-- The values of the summed indices, extended by zero. -/
def extendIndices {K : Finset ℕ} (i : K → Fin D) (q : ℕ) : Fin D := if h : q ∈ K then i ⟨q,
    h⟩ else 0

/-- The slashed external momentum `i u`. -/
def externalSlash (γ : Fin D → 𝔄) (u : Fin D → ℝ) : 𝔄 := slash γ fun μ => Complex.I * u μ

/-- The matrix of a factor for values `i` of the indices. -/
def factorValue (γ : Fin D → 𝔄) (u : Fin D → ℝ) (i : ℕ → Fin D) : Factor ℝ → 𝔄
  | .prop x => 1 - (x : ℂ) • externalSlash γ u
  | .site (.vec x) => (x : ℂ) • externalSlash γ u
  | .site (.idx q) => γ (i q)

/-- The matrix of a point of a word for values `i` of the indices. -/
def pointValue (γ : Fin D → 𝔄) (u : Fin D → ℝ) (i : ℕ → Fin D) (pr ki : Letter ℝ) (p : Point 4) :
    𝔄 :=
  ((pointFactors pr ki p).map (factorValue γ u i)).prod

/-- The trace of a word with the outer factor `F`, summed over the values of the indices in `K`. -/
def traceSum (γ : Fin D → 𝔄) (u : Fin D → ℝ) (v : List (Point 4)) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) (K : Finset ℕ) (S : ℕ → 𝔄) : ℂ :=
  ∑ i : K → Fin D, tr ((F.map (factorValue γ u (extendIndices i))).prod *
    wordMatrix v S (pointValue γ u (extendIndices i) pr ki))

/-- The summed trace is linear in the matrix of each line. -/
private def traceSumMap (γ : Fin D → 𝔄) (u : Fin D → ℝ) (v : List (Point 4)) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) (K : Finset ℕ) : MultilinearMap ℂ (fun _ : Lines v => 𝔄) ℂ :=
  ∑ i : K → Fin D, lineTrace tr v (F.map (factorValue γ u (extendIndices i))).prod
    (pointValue γ u (extendIndices i) pr ki)

/-- The linear map evaluated at the matrices of the lines. -/
private theorem traceSumMap_apply (γ : Fin D → 𝔄) (u : Fin D → ℝ) (v : List (Point 4))
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) (K : Finset ℕ) (S : ℕ → 𝔄) :
    traceSumMap tr γ u v F pr ki K (fun e => S e.val) = traceSum tr γ u v F pr ki K S := by
  simp [traceSumMap, traceSum, lineTrace_apply]

end Traces

/-! ### The indices of the paired lines -/

/-- The smaller member of a two-cycle names its new trace index. -/
private def pairLabel {N : ℕ} (σ : Equiv.Perm (Fin N)) (e : Fin N) : ℕ :=
  6 + (min e (σ e)).val

/-- Exactly one index is allocated to each two-cycle. -/
private def pairLabels {N : ℕ} (σ : Equiv.Perm (Fin N)) : Finset ℕ :=
  (Finset.univ.filter fun e => e < σ e).image (fun e => 6 + e.val)

/-- The two members of a pair have the same index. -/
private theorem pairLabel_swap {N : ℕ} {σ : Equiv.Perm (Fin N)}
    (hσ : ∀ e, σ (σ e) = e) (e : Fin N) : pairLabel σ (σ e) = pairLabel σ e := by
  simp [pairLabel, hσ, min_comm]

/-- A nonfixed line has a label in the set of new indices. -/
private theorem pairLabel_mem {N : ℕ} {σ : Equiv.Perm (Fin N)}
    (hσ : ∀ e, σ (σ e) = e) {e : Fin N} (he : σ e ≠ e) :
    pairLabel σ e ∈ pairLabels σ := by
  unfold pairLabels
  rcases lt_or_gt_of_ne he with h | h
  · exact Finset.mem_image.mpr ⟨σ e, by simp [hσ, h], by simp [pairLabel, min_eq_right h.le]⟩
  · exact Finset.mem_image.mpr ⟨e, by simp [h], by simp [pairLabel, min_eq_left h.le]⟩

/-- Paired indices lie above the range of the original indices. -/
private theorem pairLabel_ge {N : ℕ} {σ : Equiv.Perm (Fin N)} {q : ℕ}
    (hq : q ∈ pairLabels σ) : 6 ≤ q := by
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hq
  omega

/-- Removing the index offset recovers a line slot. -/
private theorem pairLabel_lt {N : ℕ} {σ : Equiv.Perm (Fin N)} {q : ℕ}
    (hq : q ∈ pairLabels σ) : q - 6 < N := by
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hq
  simp [e.isLt]

/-- The lines whose label is that of a two-cycle are exactly its two members. -/
private theorem pairLabel_fiber {N : ℕ} {σ : Equiv.Perm (Fin N)}
    (hσ : ∀ e, σ (σ e) = e) {e : Fin N} (he : e < σ e) (f : Fin N) :
    (σ f ≠ f ∧ pairLabel σ f = 6 + e.val) ↔ f = e ∨ f = σ e := by
  constructor
  · rintro ⟨_, h⟩
    have hm : min f (σ f) = e := Fin.ext (Nat.add_left_cancel h)
    rcases min_choice f (σ f) with hmin | hmin
    · exact Or.inl (hmin.symm.trans hm)
    · exact Or.inr ((hσ f).symm.trans (congrArg σ (hmin.symm.trans hm)))
  · rintro (rfl | rfl)
    · exact ⟨he.ne', by simp [pairLabel, min_eq_left he.le]⟩
    · refine ⟨by simpa [hσ] using he.ne, ?_⟩
      rw [pairLabel_swap hσ]
      simp [pairLabel, min_eq_left he.le]

/-- A new index occurs twice among the nonfixed lines. -/
private theorem pairLabel_count {N : ℕ} {σ : Equiv.Perm (Fin N)}
    (hσ : ∀ e, σ (σ e) = e) (q : ℕ) :
    (∑ e : Fin N, if σ e ≠ e ∧ pairLabel σ e = q then 1 else 0) =
      if q ∈ pairLabels σ then 2 else 0 := by
  classical
  rw [← Finset.sum_filter]
  by_cases hq : q ∈ pairLabels σ
  · rw [ite_eq_left hq]
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
    have he' : e < σ e := (Finset.mem_filter.mp he).2
    have hf : (Finset.univ.filter fun f => σ f ≠ f ∧ pairLabel σ f = 6 + e.val) =
        {e, σ e} := by
      ext f
      simpa using pairLabel_fiber hσ he' f
    rw [hf, Finset.sum_insert (by simpa using he'.ne), Finset.sum_singleton]
  · rw [ite_eq_right hq]
    have hf : (Finset.univ.filter fun f => σ f ≠ f ∧ pairLabel σ f = q) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨hne, hlabel⟩ := (Finset.mem_filter.mp hf).2
      exact hq (hlabel ▸ pairLabel_mem hσ hne)
    rw [hf, Finset.sum_empty]

/-- Extending a sum by zero identifies gap slots with the corresponding point slots. -/
private theorem sum_lineSlots {B : Type*} [AddCommMonoid B] (v : List (Point 4))
    (f : Lines v → B) :
    (∑ k : Fin v.length, if h : k.val < lineCount v then f ⟨k.val, h⟩ else 0) =
      ∑ e : Lines v, f e := by
  let u := Finset.univ.filter (fun k : Fin v.length => k.val < lineCount v)
  let g := fun k : Fin v.length => if h : k.val < lineCount v then f ⟨k.val, h⟩ else 0
  change (∑ k, g k) = _
  calc
    (∑ k, g k) = ∑ k ∈ u, g k := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => ?_)
      have h : ¬k.val < lineCount v := by simpa [u] using hk
      simp [g, h]
    _ = ∑ e, f e := by
      symm
      refine Finset.sum_bij (fun e _ => gapIndex v e) ?_ ?_ ?_ ?_
      · intro e _
        simp [u, gapIndex, e.isLt]
      · intro a _ b _ h
        exact Fin.ext (congrArg (fun k : Fin v.length => k.val) h)
      · intro k hk
        exact ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro e _
        simp [g, gapIndex, e.isLt]

/-- Count the old indices separately from the new indices in the reversed word. -/
private theorem count_string (v : List (Point 4)) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (t : Times) (z : ℝ) (s : Lines v → ℝ) (σ : Equiv.Perm (Lines v))
    (hσ : ∀ e, σ (σ e) = e) (q : ℕ) :
    countF q (F ++ wordFactors v pr ki t z s σ) =
      countF q (F ++ v.flatMap (pointFactors pr ki)) + if q ∈ pairLabels σ then 2 else 0 := by
  let L := fun k : Fin v.length =>
    if h : k.val < lineCount v then [lineNumerator v t z s σ ⟨k.val, h⟩] else []
  let P := fun k : Fin v.length => pointFactors pr ki (v.get k)
  have hp : countF q (v.flatMap (pointFactors pr ki)) = ∑ k, countF q (P k) := by
    have hv : v.flatMap (pointFactors pr ki) = (List.ofFn P).flatten := by
      simp [P, List.flatMap]
    rw [hv]
    simp only [countF, List.countP_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  have hl : (∑ k, countF q (L k)) =
      ∑ e : Lines v, if σ e ≠ e ∧ pairLabel σ e = q then 1 else 0 := by
    rw [← sum_lineSlots v]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [L]
    split
    · unfold lineNumerator
      split <;> simp_all [countF, pairLabel]
    · rfl
  have hs : countF q (wordFactors v pr ki t z s σ) = ∑ k, (countF q (L k) + countF q (P k)) := by
    change countF q (List.ofFn (fun k => L k ++ P k)).reverse.flatten = _
    simp only [countF, List.countP_flatten, List.map_reverse, List.sum_reverse, List.map_ofFn,
      List.sum_ofFn, Function.comp_apply, List.countP_append]
  have ha (a b : List (Factor ℝ)) : countF q (a ++ b) = countF q a + countF q b :=
    List.countP_append
  simp only [ha, hs, Finset.sum_add_distrib, hl,
    pairLabel_count hσ, hp]
  ac_rfl

/-- The original and the paired index sets are disjoint. -/
private theorem index_disjoint {K : Finset ℕ} (hK : K ⊆ Finset.range 6)
    {N : ℕ} (σ : Equiv.Perm (Fin N)) : Disjoint K (pairLabels σ) := by
  refine Finset.disjoint_left.mpr fun q hq hp => ?_
  exact (not_lt_of_ge (pairLabel_ge hp)) (Finset.mem_range.mp (hK hq))

section Directions

variable {D : ℕ} [NeZero D]

/-- Components agree on paired lines and take the prescribed zero value on fixed lines. -/
private abbrev PairDirections {N : ℕ} (σ : Equiv.Perm (Fin N)) (m : Fin N → Fin D) : Prop :=
  ∀ e, m (σ e) = m e ∧ (σ e = e → m e = 0)

/-- Index assignments for the Wick sum and for the formal word correspond bijectively. -/
private def traceIndexEquiv {N : ℕ} {σ : Equiv.Perm (Fin N)} (hσ : ∀ e, σ (σ e) = e)
    {K : Finset ℕ} (hK : K ⊆ Finset.range 6) :
    ((K → Fin D) × {m : Fin N → Fin D // PairDirections σ m}) ≃ ((K ∪ pairLabels σ : Finset ℕ) →
        Fin D) where
  toFun a q :=
    if h : q.val ∈ K then a.1 ⟨q.val, h⟩
    else a.2.val ⟨q.val - 6, pairLabel_lt ((Finset.mem_union.mp q.property).resolve_left h)⟩
  invFun j :=
    (fun q => j ⟨q.val, Finset.mem_union_left _ q.property⟩,
      ⟨fun e => if h : σ e = e then 0 else
        j ⟨pairLabel σ e, Finset.mem_union_right _ (pairLabel_mem hσ h)⟩, by
        intro e
        by_cases he : σ e = e
        · simp [he]
        · have he' : σ (σ e) ≠ σ e := by simpa [hσ, eq_comm] using he
          simp [he, he', pairLabel_swap hσ]⟩)
  left_inv := by
    rintro ⟨i, m⟩
    apply Prod.ext
    · funext q
      simp [q.property]
    · apply Subtype.ext
      funext e
      by_cases he : σ e = e
      · simpa [he] using ((m.property e).2 he).symm
      · have hnot : pairLabel σ e ∉ K := fun hk =>
          Finset.disjoint_left.mp (index_disjoint hK σ) hk (pairLabel_mem hσ he)
        have hnot' : 6 + (min e (σ e)).val ∉ K := hnot
        simp only [dite_eq_right he, pairLabel, Nat.add_sub_cancel_left, dite_eq_right hnot']
        change m.val (min e (σ e)) = m.val e
        rcases min_choice e (σ e) with h | h
        · rw [h]
        · rw [h, (m.property e).1]
  right_inv := by
    intro j
    funext q
    by_cases hq : q.val ∈ K
    · simp [hq]
    · have hp := (Finset.mem_union.mp q.property).resolve_left hq
      obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hp
      have hlt : e < σ e := (Finset.mem_filter.mp he).2
      have hslot : (⟨q.val - 6, pairLabel_lt hp⟩ : Fin N) = e := by
        apply Fin.ext
        simp [← heq]
      have hl : pairLabel σ e = q.val := by simpa [pairLabel, min_eq_left hlt.le] using heq
      simp only [dite_eq_right hq, hslot, dite_eq_right hlt.ne']
      exact congrArg j (Subtype.ext hl)

end Directions

/-! ### The formal trace of a Wick term -/

section FormalTrace

variable {D : ℕ} {𝔄 : Type*} [Ring 𝔄] [Algebra ℂ 𝔄] (tr : 𝔄 →ₗ[ℂ] ℂ) (γ : Fin D → 𝔄)
  (u : Fin D → ℝ)

/-- Evaluate the formal word in an assignment of values to all its indices. -/
private theorem string_eval (v : List (Point 4)) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (t : Times) (z : ℝ) (s : Lines v → ℝ) (σ : Equiv.Perm (Lines v)) (j : ℕ → Fin D) :
    tr ((F ++ wordFactors v pr ki t z s σ).map (factorValue γ u j)).prod =
      lineTrace tr v (F.map (factorValue γ u j)).prod (pointValue γ u j pr ki) (fun e =>
          factorValue γ u j (lineNumerator v t z s σ e)) := by
  have hslot (k : Fin v.length) :
      (((if h : k.val < lineCount v then [lineNumerator v t z s σ ⟨k.val, h⟩] else []) ++
          pointFactors pr ki (v.get k)).map (factorValue γ u j)).prod =
        lineSlots v (fun e => factorValue γ u j (lineNumerator v t z s σ e)) k *
            pointValue γ u j pr ki (v.get k) := by
    rw [List.map_append, List.prod_append]
    unfold lineSlots
    split <;> simp_all [pointValue]
  simp only [List.map_append, List.prod_append] at hslot
  simp only [lineTrace_slots, List.map_append, List.prod_append, wordFactors, List.map_flatten,
    List.prod_flatten, List.map_reverse, List.map_ofFn, Function.comp_def, hslot]

/-- Matrix evaluation only uses the indices present in the factor list. -/
private theorem map_fac_congr (L : List (Factor ℝ)) (j i : ℕ → Fin D)
    (h : ∀ q, Factor.site (.idx q) ∈ L → j q = i q) : L.map (factorValue γ u j) =
        L.map (factorValue γ u i) := by
  apply List.map_congr_left
  intro f hf
  cases f with
  | prop x => rfl
  | site l =>
    cases l with
    | vec x => rfl
    | idx q => exact congrArg γ (h q hf)

/-- Any index present in the original factors belongs to the original index set. -/
private theorem original_index_mem (L : List (Factor ℝ)) (K : Finset ℕ)
    (h : ∀ q, countF q L = if q ∈ K then 2 else 0)
    {q : ℕ} (hq : Factor.site (.idx q) ∈ L) : q ∈ K := by
  have hp : 0 < countF q L := by
    exact List.countP_pos_iff.mpr ⟨.site (.idx q), hq, by simp⟩
  by_contra hn
  simp [h q, hn] at hp

variable [NeZero D]

/-- **The traces of the matrices `γ` are the formal traces** in the dimension `D`, summed over the
values of the indices. Each index occurs twice. The external momentum is `i u`. -/
def HasFormalTraces : Prop :=
  ∀ (l : List (Factor ℝ)) (K : Finset ℕ), (∀ q, countF q l = if q ∈ K then 2 else 0) →
    ∑ i : K → Fin D, tr (l.map (factorValue γ u (extendIndices i))).prod =
      ((wordTrace (D : ℝ) (fun x y : ℝ => -(x * y)) 1 l : ℝ) : ℂ)

/-- In a Wick term, each fixed line supplies its mean numerator. -/
private def wickSlots (v : List (Point 4)) (t : Times) (z : ℝ) (s : Lines v → ℝ)
    (σ : Equiv.Perm (Lines v)) (m : Lines v → Fin D) (e : Lines v) : 𝔄 :=
  if σ e = e then factorValue γ u (fun _ => 0) (.prop (z * lineMean v t s e)) else γ (m e)

/-- The two assignments give the same matrices at each site of the evaluated word. -/
private theorem trace_assignment (v : List (Point 4)) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (t : Times) (z : ℝ) (s : Lines v → ℝ) (σ : Equiv.Perm (Lines v)) (hσ : ∀ e, σ (σ e) = e)
    (K : Finset ℕ) (hK : K ⊆ Finset.range 6)
    (hcount : ∀ q, countF q (F ++ v.flatMap (pointFactors pr ki)) = if q ∈ K then 2 else 0)
    (i : K → Fin D) (m : {m : Lines v → Fin D // PairDirections σ m}) :
    let j := extendIndices (traceIndexEquiv hσ hK (i, m))
    tr ((F ++ wordFactors v pr ki t z s σ).map (factorValue γ u j)).prod =
      lineTrace tr v ((F.map (factorValue γ u (extendIndices i))).prod) (pointValue γ u
          (extendIndices i) pr ki)
        (wickSlots γ u v t z s σ m.val) := by
  let j := extendIndices (traceIndexEquiv hσ hK (i, m))
  change tr ((F ++ wordFactors v pr ki t z s σ).map (factorValue γ u j)).prod = _
  rw [string_eval]
  have hbase {q : ℕ} (hq : q ∈ K) : j q = extendIndices i q := by
    have hu := Finset.mem_union_left (pairLabels σ) hq
    simp [j, extendIndices, hu, hq, traceIndexEquiv]
  have hpair (e : Lines v) (he : σ e ≠ e) : j (pairLabel σ e) = m.val e := by
    have hp := pairLabel_mem hσ he
    have hn : pairLabel σ e ∉ K := fun h => Finset.disjoint_left.mp (index_disjoint hK σ) h hp
    have hu := Finset.mem_union_right K hp
    simp only [j, extendIndices, traceIndexEquiv, dite_eq_left hu, Equiv.coe_fn_mk,
        dite_eq_right hn]
    have hm : (⟨pairLabel σ e - 6, pairLabel_lt hp⟩ : Lines v) = min e (σ e) :=
      Fin.ext (by simp [pairLabel])
    change m.val (⟨pairLabel σ e - 6, pairLabel_lt hp⟩ : Lines v) = _
    rw [hm]
    rcases min_choice e (σ e) with h | h
    · rw [h]
    · rw [h, (m.property e).1]
  have hf : F.map (factorValue γ u j) = F.map (factorValue γ u (extendIndices i)) := by
    exact map_fac_congr γ u _ _ _ fun q hq =>
      hbase (original_index_mem _ _ hcount (List.mem_append_left _ hq))
  have hg (k : Fin v.length) : pointValue γ u j pr ki (v.get k) =
      pointValue γ u (extendIndices i) pr ki (v.get k) := by
    unfold pointValue
    congr 1
    exact map_fac_congr γ u _ _ _ fun q hq => hbase (original_index_mem _ _ hcount
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.get_mem _ _, hq⟩)))
  have hl : (fun e => factorValue γ u j (lineNumerator v t z s σ e)) =
      wickSlots γ u v t z s σ m.val := by
    funext e
    by_cases he : σ e = e
    · simp [lineNumerator, wickSlots, he, factorValue]
    · simpa [lineNumerator, wickSlots, he, factorValue, pairLabel] using congrArg γ (hpair e he)
  rw [hf, hl]
  simp only [lineTrace_slots, hg]

/-- Summing the Wick components implements the formal trace in the dimension `D`. -/
private theorem wick_trace (htr : HasFormalTraces tr γ u) (v : List (Point 4)) (F :
    List (Factor ℝ)) (pr ki : Letter ℝ)
    (t : Times) (z : ℝ) (s : Lines v → ℝ) (σ : Equiv.Perm (Lines v)) (hσ : ∀ e, σ (σ e) = e)
    (K : Finset ℕ) (hK : K ⊆ Finset.range 6)
    (hcount : ∀ q, countF q (F ++ v.flatMap (pointFactors pr ki)) = if q ∈ K then 2 else 0) :
    (∑ m : Lines v → Fin D with PairDirections σ m,
        traceSumMap tr γ u v F pr ki K (wickSlots γ u v t z s σ m)) =
      ((wordTrace D (fun x y : ℝ => -(x * y)) 1 (F ++ wordFactors v pr ki t z s σ) : ℝ) : ℂ) := by
  classical
  have hc (q : ℕ) : countF q (F ++ wordFactors v pr ki t z s σ) =
      if q ∈ K ∪ pairLabels σ then 2 else 0 := by
    rw [count_string v F pr ki t z s σ hσ q, hcount q]
    by_cases hq : q ∈ K
    · have hn : q ∉ pairLabels σ := Finset.disjoint_left.mp (index_disjoint hK σ) hq
      simp [hq, hn]
    · simp [hq]
  let P := fun a : (K → Fin D) × {m : Lines v → Fin D // PairDirections σ m} =>
    lineTrace tr v ((F.map (factorValue γ u (extendIndices a.1))).prod) (pointValue γ u
        (extendIndices a.1)
      pr ki)
      (wickSlots γ u v t z s σ a.2.val)
  calc
    _ = ∑ m : {m : Lines v → Fin D // PairDirections σ m}, ∑ i : K → Fin D, P (i, m) := by
      have h := Finset.sum_subtype (p := PairDirections σ) (F := inferInstance)
        (Finset.univ.filter (PairDirections σ)) (fun m => by simp)
        (fun m => traceSumMap tr γ u v F pr ki K (wickSlots γ u v t z s σ m))
      simpa [P, traceSumMap] using h
    _ = ∑ a, P a := by rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ = ∑ j : (K ∪ pairLabels σ : Finset ℕ) → Fin D,
        tr ((F ++ wordFactors v pr ki t z s σ).map (factorValue γ u (extendIndices j))).prod := by
      refine Fintype.sum_equiv (traceIndexEquiv hσ hK) _ _ ?_
      rintro ⟨i, m⟩
      exact (trace_assignment tr γ u v F pr ki t z s σ hσ K hK hcount i m).symm
    _ = _ := htr _ _ hc

/-- Covariance factors and trace terms together give the parametric Gaussian moment. -/
private theorem wick_moment (htr : HasFormalTraces tr γ u) (v : List (Point 4))
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) (t : Times) (z : ℝ) (s : Lines v → ℝ)
    (T : Finset Photon) (K : Finset ℕ) (hK : K ⊆ Finset.range 6)
    (hcount : ∀ q, countF q (F ++ v.flatMap (pointFactors pr ki)) = if q ∈ K then 2 else 0)
    {M : Matrix T T ℝ} (hpair : ∀ e f : Lines v,
      gramInv v t s (lineVector v e.val) (lineVector v f.val) =
        dotProduct (fun i : T => lineVector v e.val i)
          (M⁻¹.mulVec (fun i : T => lineVector v f.val i))) :
    (∑ σ ∈ pairings (lineCount v),
      ((∏ e : Lines v, if e < σ e then
        dotProduct (fun i : T => lineVector v e.val i)
          (M⁻¹.mulVec (fun i : T => lineVector v (σ e).val i)) / 2
        else 1 : ℝ) : ℂ) *
      ∑ m : Lines v → Fin D with PairDirections σ m,
        traceSumMap tr γ u v F pr ki K (wickSlots γ u v t z s σ m)) =
      (traceMoment v D F pr ki t z s : ℂ) := by
  simp only [traceMoment, Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [wick_trace tr γ u htr v F pr ki t z s σ ((Finset.mem_filter.mp hσ).2) K hK hcount]
  simp_rw [hpair]

end FormalTrace

/-! ### The integral at fixed lengths of the lines -/

section Momenta

variable {D : ℕ} {𝔄 : Type*} [Ring 𝔄] [Algebra ℂ 𝔄] {tr : 𝔄 →ₗ[ℂ] ℂ} {γ : Fin D → 𝔄}
  {u : Fin D → ℝ} {T : Finset Photon} {v : List (Point 4)}

/-- The propagators of the photons at fixed Schwinger parameters: `tᵢ π ^ (-D / 2) exp (-tᵢ ξᵢ²)`
for each photon. -/
def photonGaussian (t : Times) (ξ : Photon → Fin D → ℂ) (T : Finset Photon) : ℂ :=
  ∏ i ∈ T, ((t i / Real.pi ^ ((D : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-(t i : ℂ) * (ξ i ⬝ᵥ ξ i))

/-- A line of a word: `-1 / (1 + slash q)`. -/
def linePropagator (γ : Fin D → 𝔄) (q : Fin D → ℂ) : 𝔄 := -((1 + q ⬝ᵥ q)⁻¹ • (1 - slash γ q))

/-- The denominators of the lines. -/
private def denominator (v : List (Point 4)) (u : Fin D → ℝ) (z : ℝ) (b : Photon → ℝ)
    (x : T → Fin D → ℝ) (e : Lines v) : ℂ :=
  let q := momentumOnLine v u z (shiftedMomenta u b x) e
  1 + q ⬝ᵥ q

/-- The denominators are measurable functions of the momenta. -/
private theorem measurable_denominator (v : List (Point 4)) (u : Fin D → ℝ) (z : ℝ)
    (b : Photon → ℝ) (e : Lines v) :
    Measurable fun x : T → Fin D → ℝ => denominator v u z b x e := by
  have hξ (i : Photon) (μ : Fin D) :
      Continuous fun x : T → Fin D → ℝ => shiftedMomenta u b x i μ := by
    by_cases hi : i ∈ T
    · simp only [shiftedMomenta, dite_eq_left hi]
      fun_prop
    · simp only [shiftedMomenta, dite_eq_right hi]
      exact continuous_const
  have hq (μ : Fin D) : Continuous fun x : T → Fin D → ℝ =>
      momentumOnLine v u z (shiftedMomenta u b x) e μ := by
    simp only [momentumOnLine, Pi.sub_apply, Finset.sum_apply]
    exact continuous_const.sub (continuous_finsetSum _ fun i _ => hξ i μ)
  exact (continuous_const.add (continuous_finsetSum _ fun μ _ => (hq μ).mul (hq μ))).measurable

variable [NeZero D]

/-- The Gaussian factor of the photons times the trace of the numerators of the lines. -/
private def numeratorWeight (tr : 𝔄 →ₗ[ℂ] ℂ) (γ : Fin D → 𝔄) (u : Fin D → ℝ) (v : List (Point 4))
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) (K : Finset ℕ) (t : Times) (z : ℝ) (b : Photon → ℝ)
    (x : T → Fin D → ℝ) : ℂ :=
  photonGaussian t (shiftedMomenta u b x) T * traceSum tr γ u v F pr ki K fun e =>
    1 - slash γ (momentumOnLine v u z (shiftedMomenta u b x) e)

/-- At fixed lengths of the lines Wick's rule gives the integral over the momenta. -/
private theorem length_integral (hu : u ⬝ᵥ u = 1) (htr : HasFormalTraces tr γ u)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) {K : Finset ℕ} (hEnds : HasEnds T v)
    (hK : K ⊆ Finset.range 6)
    (hcount : ∀ q, countF q (F ++ v.flatMap (pointFactors pr ki)) = if q ∈ K then 2 else 0)
    {t : Times} (ht : t ∈ orth Photon) (z : ℝ) (b : Photon → ℝ) {s : Lines v → ℝ}
    (hs : ∀ e, 0 ≤ s e) :
    let f := fun x : T → Fin D → ℝ => numeratorWeight tr γ u v F pr ki K t z b x *
      Complex.exp (-∑ e, (s e : ℂ) * denominator v u z b x e)
    Integrable f ∧ ∫ x, f x =
      (((∏ i ∈ T, t i) * (gaussianWeight v D t z s * traceMoment v D F pr ki t z s) : ℝ) : ℂ) := by
  intro f
  let M : Matrix T T ℝ := (gram v t s).submatrix (↑) (↑)
  let R : ℝ := (∑ e, s e) * (1 - z ^ 2) + z ^ 2 * exponent v t s
  let C (e : Lines v) : 𝔄 := factorValue γ u (fun _ => 0) (.prop (z * lineMean v t s e))
  let c : ℂ := ((∏ i ∈ T, t i / Real.pi ^ ((D : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-(R : ℂ))
  obtain ⟨hA, hM, hdet, hinv⟩ := gram_posDef_and_restrict v T t s hEnds ht hs
  have habsent (e : Lines v) (i : Photon) (hi : i ∉ T) : lineVector v e.val i = 0 :=
    lineVector_eq_zero_of_absent v e.val (List.count_eq_zero.mp (by simpa [hi] using hEnds i))
  have hsquare (x : T → Fin D → ℝ) := complete_square hEnds t s hA.det_pos.ne' hu z b x
  have hw := integral_shifted_gaussian_multilinear M hM (fun i : T => squareShift v t s u z b i)
    (fun (e : Lines v) (i : T) => lineVector v e.val i) C γ (traceSumMap tr γ u v F pr ki K)
  have hf (x : T → Fin D → ℝ) : f x = c * (Complex.exp (-gaussianExponent M
      (fun i : T => squareShift v t s u z b i) x) * traceSumMap tr γ u v F pr ki K fun e =>
        C e + ∑ μ, (∑ i : T, (lineVector v e.val i : ℂ) *
          (x i μ + squareShift v t s u z b i μ)) • γ μ) := by
    have hnum (e : Lines v) : 1 - slash γ (momentumOnLine v u z (shiftedMomenta u b x) e.val) =
        C e + ∑ μ, (∑ i : T, (lineVector v e.val i : ℂ) *
          (x i μ + squareShift v t s u z b i μ)) • γ μ := by
      simp only [slash, (hsquare x).2 e, sub_smul, Finset.sum_sub_distrib, C, factorValue,
        externalSlash, Finset.smul_sum, smul_smul]
      abel
    have hexp : (∑ i ∈ T, -(t i : ℂ) * (shiftedMomenta u b x i ⬝ᵥ shiftedMomenta u b x i)) +
        -∑ e, (s e : ℂ) * denominator v u z b x e =
        -(R : ℂ) + -gaussianExponent M (fun i : T => squareShift v t s u z b i) x := by
      rw [← neg_add, add_comm (R : ℂ), ← (hsquare x).1, ← Finset.sum_coe_sort T, neg_add]
      simp only [neg_mul, denominator, Finset.sum_neg_distrib]
    dsimp only [f, numeratorWeight, photonGaussian, c]
    rw [← traceSumMap_apply, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.ofReal_prod]
    simp only [hnum]
    rw [mul_right_comm, mul_assoc (Complex.ofReal _), ← Complex.exp_add, hexp, Complex.exp_add]
    ring
  rw [show f = _ from funext hf]
  refine ⟨hw.1.const_mul c, ?_⟩
  rw [integral_const_mul, hw.2]
  have hm := wick_moment tr γ u htr v F pr ki t z s T K hK hcount (M := M)
    fun e f => hinv _ _ (habsent e) (habsent f)
  simp only [PairDirections] at hm
  unfold wickSlots at hm
  rw [hm, ← hdet]
  have hπ : ((Real.pi ^ ((D : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hc : c * ((Real.pi ^ ((D : ℝ) / 2) : ℝ) : ℂ) ^ Fintype.card T =
      ((∏ i ∈ T, t i : ℝ) : ℂ) * Complex.exp (-(R : ℂ)) := by
    simp only [c, Finset.prod_div_distrib, Finset.prod_const, Fintype.card_coe, Complex.ofReal_div,
      Complex.ofReal_pow]
    field_simp
  rw [← mul_assoc, ← mul_assoc, hc]
  simp only [gaussianWeight, R, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
  ring

/-- **One word in any dimension**: the integral over the photon momenta converges absolutely, and
its value is `wordIntegral`. `K` is the set of all indices that occur in the outer factor and at
the points; each occurs twice. The external momentum is `i z u` for a real unit vector `u`, and the
momentum of photon `i` is shifted by `i b i u`; no line may be on the wrong side of its pole. -/
theorem integral_traceSum (hu : u ⬝ᵥ u = 1) (htr : HasFormalTraces tr γ u)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) {K : Finset ℕ} (hEnds : HasEnds T v)
    (hK : K ⊆ Finset.range 6)
    (hcount : ∀ q, countF q (F ++ v.flatMap (pointFactors pr ki)) = if q ∈ K then 2 else 0)
    {t : Times} (ht : t ∈ orth Photon) {z : ℝ} {b : Photon → ℝ}
    (hb : ∀ e < lineCount v, |z - ∑ i ∈ photonsOver v e, b i| < 1) :
    let g := fun x : T → Fin D → ℝ =>
      photonGaussian t (shiftedMomenta u b x) T * traceSum tr γ u v F pr ki K fun e =>
        linePropagator γ (momentumOnLine v u z (shiftedMomenta u b x) e)
    Integrable g ∧ ∫ x, g x = (((∏ i ∈ T, t i) * wordIntegral v D t z F pr ki : ℝ) : ℂ) := by
  intro g
  let f (x : T → Fin D → ℝ) := numeratorWeight tr γ u v F pr ki K t z b x
  let E (x : T → Fin D → ℝ) (e : Lines v) : ℂ := denominator v u z b x e
  have hg : g = fun x => (-1 : ℂ) ^ lineCount v * (f x * ∏ e, (E x e)⁻¹) := by
    funext x
    have hline (e : ℕ) : linePropagator γ (momentumOnLine v u z (shiftedMomenta u b x) e) =
        (-(1 + momentumOnLine v u z (shiftedMomenta u b x) e ⬝ᵥ
          momentumOnLine v u z (shiftedMomenta u b x) e)⁻¹) •
          (1 - slash γ (momentumOnLine v u z (shiftedMomenta u b x) e)) := (neg_smul _ _).symm
    simp only [g, f, numeratorWeight, hline]
    rw [← traceSumMap_apply, ← traceSumMap_apply, MultilinearMap.map_smul_univ]
    simp only [smul_eq_mul, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, E, denominator]
    ring
  have hlength {s : Lines v → ℝ} (hs : ∀ e, 0 ≤ s e) :=
    length_integral (tr := tr) (γ := γ) hu htr F pr ki hEnds hK hcount ht z b hs
  have hf : Integrable f := by
    have h := (hlength (s := 0) fun _ => le_rfl).1
    simpa using h
  have hpos (e : Lines v) : 0 < 1 - (z - ∑ i ∈ photonsOver v e, b i) ^ 2 := by
    have h := (sq_lt_one_iff_abs_lt_one _).mpr (hb e.val e.isLt)
    linarith
  obtain ⟨δ, hδ, hlower⟩ : ∃ δ > 0, ∀ x e, δ ≤ (E x e).re := by
    refine ⟨if h : (Finset.univ : Finset (Lines v)).Nonempty then
      Finset.univ.inf' h fun e => 1 - (z - ∑ i ∈ photonsOver v e, b i) ^ 2 else 1, ?_, fun x e =>
          ?_⟩
    · split
      · exact (Finset.lt_inf'_iff _).mpr fun e _ => hpos e
      · exact zero_lt_one
    · rw [dite_eq_left ⟨e, Finset.mem_univ e⟩]
      refine (Finset.inf'_le _ (Finset.mem_univ e)).trans
        (le_re_denominator v hu z b x (photonsOver_subset hEnds e))
  have h := schwinger_fubini f hf E (measurable_denominator v u z b) δ hδ hlower
  rw [hg]
  refine ⟨h.1.const_mul _, ?_⟩
  rw [integral_const_mul, h.2, setIntegral_congr_fun (measurableSet_orth (ι := Lines v))
    fun s hs => (hlength fun e => (mem_orth.mp hs e).le).2, integral_complex_ofReal,
    integral_const_mul]
  simp only [Complex.ofReal_mul, wordIntegral, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one]
  ring

end Momenta

end

end QED.FourLoop.GroupV.Word

end
